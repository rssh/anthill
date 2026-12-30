//! The typing environment: `TypingEnv` (per-body bindings and caches) and proposal 050's
//! `FlowEnv` (the local logical storage Γ) and `Env` (the carrier the typer threads).

use super::*;

// ── TypingEnv ──────────────────────────────────────────────────

/// Which of a rule body's two texts is being typed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum RuleText {
    /// The rule's own term: a goal and its arguments, matched as they are written.
    Term,
    /// What stands under a compound expression. The loader writes it as it writes an
    /// operation body (`load::is_compound_expression_marker`).
    Expression,
    /// A call of the rule's own term, outside every compound expression: typed as an
    /// operation body is (068 §3), and a callee's own `requires` there is a condition of
    /// the clause, which the clause's inference supplies (`infer_rule_body_requirements`).
    Fragment,
}

/// The variables of the clause a walk types ([`TypingEnv::lookup_clause_var`]), each at its
/// type. A rule's are De Bruijn indices; a query's are its own variables, which it is typed
/// over as written (077 S3.5c item 6). A query's variable is read at the type its occurrence is
/// stamped at, where it is: a typed variable is stamped in its scope, so two branches of `|`
/// each read their own (WI-20261124-C6VN0).
#[derive(Clone)]
pub(super) enum ClauseVars {
    /// No clause: an operation body, a constant.
    None,
    /// A rule's, by De Bruijn index.
    Rule(Rc<HashMap<u32, Value>>),
    /// A query's, by the variable's id.
    Query(Rc<HashMap<VarId, Value>>),
}

/// A lambda, an `if`, a `let`, a `match` or an in-body proof: the nodes of the forms the
/// loader hands to the walk that builds an operation body
/// (`load::is_compound_expression_marker`), wherever they are written.
pub(super) fn is_compound_expression(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Lambda { .. }
            | Expr::If { .. }
            | Expr::Let { .. }
            | Expr::Match { .. }
            | Expr::Proof { .. }
    )
}

/// WI-20261227-0H77H — what a typing puts in a `some(…)` (kernel-language §4.4): each payload as it is
/// WRITTEN, with the `Option` type of the slot it stands in. By the written occurrence, and not by
/// its place among the arguments of the typed one: the typing fills in the parameters a call leaves
/// out, puts its named arguments in the order declared, gathers those of a function value in a
/// tuple, and rewrites the call by an equation.
///
/// A CALL'S PAYLOADS ARE NOTED WITH A CONSTRUCTION'S, though nothing reads one today: a call of a
/// typed atom is stored as typed, with its `some(…)` (MEASURED, no reader over the crate's library
/// and `wi_tests`). A reader that met one missing would take the value for the slot's own.
#[derive(Default)]
pub(super) struct OptionPayloads(Vec<(Rc<NodeOccurrence>, Value)>);

impl OptionPayloads {
    /// The type of the slot that `written` is the payload of.
    pub(super) fn slot_of(&self, written: &Rc<NodeOccurrence>) -> Option<&Value> {
        self.0
            .iter()
            .find(|(payload, _)| Rc::ptr_eq(payload, written))
            .map(|(_, slot)| slot)
    }
}

#[derive(Clone)]
pub struct TypingEnv {
    // WI-259: Symbol-keyed (was String-keyed). Symbol is a Copy
    // u32 newtype that's already interned and trivially hashable;
    // String keys cost a fresh allocation per bind + a hash over
    // the name's bytes at every lookup, and TypingEnv gets cloned
    // on every Visit push of the iterative typer.
    // WI-341 Stage A: a var's TYPE is carrier-agnostic (`Value`) — a callback
    // parameter whose arrow effect is denoted-bearing (`Modify[a]`) is a
    // `Value::Node` arrow and cannot be a hash-consed `TermId`. Ground bindings
    // are `Value::Term`.
    pub(super) var_bindings: HashMap<Symbol, Value>,
    /// WI-400 increment C (eager let-alias): the canonical receiver PATH a let-bound
    /// name aliases. `let y = z` records `y → [z]`; `let y = s.provider` records
    /// `y → [s, provider]` — populated only for a STABLE receiver path (a value reference
    /// / field-access chain; immutable `let` ⟹ the aliased names denote one runtime
    /// value, the §3 soundness note). A projection `y.M` formed at the env-bearing let
    /// site is read through this map (`project_expr_carried`, at any depth of the annotation,
    /// WI-20261103-FV92R) so it
    /// carries the SAME receiver as `z.M` / `s.provider.M` and the ζ arm equates them
    /// (`let y = z ⟹ y.M ≡ z.M`, the Scala divergence). Heads are stored already
    /// de-aliased (transitive `let y = z; let w = y` ⟹ `w → [z]`).
    pub(super) receiver_aliases: HashMap<Symbol, Vec<Symbol>>,
    /// What each stable path's field reads opened, once for the body ([`PathOpenings`]):
    /// shared by every clone of this body's environment, as a path names one value for the
    /// whole body.
    path_openings: PathOpenings,
    /// WI-20260824-PAPX0 (proposal 055 umbrella A step 4, design §4) — the
    /// `Expr::TypeValue` occurrence a let-bound name DENOTES: `let t = Box[V =
    /// Int64]` records `t → that node`. Read at the `DotApply` frame, where a dot
    /// on a receiver that denotes a sort resolves its member among that sort's
    /// members and not among `Type`'s own (`denoted_sort_dot`).
    ///
    /// A SECOND CHANNEL BESIDE `receiver_aliases`, NOT A WIDENING OF IT, and the
    /// reason is that they answer different questions. `receiver_aliases` maps a
    /// binder to another VALUE PATH so a type projection off it canonicalizes to
    /// the same receiver (`let y = z ⟹ y.M ≡ z.M`); this maps a binder to a
    /// DENOTED SORT. A `let t = Box[V = Int64]` has no aliased receiver path at
    /// all — `stable_receiver_path` answers `None` for a `TypeValue` — so
    /// overloading the alias map would have to invent a path that means "not a
    /// path, a denotation", which is the one-name-two-questions defect this
    /// repo has paid for repeatedly (WAHB6 states the same rule for
    /// `NodeKind::Expr.classification`).
    ///
    /// The NODE, not just its `head`: the type ARGUMENTS are part of the
    /// denotation (`Box[V = Int64]` and `Box[V = String]` denote different
    /// instantiations), and the companion call the frame synthesizes carries
    /// them as its `recv_type` exactly as the written form `Box[V =
    /// Int64].tag()` does. Storing only the head would silently drop the
    /// bindings and type the result at the wrong instantiation.
    type_denotations: HashMap<Symbol, Rc<NodeOccurrence>>,
    /// WI-424/WI-942 — every type-param canonical var IN SCOPE for this body,
    /// mapped to the per-body `Var::Rigid` term `check_operation_bodies` minted
    /// for it (the WI-392 skolemization, extended to the enclosing SORT's params
    /// and to the operation's OWN). Two scopes, ONE list, in the order §5.2's key
    /// rule states them: the ENCLOSING SORT's params first — `sort_rigid_len` of
    /// them — then the operation's. Empty outside a parametric sort's or a
    /// type-parameterized op's body check. `Rc`: the env is cloned on every Visit
    /// push of the iterative typer and this is set once per body, so clones are a
    /// refcount bump, not a Vec copy.
    ///
    /// "THE OPERATION'S" IS THREE SPELLINGS, NOT ONE (WI-1FKR2). Its own `[A]`
    /// brackets, and the logical variables it WROTE INLINE in a parameter type
    /// (`via(b: Box[?t]) -> Box[?t]`) — §5.4 quantifies both the same way, so the
    /// operation's record lists the second after the first (WI-20260911-VNQTR), and
    /// [`alias_opened_type_params`] adds a named slot an alias opens. Still TWO
    /// SCOPES: an inline variable is per-call and caller-instantiated, which is
    /// what the op half means and what the sort prefix is not. Nothing about
    /// `sort_rigid_len` or either view below changes; what changes is that
    /// "the operation's own type parameters" must be read as §5.4 defines them
    /// and not as "whatever `[A]` was written".
    ///
    /// Read through the two NAMED views, never directly, because the halves are
    /// not interchangeable:
    ///  * [`Self::param_rigids`] — ALL of it, for every σ-class question ("are
    ///    these two written type elements the same parameter?"). WI-942: with only
    ///    the sort half recorded, an op-declared param's canonical `Global` had no
    ///    bridge to the `Rigid` its own body was checked at, so
    ///    [`op_requires_covers`] could not see that `cmp[T](a: T, …) requires
    ///    Ord[T]` covers its own `Ord.compare(a, b)` — the call was refused
    ///    `MissingRequiresForSpecOp` demanding a `requires` "on enclosing sort"
    ///    that the author had already written on the operation.
    ///  * [`Self::enclosing_instance_param_rigids`] — the SORT prefix alone: "THIS
    ///    instance's params", which is where a same-sort sibling call stands unless
    ///    its bracket, an argument or the expected type places it at another
    ///    (`place_sibling_call_at_callers_instance`; `iterator(c)` inside an
    ///    `Iterable` member body returns a stream at the enclosing rigids instead of
    ///    dangling fresh `?_`), and what a projection off the spec's own carrier
    ///    reads (`this_instance_member`). A per-call op param is not one of them.
    pub(super) param_rigids: Rc<Vec<(VarId, TermId)>>,
    /// How many leading entries of [`Self::param_rigids`] are the enclosing SORT's
    /// (see that field). The producer appends the op's own after them, so the
    /// prefix relation is structural rather than a convention two lists must keep.
    pub(super) sort_rigid_len: usize,
    /// WI-20261001-89WZR — the substitution that RIGIDIFIED this body's signature
    /// (`check_operation_bodies`' `rigidify`: each type parameter in scope bound to its
    /// rigid). [`Self::param_rigids`] is this map's bridge, read back out of it; the
    /// substitution itself is kept so a type WRITTEN inside the body takes the very walk
    /// the signature took ([`written_type_at_body_rigids`]). Empty outside an operation
    /// body.
    body_rigidify: Rc<Substitution>,
    /// GVGSQ / §5.4: omitted members belong to the required instance, not to
    /// each call's inference. Shared across clones of this body's environment.
    pub(super) instance_member_rigids:
        Rc<std::cell::RefCell<HashMap<(Symbol, TermId, VarId), TermId>>>,
    /// Proposal 050.1 — the memory record of the body being typed ([`MemoryTable`]): what each
    /// local name holds, and the connections stores made. Shared by every clone, so one body
    /// has one record (see `typing/memory.rs` for why it is shared and not copied per branch).
    pub(super) memory: Rc<std::cell::RefCell<MemoryTable>>,
    /// While a pattern takes apart a value that is no stable path: the regions that value
    /// lies in, which each binder of the pattern lies in too. Set by the `let` and the `match`
    /// around binding their pattern and cleared after; `None` for a lambda's parameter, whose
    /// value its caller supplies.
    pub(super) binding_regions: Option<Rc<[Region]>>,
    /// Enclosing sort for defer-to-requirement detection.
    pub(super) enclosing_sort: Option<Symbol>,

    /// WI-977 — the scope a RULE BODY is written in (the rule's `domain`), for
    /// diagnostics only. Its own field rather than a reuse of `enclosing_sort`
    /// because the rule-body sweep leaves that empty ON PURPOSE — a rule body carries
    /// no lexical params and must not acquire a sort's requirement frame — and this
    /// must not change what defers to what. Read only by
    /// [`Self::referencing_scope`]. `None` outside the rule-body sweep.
    rule_scope: Option<Symbol>,
    /// The spec instances the rule being typed declares — its head introducer's guards
    /// ([`KnowledgeBase::rule_provider_requirements`]) — each a contract the clause holds,
    /// read by [`held_spec_views`]. Empty outside the rule-body sweep.
    rule_held_specs: Rc<Vec<Value>>,
    /// Whether the rule being typed has its calls woven through the dictionaries it holds
    /// (`install_rule_provider_dictionaries`): a clause whose body runs as goals, and not a
    /// directional equation, of which only the right-hand side is woven.
    rule_reads_woven: bool,
    /// The rule's type variables as its body's typing names them, one per introduced
    /// parameter, beside [`Self::rule_held_specs`].
    rule_type_vars: Rc<Vec<VarId>>,
    /// The enclosing SORT's dictionary chain, snapshotted once per body. It is
    /// consulted at every spec-op call site under this body; caching it here avoids
    /// re-walking `SortRequiresInfo` per apply.
    ///
    /// THE SORT HALF. It is still exactly that — a SORT's chain — but since
    /// WI-20260921-159S9 it is no longer what the INSTANCE-DICTIONARY builders are
    /// handed: `check_apply_iter`'s cross-sort site passes
    /// [`Self::enclosing_frame_chain`], so a slot declared on the OPERATION carries a
    /// forwarded dictionary exactly as one declared on the sort does.
    ///
    /// WI-822 LEG 1 narrowed that read to this field and the narrowing was load-bearing
    /// while it stood: the instance channel is consulted STRICTLY at eval — a `var_ref`
    /// in it must resolve or the dispatch has no target — and four routes into an
    /// operation filled no op slot, so forwarding one turned WI-828's LOAD-time
    /// `UnsatisfiableRequirement` into an eval-time unbound `var_ref`. All four now
    /// fill: a host `interp.call`, typed as a body's call (proposal 074 §1.4), an eta'd
    /// `OpRef` (`push_captured_op_scoped_slots`), value-directed dispatch (which reads
    /// the composed chain), and the DEFERRED route — the call's own stamp, a body written in
    /// a spec's included (WI-20261216-P0R3N). Nothing fills a
    /// slot from argument values on entry (WI-20261105-89J6K). The premise went away
    /// before the narrowing did.
    ///
    /// WHAT STILL READS THIS FIELD ALONE is [`Self::enclosing_requires`] — the DEFER
    /// decision, "is this call served by a frame slot or by value-direction" — and that
    /// one is untouched. Widening IT was measured at 30 failures across
    /// wi842/wi843/wi855/wi876/wi886/wi869, and the two questions stay separate: which
    /// chain a dictionary PROJECTS FROM is not which channel a call DISPATCHES THROUGH.
    enclosing_chain: DictChain,
    /// WI-822 LEG 1 — the FRAME chain of the body being checked: [`Self::enclosing_chain`]
    /// followed by the enclosing OPERATION's own op-scoped slots ([`op_dict_entries`]).
    /// `None` for the operations that write no `requires` of their own, which is nearly
    /// all of them, and where it would be the same value.
    ///
    /// THREE readers since WI-20260921-159S9, the third being the one the other two
    /// were once defined against: [`op_scoped_defer_location`] (which slot a body call
    /// defers to), [`build_op_scoped_dicts`]' caller chain (what a callee's op slot may
    /// forward FROM — the caller's own op slots included, which is how an op-scoped
    /// requirement relays hop to hop), and now `check_apply_iter`'s cross-sort
    /// INSTANCE-DICTIONARY build. This doc used to say the instance dictionary must not
    /// be a reader; see [`Self::enclosing_chain`] for the premise that changed.
    enclosing_op_chain: Option<DictChain>,
    /// WI-562: the enclosing OPERATION's own op-scoped `requires` chain (WI-448),
    /// snapshotted for the body about to be checked. Consulted (before provider
    /// dispatch) to LICENSE the body's abstract spec-op calls against an
    /// op-type-param the op `requires` — `List.member requires Eq[E]` covering
    /// its `eq(head, x)` — the op-scoped dual of the sort-level
    /// defer-to-requirement. `Rc`: set once per body; the env is cloned on every
    /// Visit push of the iterative typer.
    pub(super) op_requires: Rc<Vec<RequiresEntry>>,
    /// WI-822 LEG 1 — the OPERATION whose body is being checked. Carried into
    /// [`CallClass::DeferToRequirement`] and [`CallClass::ConcreteApplyWithin`]
    /// beside `enclosing_sort`, because a frame's slot NAMES are the operation's
    /// (its sort's chain then its own) and a sort alone cannot name the op half.
    /// `None` outside an operation body — the rule-body dot-dispatch sweep.
    pub(super) enclosing_op: Option<Symbol>,
    /// HK87X: a constant initializer constructs values, like an operation body.
    pub(super) enclosing_const: Option<Symbol>,
    /// WI-282: the enclosing CLAUSE's variable types ([`ClauseVars`]) — the clause analog of
    /// `var_bindings` (which is keyed by the SYMBOL name a param/let/lambda binds under). A
    /// clause has no lexical param env; its variable's type is inferred from its use in the
    /// goals (`collect_occurrence_type_constraints`). Installed so a value-receiver
    /// `?x.field` / `?x.method(...)` resolves `?x` to a concrete sort and dispatches, exactly
    /// as an op-body dot does ("dot means the same in all expression positions"). None
    /// outside a clause's walk. `Rc`: the env is cloned on every Visit push of the iterative
    /// typer and this is set once per clause, so clones are a refcount bump, not a map copy.
    clause_vars: ClauseVars,
    /// WI-557 / WI-622: set ONLY by the rule-body dot-dispatch sweep
    /// (`type_rule_bodies`). A rule body is SLD/relational — it has no
    /// call-site Γ and no imperative Hoare semantics — so an OP-BODY call-site
    /// obligation over a symbolic rule-body variable legitimately FLOATS and must
    /// not fire as a hard load error. `check_apply_iter` consults this to scope
    /// two such obligations (op-body checking, the flag `false`, is unchanged):
    ///   * WI-539 value-precondition `requires`-check — skipped for a FLOAT but
    ///     still raised on a ground-REFUTED precondition (WI-602: definite raises,
    ///     float defers — the WI-067/WI-292 polarity);
    ///   * WI-270 `UnconstrainedTypeParam` — skipped entirely, because the dot is
    ///     typed with `expected: None` so a return-only param has no call-site pin,
    ///     yet SLD resolution unifies it against the goal context. There is no
    ///     DEFINITE sub-case (unlike the precondition): "unconstrained" means "no
    ///     binding at all", exactly the float condition; a genuine type CONFLICT
    ///     surfaces as a contradiction / `TypeMismatch`, not here.
    /// The sibling spec-op `DispatchNoMatch` needs NO gate: dot dispatch resolves
    /// a spec op only on a CONCRETE (or abstract-spec) receiver, never an abstract
    /// type-param, so every rule-body dot that reaches that raise has a concrete
    /// carrier — a DEFINITE failure that must stay loud (WI-622 finding).
    /// A plain value rides through every `Visit`-push /
    /// let / lambda / match env clone exactly as `debruijn_types` does — the same
    /// path the receiver-var dispatch already depends on. NOT inferred from
    /// `debruijn_types.is_empty()` / `enclosing.is_none()`: a variable-free rule
    /// body has an empty `debruijn_types`, and a namespace-level op body has
    /// `enclosing_sort = None`, so neither is a precise discriminator (explicit over
    /// implicit — see the loud-over-silent principle).
    ///
    /// `Some` in a rule body, and it says which of a rule body's two texts is being
    /// typed ([`RuleText`]): the rule's own term, or what stands under a compound
    /// expression there. [`Self::in_rule_body`] asks only whether it is a rule body, as
    /// every reader above does; [`Self::written_as_an_operation_body`] asks which text.
    pub(super) rule_body_dispatch: Option<RuleText>,
    /// Does an enclosing walk type this text again, whole? A rule body's call is typed alone
    /// before the call holding it is (`rule_dispatch::dispatch_calls_in_occ`), so a call held
    /// there is said, or refused, by that later walk ([`HeldCall`]).
    pub(super) typed_again_by_its_parent: bool,
    /// Is the text typed here the code a quote of a clause holds, which is data and stays as it
    /// is written ([`Self::in_a_quote`])?
    pub(super) in_a_quote: bool,
    pub diagnostics: Vec<String>,
    /// WI-20260830-JM7A8 — WHERE A VALUE PRECONDITION'S FAILURE IS RECORDED INSTEAD OF
    /// RAISED, so the SAME call's effects are still attributed and an independent effect
    /// violation at that call is still reported.
    ///
    /// The two verdicts are independent: a precondition is a proof obligation over the
    /// KB, an effect is a row the body incurs, and the call's effects are read off the
    /// callee's DECLARATION and do not depend on the precondition holding. Raising the
    /// precondition as an `Err` from [`check_apply_iter`] aborts the call's typing before
    /// the effect row is built, so the body result is `Err`, `check_operation_bodies`
    /// takes its error-only arm, and the op-boundary coverage check never runs — one
    /// diagnostic reported, the other silently dropped, and the survivor looks complete.
    ///
    /// `None` IS THE DEFAULT AND MEANS "RAISE", which is what makes this safe rather than
    /// a silent swallow: a sink exists only where a DRAINER installed one
    /// ([`Self::collect_deferred_preconditions`], called once per operation body by
    /// `check_operation_bodies`, drained by it in both arms). Every other entry into the
    /// typer — the rule-body dispatch walk, the public `type_check_expr` shim — carries
    /// `None` and keeps the hard `Err` it has always had. The gate is therefore the
    /// consumer's own question ("is anyone going to report this?"), not a re-reading of
    /// some neighbouring predicate.
    ///
    /// SHARED ACROSS EVERY CLONE (`Rc<RefCell<…>>`), AND THE `Err` ARM IS WHY. A by-value
    /// channel could only be read back out of the walk's `TypeResult` — and a body that
    /// failed to type produces no `TypeResult` at all, so the precondition it recorded on
    /// the way in would have nowhere to come from. A shared sink is reachable from the
    /// operation's OWN handle whatever the walk returned, which is what lets the drain
    /// sit after the match instead of inside its `Ok` arm.
    ///
    /// THE OTHER REASON THIS CARRIER LOOKED NECESSARY IS NOT ONE, and it is recorded
    /// because it is the natural guess: the build frames return the FRAME's env, so an
    /// argument's own `TypingEnv` is dropped (which is why the neighbouring
    /// [`Self::diagnostics`] channel was not reused). MEASURED, a by-value field survives
    /// that anyway — a Visit that binds nothing hands its children the same
    /// `Rc<TypingEnv>`, so an argument's write already lands in the allocation the parent
    /// clones out. `wi_jm7a8_precondition_effect_test`'s header carries the three
    /// back-outs and which fixture each one reds.
    ///
    /// Op-scoped by construction: `check_operation_bodies` builds a fresh `TypingEnv` per
    /// body, so nothing leaks between operations.
    ///
    /// A call refused for the guarded row of the operation it is written in
    /// ([`hold_call_to_guarded_row`]) is recorded here too, for the same reason: the call's
    /// type and effects are still read, and the operation's other verdicts still reported.
    deferred_preconditions: Option<Rc<std::cell::RefCell<Vec<TypeError>>>>,
    /// Where a typing made for it notes what it puts in a `some(…)` ([`OptionPayloads`]); shared by
    /// every clone, as the sink above is. `None` where nobody asks.
    option_payloads: Option<Rc<std::cell::RefCell<OptionPayloads>>>,
    /// The guarded elements of the enclosing operation's own row, which each call in its
    /// body is held to ([`hold_call_to_guarded_row`]). Set by `check_operation_bodies` for an
    /// operation whose row has one; cleared for a lambda's body, whose effects are incurred
    /// where the function is applied.
    guarded_row: Option<Rc<GuardedRow>>,
    /// WI-20261126-7BJGQ — the operation whose VALUE preconditions the caller vouches for:
    /// a call of it is typed as if each `requires` value goal were established, and none is
    /// proved. Set only by a host that takes them on itself
    /// ([`crate::eval::Interpreter::call_assuming_requires`]), having decided them on the
    /// values it passes; a body never vouches.
    ///
    /// THE OPERATION THE HOST NAMES, AND THE DEFAULTS SPLICED INTO ITS CALL — no other call.
    /// A default the call leaves out is typed again where the call is, its own callees'
    /// preconditions with it (MEASURED: `withdef(n, m: Int64 = h(n)) requires tiny(n)` over
    /// `h(n) requires tiny(n)` refused `tiny(…)` at the splice when only `withdef`'s were
    /// vouched for). Those are vouched for too, and soundly: a default loads only where its
    /// preconditions are proved from the operation's own `requires` (`check_operation_bodies`
    /// types it in the body's Γ₀) — the clauses the host vouches for — so they hold wherever
    /// the operation's do. Any other call the typing reaches is proved as in a body: one a
    /// `@[simp]` equation rewrites the named operation into holds preconditions of its own
    /// that the host never vouched for (MEASURED, with every call of the host's typing
    /// vouched for: `outer(n) requires small(n)` rewritten to `inner(n) requires tiny(n)` ran
    /// `inner(7)`, where a body calling `outer(x)` under `small(x)` is refused). A requirement
    /// over a spec is no value goal and is still owed.
    preconditions_vouched_for: Option<Symbol>,
}

impl TypingEnv {
    pub fn empty() -> Self {
        Self {
            var_bindings: HashMap::new(),
            receiver_aliases: HashMap::new(),
            path_openings: PathOpenings::default(),
            type_denotations: HashMap::new(),
            param_rigids: Rc::new(Vec::new()),
            sort_rigid_len: 0,
            body_rigidify: Rc::new(Substitution::new()),
            instance_member_rigids: Rc::new(std::cell::RefCell::new(HashMap::new())),
            memory: Rc::new(std::cell::RefCell::new(MemoryTable::default())),
            binding_regions: None,
            enclosing_sort: None,
            rule_scope: None,
            rule_held_specs: Rc::new(Vec::new()),
            rule_reads_woven: false,
            rule_type_vars: Rc::new(Vec::new()),
            enclosing_chain: DictChain::empty(),
            enclosing_op_chain: None,
            op_requires: Rc::new(Vec::new()),
            enclosing_op: None,
            enclosing_const: None,
            clause_vars: ClauseVars::None,
            rule_body_dispatch: None,
            typed_again_by_its_parent: false,
            in_a_quote: false,
            diagnostics: Vec::new(),
            // WI-20260830-JM7A8: OFF by default — see the field doc. Only a caller that
            // drains installs a sink.
            deferred_preconditions: None,
            option_payloads: None,
            guarded_row: None,
            preconditions_vouched_for: None,
        }
    }

    /// WI-20261126-7BJGQ — type a call of `op` in this env as if its `requires` value goals
    /// were established, and the defaults spliced into it with it (see the field doc). For a
    /// host that has decided them itself.
    pub fn vouch_for_preconditions_of(&mut self, op: Symbol) {
        self.preconditions_vouched_for = Some(op);
    }

    /// Does the caller vouch for the value preconditions of the call `occ` of `op`
    /// ([`Self::vouch_for_preconditions_of`])? A call of the operation it vouches for, by
    /// canonical symbol, or a call in a default spliced into that call, by its provenance.
    pub(super) fn vouches_for_preconditions_of(
        &self,
        kb: &KnowledgeBase,
        op: Symbol,
        occ: &NodeOccurrence,
    ) -> bool {
        self.preconditions_vouched_for.is_some_and(|vouched| {
            kb.canonical_sym(vouched) == kb.canonical_sym(op) || is_spliced_default(kb, occ)
        })
    }

    /// Hold the calls of this body to `row` (see the field doc); `None` for a body that is
    /// held to none.
    pub(super) fn hold_to_guarded_row(&mut self, row: Option<Rc<GuardedRow>>) {
        self.guarded_row = row;
    }

    pub(super) fn guarded_row(&self) -> Option<&Rc<GuardedRow>> {
        self.guarded_row.as_ref()
    }

    /// WI-20260830-JM7A8 — install this body's sink for deferred value-precondition
    /// failures. The caller MUST drain it ([`Self::take_deferred_preconditions`]) on
    /// every path out of the body check, including the one where the body failed to type
    /// for an unrelated reason.
    ///
    /// `pub(crate)`, WITH THE REST OF `TypingEnv` PUBLIC, because installing without
    /// draining is the one way to lose a diagnostic here and there is no compile-time
    /// guard against it (review-found). Keeping the pair inside the crate bounds the
    /// obligation to the one caller that owns it — `check_operation_bodies` — instead of
    /// resting it on a doc contract an out-of-crate caller never reads. Nothing outside
    /// `kb::typing` calls either half; the public typer entries (`type_check_expr`,
    /// `type_check_node`) build envs with no sink and keep the hard `Err`.
    pub(crate) fn collect_deferred_preconditions(&mut self) {
        self.deferred_preconditions = Some(Rc::new(std::cell::RefCell::new(Vec::new())));
    }

    /// WI-20260830-JM7A8 — hand a precondition failure to this body's sink. Returns
    /// `None` when the sink took it (the caller continues, so the call's effects are
    /// still attributed) and hands the error BACK when there is no sink, so the only way
    /// to lose one is to install a sink and not drain it.
    pub(super) fn defer_precondition(&self, err: TypeError) -> Option<TypeError> {
        match &self.deferred_preconditions {
            Some(sink) => {
                sink.borrow_mut().push(err);
                None
            }
            None => Some(err),
        }
    }

    /// WI-20260830-JM7A8 — take what this body deferred, leaving the sink empty.
    pub(crate) fn take_deferred_preconditions(&self) -> Vec<TypeError> {
        match &self.deferred_preconditions {
            Some(sink) => std::mem::take(&mut *sink.borrow_mut()),
            None => Vec::new(),
        }
    }

    /// Note, from here on, what the typing puts in a `some(…)`.
    pub(super) fn collect_option_payloads(&mut self) {
        self.option_payloads = Some(Rc::default());
    }

    /// The typing of an application given `pos_args` and `named_args`, as the text has them, puts
    /// each that `wraps` names in a `some(…)`: by its place, positional before named, with the
    /// `Option` type of its slot.
    pub(super) fn note_option_payloads(
        &self,
        wraps: &[(usize, Value)],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) {
        let Some(sink) = &self.option_payloads else {
            return;
        };
        for (idx, slot) in wraps {
            let written = match idx.checked_sub(pos_args.len()) {
                None => &pos_args[*idx],
                Some(named) => &named_args[named].1,
            };
            sink.borrow_mut().0.push((Rc::clone(written), slot.clone()));
        }
    }

    /// Take what was noted, leaving none.
    pub(super) fn take_option_payloads(&self) -> OptionPayloads {
        self.option_payloads
            .as_ref()
            .map(|sink| sink.take())
            .unwrap_or_default()
    }

    /// WI-557: mark this env as the rule-body dot-dispatch context (see the
    /// `rule_body_dispatch` field doc). Called once by `type_rule_bodies`;
    /// the flag rides every env clone from there to `check_apply_iter`.
    pub fn mark_rule_body_dispatch(&mut self) {
        self.rule_body_dispatch = Some(RuleText::Term);
    }

    /// WI-557: is this a rule-body dot-dispatch walk? When true, the WI-539
    /// value-precondition `requires`-check is skipped (a rule body is relational,
    /// not an imperative call site over Γ).
    pub(super) fn in_rule_body(&self) -> bool {
        self.rule_body_dispatch.is_some()
    }

    /// Is the text typed here written as an operation body is — an operation's body, a
    /// const's value, or what stands under a compound expression of a rule body — and
    /// not a rule body's own term? The loader builds the three with one walk, and the
    /// rule's own term with another: a collection literal is a constructor in the
    /// first, and the node a clause is matched on in the second.
    pub(super) fn written_as_an_operation_body(&self) -> bool {
        self.rule_body_dispatch != Some(RuleText::Term)
    }

    /// Is the text typed here a rule body's, written as an operation body is: a call of its own
    /// term or what stands under a compound expression ([`RuleText::Fragment`],
    /// [`RuleText::Expression`])?
    pub(super) fn in_rule_body_evaluation(&self) -> bool {
        matches!(
            self.rule_body_dispatch,
            Some(RuleText::Fragment | RuleText::Expression)
        )
    }

    /// This env, for text an enclosing walk types again ([`Self::typed_again_by_its_parent`]).
    pub(super) fn typed_again(&self) -> TypingEnv {
        let mut env = self.clone();
        env.typed_again_by_its_parent = true;
        env
    }

    /// This env, for a goal that a proof asks while the body is typed. The body's own channels stay
    /// behind: what typing the goal refuses leaves it unproved, and is no error of the body, and
    /// what a call in it would perform the body does not.
    pub(super) fn for_a_proofs_goal(&self) -> TypingEnv {
        let mut env = self.clone();
        env.deferred_preconditions = None;
        env.option_payloads = None;
        env.guarded_row = None;
        env.preconditions_vouched_for = None;
        env
    }

    /// This env, for the code a quote of a clause holds (proposal 068 §1.3): a set literal there
    /// is typed and not built, since the fact the quote is compared with holds the literal.
    pub(super) fn in_a_quote(&self) -> TypingEnv {
        let mut env = self.clone();
        env.in_a_quote = true;
        env
    }

    /// The env a call of a rule body's own term is typed in ([`RuleText::Fragment`]).
    /// `None` where this env types another text.
    pub(super) fn as_fragment(&self) -> Option<TypingEnv> {
        if self.rule_body_dispatch != Some(RuleText::Term) {
            return None;
        }
        let mut env = self.clone();
        env.rule_body_dispatch = Some(RuleText::Fragment);
        Some(env)
    }

    /// Is a callee's own `requires` a condition of the enclosing clause here, and not
    /// this call's to supply — a call of a rule's own term, a fragment's or one an operand of
    /// a comparison holds ([`Self::in_rule_own_term`])? Where the call's types fix it, it is
    /// decided at the call all the same (`own_requirements_fixed_at`).
    pub(super) fn leaves_own_requirements_to_the_clause(&self) -> bool {
        self.in_rule_own_term()
    }

    /// Does the clause supply the open requirements of a call with these arguments — a call of
    /// the rule's own term ([`Self::leaves_own_requirements_to_the_clause`]), or one under a
    /// form of it (a `let`, `match`, `if` or `lambda`) whose arguments name none of the form's
    /// binders? Each such argument is a value of the clause's when the goal holding the form
    /// runs, so a read placed before that goal takes it; a binder exists only once the form
    /// runs (requirement-channel.md §5.2).
    pub(super) fn clause_supplies_requirements(
        &self,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> bool {
        self.leaves_own_requirements_to_the_clause()
            || (self.in_rule_body()
                && self.enclosing_op().is_none()
                && !pos_args
                    .iter()
                    .chain(named_args.iter().map(|(_, a)| a))
                    .any(|a| self.names_a_binder(a)))
    }

    /// Does `occ` name a variable this environment binds — a form's binder, where the
    /// environment is a rule body's?
    fn names_a_binder(&self, occ: &Rc<NodeOccurrence>) -> bool {
        if self.var_bindings.is_empty() {
            return false;
        }
        let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
        while let Some(o) = stack.pop() {
            let Some(expr) = o.as_expr() else { continue };
            match expr {
                Expr::Ident(s) | Expr::Ref(s) | Expr::VarRef { name: s, .. }
                    if self.var_bindings.contains_key(s) =>
                {
                    return true;
                }
                _ => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            }
        }
        false
    }

    /// Is the text typed here a rule body's own term, or a call of it ([`RuleText::Term`],
    /// [`RuleText::Fragment`]) — not an operation body, nor what stands under a compound
    /// expression? A call written there has no type bracket: the loader refuses one
    /// (`LoadError::CallTypeArgsNotSupportedHere`).
    pub(super) fn in_rule_own_term(&self) -> bool {
        matches!(self.rule_body_dispatch, Some(RuleText::Term | RuleText::Fragment))
    }

    /// This env for text written as an operation body is, where it is a rule's own term:
    /// a set literal there, desugared to its provider's construction and evaluated whole
    /// (WI-20260926-QCJ0B). `None` where this env types such text already.
    pub(super) fn as_operation_body_text(&self) -> Option<TypingEnv> {
        if !self.in_rule_own_term() {
            return None;
        }
        let mut env = self.clone();
        env.rule_body_dispatch = Some(RuleText::Expression);
        Some(env)
    }

    /// The env the children of `occ` are typed in, where it is not this one: `occ` is a
    /// compound expression written with its syntax ([`NodeOccurrence::is_compound_syntax`])
    /// in a rule body's own term, or in a call of it. Its reflect constructor written as a
    /// call is the rule's data, and its children stay the rule's text. Asked at each
    /// descent of the typer's visit; the walk that hands a rule body's calls to the typer
    /// hands it such an expression whole.
    pub(super) fn under(&self, occ: &NodeOccurrence) -> Option<TypingEnv> {
        if !self.in_rule_own_term() || !occ.is_compound_syntax() {
            return None;
        }
        let mut env = self.clone();
        env.rule_body_dispatch = Some(RuleText::Expression);
        Some(env)
    }

    /// WI-562 / WI-822 LEG 1: install the enclosing OPERATION — its own op-scoped
    /// `requires` chain (see [`Self::op_requires`]) and, when it declares one, the
    /// composed frame chain [`op_dict_entries`] gives it (the sort's slots then its
    /// own). ONE setter for both, because the two must describe the same operation:
    /// the coverage LICENCE (`op_requires`) and the frame SLOT the licence may now
    /// defer to are two readings of one clause, and taking them from different
    /// operations is the drift this call shape forbids.
    ///
    /// Must run AFTER [`Self::set_enclosing_sort`], which installs the sort half.
    pub fn set_enclosing_op(&mut self, kb: &mut KnowledgeBase, op_sym: Symbol) {
        self.enclosing_op = Some(op_sym);
        // Proposal 066 §7: the body's sort half is the chain of the provision whose
        // `where` block it is written in — its conditions and no other provision's — or
        // the sort-level chain outside every block.
        if let Some(sort) = self.enclosing_sort {
            let p = op_owner_provision(kb, op_sym);
            self.enclosing_chain = provider_dict_entries(kb, sort, p);
        }
        // The LICENCE reads every clause the operation wrote — [`op_requires_covers`]
        // walks `required_sort`s looking for spec reachability, and a value
        // precondition simply reaches nothing. The SLOTS read only the spec ones
        // ([`op_requires_chain_rc`]). Two questions, two lists, deliberately: taking
        // the licence from the slot list would silently narrow what WI-562 licenses.
        // A parameter typed at a spec over a parameter licenses the calls at its carrier as
        // the clause it stands for would (proposal 073 §2): each the frame holds a slot for —
        // the chain, which drops one the author wrote the same, decides.
        let mut licence = op_requires_entries(kb, op_sym);
        let held: Vec<Symbol> = op_requires_chain_rc(kb, op_sym)
            .iter()
            .filter_map(|e| match e.supply {
                SupplySource::Instance { param } => Some(param),
                _ => None,
            })
            .collect();
        if !held.is_empty() {
            licence.extend(
                param_instance_requires(kb, op_sym)
                    .into_iter()
                    .filter(|e| matches!(e.supply, SupplySource::Instance { param } if held.contains(&param))),
            );
        }
        self.op_requires = Rc::new(licence);
        if op_requires_chain_rc(kb, op_sym).is_empty() {
            // The sort chain `set_enclosing_sort` installed IS the frame chain here,
            // and it is literally the same value `op_dict_entries` would return.
            self.enclosing_op_chain = None;
            return;
        }
        self.enclosing_op_chain = Some(op_dict_entries(kb, op_sym));
    }

    pub(super) fn op_requires(&self) -> &[RequiresEntry] {
        &self.op_requires
    }

    /// Proposal 073 §2 — a lambda's parameters typed at a spec over a parameter are instances,
    /// as an operation's are (`set_enclosing_op`): each requirement in `entries`, `Additive[T =
    /// x.T]` for `x: Additive` (`SupplySource::Instance`), licenses the body's calls at `x.T`
    /// and is a slot of the body's frame, after the chain the lambda is written in
    /// ([`DictChain::with_instance_binders`]). Answers each binder with its slot's name, which
    /// the lambda's application fills from the argument.
    pub(super) fn hold_instance_binders(
        &mut self,
        kb: &mut KnowledgeBase,
        entries: Vec<RequiresEntry>,
    ) -> Rc<[(Symbol, Symbol)]> {
        let mut licence = (*self.op_requires).clone();
        licence.extend(entries.iter().cloned());
        self.op_requires = Rc::new(licence);
        let binders: Vec<Symbol> = entries
            .iter()
            .map(|e| match e.supply {
                SupplySource::Instance { param } => param,
                _ => unreachable!("a lambda's instance requirement is supplied by its parameter"),
            })
            .collect();
        let normalized: Vec<RequiresEntry> = entries
            .iter()
            .map(|e| normalize_op_requires_entry(kb, e))
            .collect();
        let (chain, names) = self
            .enclosing_frame_chain()
            .clone()
            .with_instance_binders(kb, normalized);
        self.enclosing_op_chain = Some(chain);
        binders.into_iter().zip(names).collect()
    }

    /// WI-822 LEG 1 — the operation whose body is being checked (see the field doc).
    pub(super) fn enclosing_op(&self) -> Option<Symbol> {
        self.enclosing_op
    }

    /// The text is what the evaluator runs: an operation's body, or a constant's value,
    /// which is typed and stored as one (kernel-language.md §5.9). A call there that
    /// names a carrier with no provision to answer it has nothing later to rescue it —
    /// a rule-body goal has the resolver, which suspends, and its own owner for the
    /// question (`check_rule_body_requirements`). So the refusals written for "an
    /// operation body only" ask this, and a constant's value is held to them.
    pub(super) fn in_evaluated_body(&self) -> bool {
        self.enclosing_op.is_some() || self.enclosing_const.is_some()
    }

    /// WI-282: install the enclosing rule's De Bruijn var → type map (see the
    /// field doc). `Rc` clone is a refcount bump.
    pub fn set_debruijn_types(&mut self, types: Rc<HashMap<u32, Value>>) {
        self.clause_vars = ClauseVars::Rule(types);
    }

    /// 077 S3.5c item 6: install a query's variable → type map, keyed by the variable's id
    /// ([`ClauseVars::Query`]).
    pub(super) fn set_query_var_types(&mut self, types: Rc<HashMap<VarId, Value>>) {
        self.clause_vars = ClauseVars::Query(types);
    }

    /// WI-282: the type a rule body's `Expr::Var(Var::DeBruijn(idx))` was
    /// constrained to by the goals, or `None` for a genuinely-free body var.
    pub(super) fn lookup_debruijn(&self, idx: u32) -> Option<Value> {
        match &self.clause_vars {
            ClauseVars::Rule(types) => types.get(&idx).cloned(),
            ClauseVars::None | ClauseVars::Query(_) => None,
        }
    }

    /// 077 S3.5c item 6: the type of the query's variable `var` at its occurrence `leaf`: the
    /// type `leaf` is stamped at, else the one the query's typing gives `var`. `None` where
    /// `var` is no variable of the query being walked — a binder's, read by its name.
    pub(super) fn lookup_query_var(&self, var: VarId, leaf: &NodeOccurrence) -> Option<Value> {
        match &self.clause_vars {
            ClauseVars::Query(types) => types.get(&var).map(|ty| leaf.inferred_type().unwrap_or_else(|| ty.clone())),
            ClauseVars::None | ClauseVars::Rule(_) => None,
        }
    }

    /// The type of the clause variable `leaf` is (`var`): a rule's by its index, a query's by
    /// its id. `None` for another variable, or one the clause gives no type.
    pub(super) fn lookup_clause_var(&self, var: Var, leaf: &NodeOccurrence) -> Option<Value> {
        match var {
            Var::DeBruijn(idx) => self.lookup_debruijn(idx),
            Var::Global(vid) => self.lookup_query_var(vid, leaf),
            _ => None,
        }
    }

    /// Every type the enclosing clause gives a variable, in no order.
    pub(super) fn clause_var_types(&self) -> Box<dyn Iterator<Item = &Value> + '_> {
        match &self.clause_vars {
            ClauseVars::None => Box::new(std::iter::empty()),
            ClauseVars::Rule(types) => Box::new(types.values()),
            ClauseVars::Query(types) => Box::new(types.values()),
        }
    }

    /// WI-424/WI-942 — install the body's param-var → rigid map (see the
    /// [`Self::param_rigids`] field doc). `sort_rigid_len` is how many leading
    /// entries belong to the enclosing SORT; the rest are the operation's own.
    ///
    /// WI-20261001-89WZR — and `rigidify`, the substitution the bridge was read out of
    /// (see [`Self::body_rigidify`]).
    pub fn set_param_rigids(
        &mut self,
        rigids: Rc<Vec<(VarId, TermId)>>,
        sort_rigid_len: usize,
        rigidify: Rc<Substitution>,
    ) {
        debug_assert!(
            sort_rigid_len <= rigids.len(),
            "sort prefix longer than the list"
        );
        debug_assert!(
            rigids.iter().all(|(vid, rigid)| matches!(
                rigidify.resolve_as_value(*vid),
                Some(Value::Term { id, .. }) if id == rigid
            )),
            "the rigid bridge is not read out of the substitution it is installed with"
        );
        self.param_rigids = rigids;
        self.sort_rigid_len = sort_rigid_len;
        self.body_rigidify = rigidify;
    }

    /// The substitution that rigidified this body's signature — see the field.
    pub(super) fn body_rigidify(&self) -> &Substitution {
        &self.body_rigidify
    }

    /// EVERY type param in scope for this body — the bridge every σ-class
    /// comparison must use, since an op-declared param is as much a parameter as
    /// a sort-declared one (§5.2: "both scopes, one list").
    pub(super) fn param_rigids(&self) -> &[(VarId, TermId)] {
        &self.param_rigids
    }

    /// The ENCLOSING SORT's params alone — "this instance's parameters". A same-sort
    /// sibling call's placement wants exactly these; see the field doc.
    pub(super) fn enclosing_instance_param_rigids(&self) -> &[(VarId, TermId)] {
        &self.param_rigids[..self.sort_rigid_len]
    }

    /// Set the sort whose body is currently being type-checked and
    /// snapshot its **direct** `requires` chain (cheap-ish: one
    /// `SortRequiresInfo` scan via `direct_requires_chain`). `check_apply`
    /// reads the cached chain per spec-op dispatch without re-walking
    /// facts.
    ///
    /// WI-239: direct (not flat-transitive) so the slot indices
    /// `find_requires_slot` / `build_dep_projection` / `FromScope`
    /// produce line up with `synth_req_names` (also direct). A transitive
    /// spec reached through a direct require is located by
    /// `find_requires_location` instead.
    /// WI-869 / proposal 066 §7: the snapshot is a DICTIONARY chain
    /// (`provider_dict_chain`), not the declared `requires` chain — here the SORT-LEVEL
    /// one; [`Self::set_enclosing_op`] replaces it with the chain of the provision the
    /// operation is written in, whose `:- goals` are the evidence its member bodies
    /// dispatch through (`Pair.compare` reads `WeakOrd[A]` from a slot only `provides
    /// WeakOrd[Pair] :- WeakOrd[A], …` puts there). Identical for a sort with no
    /// conditional provision.
    ///
    /// WI-822 LEG 1: this installs the SORT half only. [`Self::set_enclosing_op`]
    /// runs next and appends the operation's own `requires` when it writes any, so
    /// the two calls must stay in that order — the op setter composes ONTO what this
    /// one left.
    pub fn set_enclosing_sort(&mut self, kb: &mut KnowledgeBase, sort: Option<Symbol>) {
        self.enclosing_sort = sort;
        // Proposal 066 §7: the SORT-LEVEL chain until [`Self::set_enclosing_op`] names
        // the provision the body is a member of — the safe default, so a body checked
        // with a sort and no operation reads no provision's conditions.
        self.enclosing_chain = match sort {
            Some(s) => provider_dict_entries(kb, s, None),
            None => DictChain::empty(),
        };
    }

    pub fn enclosing_sort(&self) -> Option<Symbol> {
        self.enclosing_sort
    }

    /// WI-977 — THE SCOPE THE CODE BEING CHECKED IS WRITTEN IN, for a diagnostic that
    /// must name it (§8.6) and for the `internal` visibility question that diagnostic
    /// reports. TWO contexts reach it today, each carrying its own answer:
    ///
    ///  * an OPERATION body — `enclosing_op`, the operation's own scope;
    ///  * a RULE body — `rule_scope`, the rule's `domain`;
    ///  * `None` everywhere else, which [`written_scope`] reads as the GLOBAL
    ///    scope — the scope a file's top-level declarations are written in.
    ///
    /// Read through [`written_scope`], which answers for the occurrence asked about:
    /// the text of a rewrite fired in this code is its rule's and not this code's.
    ///
    /// The `enclosing_sort` arm is a THIRD answer that nothing currently selects, and
    /// it is kept deliberately rather than as an oversight: `set_enclosing_sort` has
    /// one caller, the operation-body loop, which unconditionally calls
    /// `set_enclosing_op` twelve lines later, so `enclosing_op` is `Some` whenever
    /// `enclosing_sort` is. A future sweep that installs only the sort would then get
    /// the right granularity's nearest available answer instead of falling through to
    /// the global scope — but it would still be one scope OUT from where its code is
    /// written, which is the split this ticket closed. A sweep in that position should
    /// set its own scope, as `type_rule_bodies` does.
    ///
    /// Not `enclosing_sort` alone, which is one scope OUT of an operation body and
    /// made the typer disagree with the loader about the same code. MEASURED, one
    /// file, two rows: `unresolved name 'Nope' in scope 'wi977r.peek.Peeker.other'`
    /// from the loader (which reads `current_scope`, the operation's) beside
    /// `cannot be referenced from scope 'wi977r.peek.Peeker'` from here — one
    /// question, two answers, which is the split this ticket exists to close.
    ///
    /// THE RULE-BODY ARM IS NOT COSMETIC, and assuming it was cost a regression:
    /// `set_enclosing_sort` has ONE caller, the operation-body loop, so before
    /// `rule_scope` existed EVERY rule body answered `None` here — not just top-level
    /// code, as this doc then claimed. With [`written_scope`] reading `None` as
    /// the global scope, a rule written INSIDE the declaring sort and projecting its
    /// own `internal` field became a hard load error
    /// (`'x' is internal to '…Point' and cannot be referenced from scope '<global>'`).
    /// The whole workspace stayed green: no fixture projected an internal field from a
    /// rule body until `a_rule_inside_the_declaring_sort_sees_its_internal_field`.
    ///
    /// THE TWO ARMS CHANGE THE VISIBILITY VERDICT DIFFERENTLY, and only one of them is
    /// a narrowing. For an OPERATION body this is purely a rename: `scan_operation_params`
    /// installs an `is_enclosing` link from each op scope to its declaring scope, so an
    /// op scope's chain is a strict SUPERSET of its sort's and
    /// [`crate::intern::SymbolTable::internal_visible_from`] cannot hide a name that was
    /// visible before. For a RULE body it is a WIDENING — from no check at all — so
    /// programs that loaded before can now be refused; that is the §8.6 rule finally
    /// being enforced there, pinned by
    /// `a_rule_outside_the_declaring_sort_is_refused_naming_the_rules_scope`, and its
    /// in-scope counterpart by `a_rule_inside_the_declaring_sort_sees_its_internal_field`.
    /// Migration risk measured: one `internal entity` exists across `stdlib/`,
    /// `examples/` and `anthill-todo/`, projected only inside its own sort.
    pub(super) fn referencing_scope(&self, kb: &KnowledgeBase) -> Option<ScopeId> {
        match self.enclosing_op {
            Some(op) => Some(kb.symbols.operation_scope(op)),
            None => self.rule_scope.or(self.enclosing_sort).map(|s| kb.symbols.scope_id(s)),
        }
    }

    /// The domain the rule being typed is written in — its sort or namespace — where this env
    /// types a rule body.
    pub(super) fn rule_domain(&self) -> Option<Symbol> {
        self.rule_scope
    }

    /// WI-977 — see [`Self::rule_scope`]. Set once per rule by the rule-body sweep.
    pub(super) fn set_rule_scope(&mut self, domain: Symbol) {
        self.rule_scope = Some(domain);
    }

    /// See [`Self::rule_held_specs`]. Set once per rule by the rule-body sweep.
    pub(super) fn set_rule_held_specs(&mut self, specs: Vec<Value>, type_vars: Vec<VarId>) {
        self.rule_held_specs = Rc::new(specs);
        self.rule_type_vars = Rc::new(type_vars);
    }

    /// See [`Self::rule_reads_woven`]. Set once per rule by the rule-body sweep.
    pub(super) fn set_rule_reads_woven(&mut self, woven: bool) {
        self.rule_reads_woven = woven;
    }

    /// Are the rule's calls woven through the dictionaries it holds? See the field.
    pub(super) fn rule_reads_woven(&self) -> bool {
        self.rule_reads_woven
    }

    pub(super) fn rule_type_vars(&self) -> Rc<Vec<VarId>> {
        Rc::clone(&self.rule_type_vars)
    }

    pub(super) fn rule_held_specs(&self) -> &[Value] {
        &self.rule_held_specs
    }

    /// The enclosing SORT's slots alone.
    ///
    /// WI-822 LEG 1 — THE SORT HALF, and the narrowing is the ticket's central
    /// decision rather than an omission. Widening this to the composed chain was
    /// MEASURED then: 30 tests across wi842/wi843/wi855/wi876/wi886/wi869 flipped from
    /// a working value-directed dispatch to an unbound slot.
    ///
    /// The op half is read through [`op_scoped_defer_location`], by the pre-check that
    /// defers a body call to a frame slot and by the dispatch arms that license one.
    pub(super) fn enclosing_requires(&self) -> &[RequiresEntry] {
        self.enclosing_chain.entries()
    }

    /// WI-1033 — the enclosing SORT's chain AS A [`DictChain`]. A chain's slot INDICES
    /// and its slot NAMES must come from one value or they drift, which is why a reader
    /// that needs both takes this rather than [`Self::enclosing_requires`]'s entries.
    ///
    /// WI-20260921-159S9 — NO LONGER THE INSTANCE-DICTIONARY BUILDERS' CHAIN. They take
    /// [`Self::enclosing_frame_chain`] now, so an op-scoped slot forwards a dictionary
    /// too; this remains the SORT half for the readers that genuinely mean the sort's
    /// own — the eta same-sort test, the `__req_self` capture, and `serves`.
    pub(super) fn enclosing_dict_chain(&self) -> &DictChain {
        &self.enclosing_chain
    }

    /// WI-822 LEG 1 — the enclosing OPERATION's frame chain: the sort's slots then its
    /// own. Identical to [`Self::enclosing_dict_chain`] for an operation that writes no
    /// `requires`, which is nearly all of them.
    ///
    /// WI-20260921-159S9 — **AND THIS IS NOW THE INSTANCE-DICTIONARY BUILDERS' CHAIN
    /// TOO.** The `enclosing_op_chain` field doc used to name two readers and say the
    /// builders must NOT be a third; that restriction is lifted, and the field doc on
    /// [`Self::enclosing_chain`] records what replaced its premise. The DEFER decision
    /// ([`Self::enclosing_requires`]) is still the sort half and is a different question.
    pub(super) fn enclosing_frame_chain(&self) -> &DictChain {
        self.enclosing_op_chain
            .as_ref()
            .unwrap_or(&self.enclosing_chain)
    }

    /// WI-20260918-CKD4J — the operation's own `requires`, as the resolver's
    /// [`ResolutionScope::sub_goal_requires`]. Their `FromScope` index is offset by
    /// [`Self::enclosing_requires`]'s length, which names the right frame slot only
    /// because that sort half IS the frame chain's prefix — asserted, not assumed.
    pub(super) fn sub_goal_requires(&self) -> &[RequiresEntry] {
        let frame = self.enclosing_frame_chain();
        debug_assert_eq!(
            frame.sort_len(),
            self.enclosing_requires().len(),
            "CKD4J: the frame chain's sort half must be the enclosing sort's chain, or \
             an op-half `FromScope` index names the wrong slot"
        );
        frame.op_entries()
    }

    pub fn bind_var(&mut self, name: Symbol, ty: Value) {
        // WI-20261221-0H36M — a name is a path, named at the type it is bound at: the body's
        // record reads it there, and at another type only where a name of it is bound at that
        // one too ([`PathOpenings::aliased_at`]).
        self.path_openings.aliased_at(vec![name], &ty);
        self.var_bindings.insert(name, ty);
    }

    /// A name bound for ONE READING alone — a sibling of a binder list, at the type it is read
    /// at while its list is closed ([`read_list_in_order`]) — and not as the body binds it: the
    /// body's record is not told the name is a path at that type ([`Self::bind_var`]), the
    /// binding the body makes later being what it reads.
    pub(super) fn bind_var_for_a_reading(&mut self, name: Symbol, ty: Value) {
        self.var_bindings.insert(name, ty);
    }

    pub fn lookup_var(&self, name: Symbol) -> Option<Value> {
        self.var_bindings.get(&name).cloned()
    }

    /// WI-20260904-50B2K part (c), step 2 — every TYPE this environment binds a name to.
    /// The one reader is [`WalkSolutions::generalize_for_arrow`]'s side condition, which
    /// must not quantify a variable the environment still holds.
    ///
    /// **BOTH MAPS.** An environment holds types in two: `var_bindings` for a lexical name
    /// and `clause_vars` for a rule body's or a query's `?x`. The first cut yielded only the first,
    /// which made a SOUNDNESS side condition a census of half its subject — and a
    /// half-census is exactly how the first version of this guard failed (it read the arrow
    /// and not the environment at all, and quantified an enclosing lambda's binder).
    /// /code-review found it. No witness: today's rule-body var types are inert
    /// placeholders, so nothing in the corpus separates one map from two.
    pub(crate) fn bound_types(&self) -> impl Iterator<Item = &Value> {
        self.var_bindings.values().chain(self.clause_var_types())
    }

    /// WI-400 increment C: record that `name` aliases the canonical receiver `path`
    /// (`let y = z` ⟹ `name = y`, `path = [z]`). The path's head is de-aliased first, so
    /// the stored path is fully canonical (transitive `let w = y` resolves to `y`'s
    /// target). A path that is already the name itself (`let y = y`, degenerate) records
    /// nothing — and **clears** any stale alias under `name`, since a re-bind of a
    /// previously-aliased name must not keep pointing at the old receiver (soundness: a
    /// shadowing `let y = …` rebinds `y`'s identity).
    pub(super) fn bind_receiver_alias(&mut self, name: Symbol, path: Vec<Symbol>) {
        let canon = self.canonicalize_receiver_path(path);
        if canon.first() == Some(&name) && canon.len() == 1 {
            self.receiver_aliases.remove(&name);
            return;
        }
        self.receiver_aliases.insert(name, canon);
    }

    /// WI-400 increment C: drop any receiver alias under `name`. Called when `name` is
    /// re-bound to an UNSTABLE value (`let y = f()`): the old alias is stale and keeping it
    /// would canonicalize `y`'s projection to the previous receiver — a false accept.
    pub(super) fn clear_receiver_alias(&mut self, name: Symbol) {
        self.receiver_aliases.remove(&name);
    }

    /// WI-400 increment C: rewrite a receiver path's HEAD through the alias map (the head
    /// is replaced by its canonical path, the trailing field segments preserved):
    /// `[y, f]` with `y → [s, provider]` ⟹ `[s, provider, f]`. One hop suffices because
    /// stored aliases are already de-aliased at record time.
    pub(super) fn canonicalize_receiver_path(&self, path: Vec<Symbol>) -> Vec<Symbol> {
        canonical_receiver_path(&self.receiver_aliases, path)
    }

    pub(super) fn receiver_aliases(&self) -> &HashMap<Symbol, Vec<Symbol>> {
        &self.receiver_aliases
    }

    /// This body's record of what its paths' field reads opened ([`PathOpenings`]).
    pub(super) fn path_openings(&self) -> &PathOpenings {
        &self.path_openings
    }

    /// WI-20260824-PAPX0: record that `name` denotes the type `node` names.
    pub(super) fn bind_type_denotation(&mut self, name: Symbol, node: Rc<NodeOccurrence>) {
        self.type_denotations.insert(name, node);
    }

    /// WI-20260824-PAPX0: drop any denotation under `name`. Called when `name` is
    /// re-bound to anything that is NOT a written type, for the same soundness
    /// reason [`Self::clear_receiver_alias`] states: a shadowing `let t = …`
    /// rebinds `t`'s identity, and keeping the outer denotation would resolve
    /// `t.m` in a sort the inner `t` has nothing to do with — a false accept,
    /// not a missed one.
    pub(super) fn clear_type_denotation(&mut self, name: Symbol) {
        self.type_denotations.remove(&name);
    }

    /// WI-20260824-PAPX0: the `Expr::TypeValue` occurrence `name` denotes, if any.
    pub(super) fn type_denotation(&self, name: Symbol) -> Option<&Rc<NodeOccurrence>> {
        self.type_denotations.get(&name)
    }

    /// Does a name in scope denote a written type?
    pub(super) fn has_type_denotations(&self) -> bool {
        !self.type_denotations.is_empty()
    }

}

/// [`TypingEnv::canonicalize_receiver_path`] over a bare alias map, for a reader that holds the
/// map and no environment (a rule body has no `let` aliases, so it passes an empty one).
pub(super) fn canonical_receiver_path(
    aliases: &HashMap<Symbol, Vec<Symbol>>,
    path: Vec<Symbol>,
) -> Vec<Symbol> {
    let Some((head, rest)) = path.split_first() else {
        return path;
    };
    match aliases.get(head) {
        Some(canon_head) => {
            let mut out = canon_head.clone();
            out.extend_from_slice(rest);
            out
        }
        None => path,
    }
}

// ── Proposal 050 (WI-537): FlowEnv — the local logical storage Γ ────
//
// Γ, the flow-sensitive logical environment: the facts that hold at a program
// point. This is LOGICAL storage (proved / refuted by the SLD resolver) — a
// DIFFERENT thing from `TypingEnv` (a set of types, driven by type deduction),
// because type deduction is not logical deduction. The two are bundled by
// `Env` and forked together with control flow, but kept distinct concerns.
//
// Backed by a discrimination tree — the same structure the KB indexes facts
// with — so Γ membership is a structural query in the same vocabulary a `rule`
// body / 048 guard speaks, and a fact over an op parameter (which skolemizes to
// `Var::Rigid`) indexes as a `RigidVar` constant (WI-537's `ViewHead` refactor)
// rather than collapsing to the un-insertable `Opaque`.
#[derive(Clone)]
pub struct FlowEnv {
    /// Γ as a discrimination-tree fact index. Leaf = the fact `Value` itself,
    /// so a membership match resolves the fact head faithfully (the WI-348
    /// named-order path via `query_resolved_value`). `Rc`: an unchanged Γ
    /// clones as a refcount bump on the per-Visit `Env` clone; `assume` is
    /// copy-on-write — `Rc::make_mut` clones the (shallow) tree only at a fork.
    pub(super) facts: Rc<SubstTree<Value>>,
    /// The EIGENVARIABLES of the proof this environment belongs to — the opaque
    /// constants `proof_verify`'s contract σ substituted for the operation's
    /// parameters, so that discharging the contract about them discharges it for every
    /// input.
    ///
    /// HERE, NOT ON THE KB, and the placement is the point. These are per-proof and
    /// dead the moment the proof returns; they have exactly `gamma`'s scope, and
    /// `ResolveConfig::gamma`'s own doc states that criterion — "`None` for every
    /// ordinary resolution … global to one resolve call, so it rides the config". On
    /// the KB the set grew for the KB's lifetime, forced a `layer.rs` monotone-vs-scoped
    /// decision that need not exist, and — because the typer calls `prove_from_gamma`
    /// for every `if`/`match` guard discharge, not only for contract proofs — made
    /// every later Γ-bridge goal pay a skolem walk for constants no contract had put
    /// there. Riding the env makes "empty outside a contract proof" structural rather
    /// than an argument about symbol uniqueness.
    ///
    /// `Rc` for the same reason `facts` is: an unchanged env clones as a refcount bump.
    pub(super) skolems: Rc<crate::kb::resolve::OpaqueSkolems>,
    /// Proposal 050.1 — the branch of the body this Γ holds at, as the forks above it took
    /// it ([`BranchPath`]). Forked with Γ at an `if` and at each `match` arm, and read with
    /// the memory record's connections, each of which carries the branch it was made in.
    pub(super) branch: BranchPath,
    /// Proposal 050.1 — where the innermost `match` arm this Γ holds in began, in the order
    /// the memory record binds names ([`TypingEnv::memory_mark`]): the arm's end charges the
    /// names bound since. 0 outside an arm.
    pub(super) scope_mark: usize,
    /// Proposal 050.1 — the body's memory record this Γ answers `memory_alias` and
    /// `memory_maybe_connected` from ([`FlowEnv::memory_view`]); set where a body's typing
    /// starts ([`Env::with_gamma`]). `None` for a Γ built outside one.
    pub(super) memory: Option<MemoryScope>,
}

impl FlowEnv {
    /// Γ₀ — the empty seed at body entry.
    pub fn empty() -> Self {
        FlowEnv {
            facts: Rc::new(SubstTree::new()),
            skolems: Rc::new(crate::kb::resolve::OpaqueSkolems::default()),
            branch: None,
            scope_mark: 0,
            memory: None,
        }
    }

    /// Record `sym` as one of this proof's eigenvariables — see [`Self::skolems`] — standing
    /// for a parameter whose declared type is, or is not, equal to itself by `Eq`'s law.
    /// Copy-on-write, like [`Self::assume`].
    pub fn with_skolem(&self, sym: Symbol, self_equal_by_law: bool) -> FlowEnv {
        let mut next = self.clone();
        let skolems = Rc::make_mut(&mut next.skolems);
        skolems.all.insert(sym);
        if !self_equal_by_law {
            skolems.not_self_equal.insert(sym);
        }
        next
    }

    /// This env's eigenvariables, for seeding [`crate::kb::resolve::ResolveConfig`].
    pub(crate) fn skolems(&self) -> Rc<crate::kb::resolve::OpaqueSkolems> {
        Rc::clone(&self.skolems)
    }

    /// No facts yet (distinguishes the Γ₀ seed from a narrowed branch env).
    ///
    /// Deliberately says nothing about [`Self::skolems`]: this asks whether the flow
    /// has NARROWED anything, and a contract proof's eigenvariables are a property of
    /// the goal's vocabulary, not a fact anyone assumed.
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
    }

    /// Extend Γ with one more known fact, returning the narrowed env (the `if`
    /// fork puts the branch condition / its negation here). Copy-on-write
    /// path-copy: `Rc::make_mut` clones only the nodes along the inserted path —
    /// the discrim tree is persistent ([`crate::kb::discrim`]) — sharing the rest of
    /// Γ with the parent.
    ///
    /// EVERY fact is normalized to the Γ vocabulary ([`goal_form`]) on the way
    /// in — WI-756, and the reason this takes `&mut KnowledgeBase`. A producer
    /// hands over a raw source occurrence, in which a nullary constructor and a
    /// binder are the same `var_ref` shape; a consumer's goal has crossed the
    /// goal-lowering boundary, where they are not. Γ is matched STRUCTURALLY, so
    /// the two must be in one form or a fact simply never discharges its goal.
    ///
    /// A fact the discrim tree cannot index — a raw `if`-condition occurrence
    /// with an elaborated / `Opaque` (or functor-less tuple/unit) head ANYWHERE
    /// in its structure, not just at the top — is NOT inserted, and that loses
    /// nothing: it could never unify with a clean goal-shaped membership query
    /// (the goal heads as a `Functor`), so it could never discharge anything.
    /// We skip it here (`view_is_indexable`) rather than weaken
    /// `insert_pattern`'s rule-head invariant (it rightly panics on such heads).
    ///
    /// WI-814 SHRANK the skipped set rather than changing this rule: an `if` /
    /// `let` / `lambda` / `match` condition (and the patterns they bind) now
    /// heads as a `Functor`, so such a fact is INSERTED where it used to be
    /// dropped — and the losslessness argument above is what says that is safe,
    /// since a goal of the same shape now heads as a `Functor` too and can
    /// actually match it. Γ grows in exchange; the dedup probe below is what
    /// keeps that from compounding.
    pub fn assume(&self, kb: &mut KnowledgeBase, fact: Value) -> FlowEnv {
        // HERE rather than at each producer, so the two sides share the vocabulary
        // by construction: `if` / `match` / `let` / an in-body proof's conclusion
        // all arrive through this one door, and so does a NEGATED `if` condition
        // (`negate_goal` rebuilds from the raw children — normalized on the way in).
        let fact = goal_form(kb, fact);
        if !crate::kb::discrim::view_is_indexable(kb, &fact) {
            return self.clone();
        }
        // Γ is a SET: re-assuming a structurally-identical fact adds nothing, so
        // skip both the insert and the `Rc::make_mut` path-copy. The `is_empty`
        // guard skips the membership probe outright for the common shallow-`if`
        // case (Γ₀ has nothing to match against). This keeps a deep chain of
        // *identical* branch conditions (`if true then … else (if true …)`)
        // O(depth): without dedup the repeated fact piles up duplicate leaves at
        // one terminal node and each path-copy clones that growing `leaves` Vec
        // → O(depth²). A *distinct* fact per level still grows Γ by one (the
        // genuine flow-sensitive cost); only exact repeats are elided.
        if self.holds(kb, &fact) {
            return self.clone();
        }
        let mut next = self.clone();
        Rc::make_mut(&mut next.facts).insert_pattern(kb, &fact, fact.clone());
        next
    }

    /// Is `fact`, in the Γ vocabulary ([`goal_form`]), one Γ holds?
    fn holds(&self, kb: &KnowledgeBase, fact: &Value) -> bool {
        !self.facts.is_empty()
            && self
                .facts
                .query_raw(kb, fact)
                .iter()
                .any(|(stored, _)| views_structurally_equal(kb, stored, fact))
    }

    /// Does Γ hold `goal` word for word? Asked before the goal is made ready to be evaluated: a
    /// fact is never evaluated, and stays as it was written.
    pub(super) fn holds_as_written(&self, kb: &mut KnowledgeBase, goal: &Value) -> bool {
        if self.facts.is_empty() {
            return false;
        }
        let goal = goal_form(kb, goal.clone());
        crate::kb::discrim::view_is_indexable(kb, &goal) && self.holds(kb, &goal)
    }

    /// The Γ index, to hand to the resolver as its [`ResolveConfig::gamma`]
    /// overlay (the bridge below). `Rc` clone — a refcount bump.
    pub(super) fn index(&self) -> Rc<SubstTree<Value>> {
        Rc::clone(&self.facts)
    }
}

// ── Proposal 050 (WI-537): Env — the threaded carrier ──────────────
//
// The typer threads ONE `Env` bundling the two distinct environments:
// `TypingEnv` (a set of types — type deduction) and `FlowEnv` (Γ, the local
// logical storage — logical deduction). They fork together with control flow
// but stay separate concerns. `Env` is cheap to clone (two `Rc` bumps) so it
// is threaded by value; `Deref<Target = TypingEnv>` keeps every existing
// type-deduction access (`env.var_binding(..)`, and `check_apply(kb, &env, ..)`
// via deref coercion) untouched, while the new logical-storage access is the
// explicit `env.flow`.
#[derive(Clone)]
pub struct Env {
    pub types: Rc<TypingEnv>,
    pub flow: FlowEnv,
    /// WI-20261020-JV9J6 — for a construction, a tuple or a literal that holds a function value:
    /// the type of its slot at the instance the construction round it is expected at. IT TYPES
    /// THE FUNCTION VALUES WRITTEN IN THE NODE AND DECIDES NOTHING ELSE. A visit's `expected`
    /// takes part in the node's check — a ground one declares a literal's element type — and a
    /// parameter a construction instantiates is its arguments' to say, never the expectation's
    /// (kernel-language §4.6), so the instance does not travel as one. Taken by the visit it is
    /// handed to (`visit_type`): every child starts without one.
    pub(super) typed_at: Option<Value>,
}

impl Env {
    /// Seed at the typer boundary: a borrowed `TypingEnv` + the Γ₀ its entry point
    /// supplies.
    ///
    /// WI-K88TN made Γ₀ a PARAMETER rather than always [`FlowEnv::empty`]. Proposal 050
    /// reads a precondition as a Hoare ASSUMPTION inside the body, so an operation's own
    /// value `requires` is knowledge its body may use; [`op_requires_gamma`] builds that
    /// seed and `check_operation_bodies` is its one supplier. Every other entry passes
    /// the empty Γ₀ — a rule body and a nested type-check have no enclosing contract to
    /// assume — and passes it EXPLICITLY, so a new entry point has to say which it means
    /// instead of inheriting an invisible default.
    pub(super) fn with_gamma(types: &TypingEnv, flow: FlowEnv) -> Self {
        Env {
            types: Rc::new(types.clone()),
            flow: flow.with_memory(types.memory_scope()),
            typed_at: None,
        }
    }

    /// This env for a visit of a node whose function values are typed at `at`
    /// ([`Self::typed_at`]).
    pub(super) fn typing_function_values_at(mut self, at: Option<Value>) -> Self {
        self.typed_at = at;
        self
    }

    /// Re-wrap with an extended type context (entering a let / lambda / match
    /// arm), carrying the SAME Γ forward (the binding narrows types, not Γ).
    pub(super) fn with_types(&self, types: TypingEnv) -> Self {
        Env {
            types: Rc::new(types),
            flow: self.flow.clone(),
            typed_at: self.typed_at.clone(),
        }
    }

    /// This env for text written as an operation body is ([`TypingEnv::as_operation_body_text`]).
    pub(super) fn as_operation_body_text(self) -> Self {
        match self.types.as_operation_body_text() {
            Some(types) => self.with_types(types),
            None => self,
        }
    }

    /// This env for the children of `occ` ([`TypingEnv::under`]).
    pub(super) fn under(self, occ: &NodeOccurrence) -> Self {
        match self.types.under(occ) {
            Some(types) => self.with_types(types),
            None => self,
        }
    }

    /// Re-wrap with a narrowed Γ (the `if` fork), sharing the SAME types.
    pub(super) fn with_flow(&self, flow: FlowEnv) -> Self {
        Env {
            types: Rc::clone(&self.types),
            flow,
            typed_at: self.typed_at.clone(),
        }
    }
}

impl std::ops::Deref for Env {
    type Target = TypingEnv;
    fn deref(&self) -> &TypingEnv {
        &self.types
    }
}
