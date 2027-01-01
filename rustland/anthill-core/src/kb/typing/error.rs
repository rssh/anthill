//! `TypeError` — every refusal the typer can raise — with its context types and
//! its rendering (`format`, and the `LoadError` conversion).

use super::*;

// ── TypeError ──────────────────────────────────────────────────

/// WI-1119 — a dot receiver that is a `requires`-constrainable TYPE PARAMETER: what the
/// [`TypeError::DotDispatchNoMatch`] refusal names when the member reached no spec. Both
/// halves are computed where the ladder ran, not re-derived at rendering: `specs` is the
/// set [`constraining_spec_definers`] actually searched, so an EMPTY one says "the
/// parameter is unconstrained" and a populated one says "these constrain it and none
/// declares the member" — two different repairs.
#[derive(Clone, Debug)]
pub struct ConstrainedParamReceiver {
    /// The parameter as written, rendered — `?PT`.
    pub param: String,
    /// The specs constraining it, from both chain sources, transitively.
    pub specs: Vec<Symbol>,
}

/// WI-1119 — the half of a [`TypeError::DotDispatchNoMatch`] on a type-parameter receiver
/// that says what to DO, shared by the `format` and `LoadError` faces so the two cannot
/// drift. Two repairs, told apart by whether anything constrains the parameter at all:
/// write a `requires` clause, or reach for a member one of the clauses actually declares.
fn constrained_param_repair(kb: &KnowledgeBase, specs: &[Symbol], member: &str) -> String {
    if specs.is_empty() {
        return format!(
            "no `requires` clause constrains it, so no spec declares '{member}' for it — \
             add one on the operation or its sort",
        );
    }
    format!(
        "the specs constraining it declare no '{}' ({})",
        member,
        specs
            .iter()
            .map(|s| kb.qualified_name_of(*s).to_string())
            .collect::<Vec<_>>()
            .join(", "),
    )
}

/// WI-1119 — [`TypeError::AmbiguousConstrainedParamMember`]'s body, shared by both faces.
/// Names each tied spec and the qualified spelling that settles it: unlike a supplier tie
/// (`AmbiguousSpecOpDispatch`), this one always HAS a repair the author can write, because
/// the ambiguity is in the member NAME and qualifying the call removes it.
fn ambiguous_constrained_param_message(
    kb: &KnowledgeBase,
    member: &str,
    receiver: &str,
    specs: &[Symbol],
) -> String {
    format!(
        "ambiguous member '{}' on `{}`: {} constrain it and each declares '{}' — \
         neither refines the other, so write the call qualified ({}) to say which",
        member,
        receiver,
        specs
            .iter()
            .map(|s| kb.qualified_name_of(*s).to_string())
            .collect::<Vec<_>>()
            .join(" and "),
        member,
        // QUALIFIED, not short-named: two tied specs may share a short name in different
        // namespaces (`a.Desc` and `b.Desc`), and the short form would then print the same
        // suggestion twice — neither of which disambiguates at the call site either. The
        // qualified name is a writable spelling, so the repair stays one the author can
        // paste.
        specs
            .iter()
            .map(|s| format!("{}.{}(…)", kb.qualified_name_of(*s), member))
            .collect::<Vec<_>>()
            .join(" or "),
    )
}

/// Which site owes the requirement an [`TypeError::UnsatisfiableRequirement`] refuses: a
/// call of the operation, the operation used as a function value, or a construction of an
/// entity of the sort that declares the requirement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequirementUse {
    Call,
    FunctionValue,
    Construction,
}

impl RequirementUse {
    /// The site, as a refusal names it.
    pub(super) fn site(self) -> &'static str {
        match self {
            RequirementUse::Call | RequirementUse::FunctionValue => "call site",
            RequirementUse::Construction => "construction",
        }
    }
}

/// The body a [`TypeError::NoProvisionAtCarriers`] call is written in, which decides the
/// second repair: a rule clause takes the requirement on with its head's introducer and a
/// guard, an operation with a `requires` line, and a constant's value has no way to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallBody {
    Rule,
    Operation,
    Constant,
}

impl CallBody {
    /// What declares no requirement of its own, as the refusal names it.
    fn declarer(self) -> &'static str {
        match self {
            CallBody::Rule => "this clause declares",
            CallBody::Operation => "this operation declares",
            CallBody::Constant => "a constant's value declares",
        }
    }

    /// Why the body cannot discharge the requirement: it declares none of the spec, or the one
    /// it declares (`declares`) does not cover the call — WI-20261122-CXR5B: `useB2[P](a: WIS,
    /// b: P) requires Spec2[B = P]` was told it "declares no `Spec2` requirement of its own".
    fn own_requirement(self, short: &str, declares: bool) -> String {
        if declares {
            format!("the `{short}` requirement {} does not cover it", self.declarer())
        } else {
            format!("{} no `{short}` requirement of its own", self.declarer())
        }
    }

    /// The repair that takes the requirement on in this body, after the provision; where the
    /// body declares one of the spec (`declares`), writing that one to cover the call.
    fn take_it_on_or_cover(self, short: &str, declares: bool) -> String {
        match (self, declares) {
            (CallBody::Operation, true) => {
                format!(", or write the operation's `requires {short}[…]` to cover it")
            }
            _ => self.take_it_on(short),
        }
    }

    /// The repair that takes the requirement on in this body, after the provision.
    fn take_it_on(self, short: &str) -> String {
        match self {
            CallBody::Rule => {
                ", or take the obligation on in this clause with the rule head's introducer and \
                 a guard"
                    .to_string()
            }
            CallBody::Operation => {
                format!(", or take the obligation on with `requires {short}[…]` on the operation")
            }
            CallBody::Constant => String::new(),
        }
    }
}

/// Where a `requires` that covers a spec operation's call is written, for the refusal that
/// asks for one ([`TypeError::MissingRequiresForSpecOp`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RequiresSite {
    /// In an operation's body: the operation's own `requires`, or its sort's where it is a
    /// member of one.
    Operation {
        op: Symbol,
        sort: Option<Symbol>,
    },
    /// In a rule's body: a `requires(…)` goal of the clause.
    Clause,
}

/// The position a rule-body [`TypeError::NamespaceAsGoal`] names.
const RULE_BODY_GOAL: &str = "rule-body goal";

#[derive(Clone, Debug)]
pub enum TypeError {
    /// Canonical type mismatch from `assert_compatible`. `context` is where
    /// in the program the mismatch was detected so the user-facing message
    /// can name the field/operation rather than just "type mismatch".
    TypeMismatch {
        span: Option<Span>,
        context: TypeErrorContext,
        // WI-342 (S2): carrier-agnostic `Value` — a denoted-bearing type
        // (a lambda's `Value::Node` arrow) flows straight into the diagnostic
        // without re-grounding. Rendered via `type_display_name_value`.
        expected: Value,
        actual: Value,
        // WI-510: source location of the `TypeError::TypeMismatch { … }`
        // construction, captured via the `#[track_caller]` `here()` helper.
        // `TypeMismatch`/`Other` both flatten a `TypeErrorContext` + `Value`s
        // into `LoadError::TypeMismatch` display strings, so two structurally
        // different checks can render identically (WI-509 debugging cost). This
        // marker is threaded into `LoadError::TypeMismatch.origin` so a mismatch
        // can be traced to its construction site without hand-instrumenting.
        site: &'static std::panic::Location<'static>,
        /// WI-20260824-Q0093 (`docs/design/055-implementation.md` §8, *wrong
        /// destination*) — WHAT THE MISMATCH QUOTES AFTER `got Type`: the value of a
        /// rejected type value, `Some("Cell[V = Int64]")`, printed as `expected String, got
        /// Type (Cell[V = Int64])`; for any other `Type`-valued expression its source text,
        /// `Some("u")`, `Some("xs.head()")` ([`quoted_type_value`]).
        ///
        /// It cannot be read off `actual`, and that is the whole reason for the field.
        /// `actual` is the expression's TYPE, and every type value has the same one —
        /// `Type` — so the pair renderer can only ever say `got Type`. What the author
        /// needs to see is which type, or which expression, it was: a bare `Leaf` in a
        /// `String` slot is most often a `Leaf()` with the parentheses left off, and §8
        /// asks for exactly that to be visible.
        ///
        /// `None` at every site that has no expression occurrence to ask — a check run
        /// between two types alone (a declared/actual signature pair) knows the types
        /// and nothing about what produced them. Filled by [`conformance_error`], which
        /// is the one renderer the op-argument, entity-field, let-annotation and
        /// op-return channels all route through.
        quoted: Option<String>,
    },
    NoParentSort {
        name: Symbol,
    },
    UnresolvedName {
        span: Option<Span>,
        name: Symbol,
    },
    /// A namespace named where a value is, alone or by a dotted path. A namespace has no
    /// value: the name resolved, and nothing it names can stand there.
    NamespaceHasNoValue {
        span: Option<Span>,
        namespace: Symbol,
    },
    /// A dotted name that names nothing, reported once for the whole name: `prefix`, a
    /// namespace or a sort, declares no `missing`, or — `prefix` is `None` — no `missing` is
    /// visible from `from_scope`, the first segment.
    DottedNameNamesNothing {
        span: Option<Span>,
        path: String,
        /// The prefix, and what it is as the refusal says it: `"namespace"` or `"sort"`.
        prefix: Option<(Symbol, &'static str)>,
        missing: String,
        from_scope: crate::intern::ScopeId,
    },
    /// Constructor symbol has no declared entity-field-types entry.
    /// Reported from `check_constructor_iter` when `entity_field_types`
    /// returns None for what looked like a constructor invocation.
    NoConstructor {
        span: Option<Span>,
        name: Symbol,
    },
    /// WI-20260902-JB6RS — a construction in an operation body that leaves out a field
    /// its entity declares, other than an `Option` (which an omitted field reads as
    /// `none`). It loaded, and the value built had no such field: reading it was an
    /// internal error at run time. A constructor's BARE name is this construction with no
    /// field (kernel-language.md §4.4), so this is also what a forgotten type bracket
    /// (`WorkItem` for `WorkItem[]`) meets.
    IncompleteConstruction {
        span: Option<Span>,
        ctor: Symbol,
        missing: Vec<Symbol>,
    },
    /// `check_apply_iter` was handed a functor symbol that is neither
    /// a known operation, a constructor, nor a var-bound arrow type.
    UnknownApplyFunctor {
        span: Option<Span>,
        name: Symbol,
    },
    /// WI-1058 — a compound term in a RULE BODY'S DATA slot whose functor names nothing.
    /// The argument-position half of WI-895, and a DIFFERENT claim from
    /// [`Self::UnknownApplyFunctor`]: a data slot is not a call site, so "expected a
    /// known operation" would be advice about the wrong thing. What is wrong is that the
    /// name resolves to no declaration at all, so the term can never match and the redex
    /// can never fire. Its goal-position twin is `LoadError::UndefinedRuleBodyGoal`, and
    /// the two share one head test (`KnowledgeBase::undefined_functor`).
    UndefinedDataFunctor {
        span: Option<Span>,
        name: Symbol,
    },
    /// A call in a rule body whose typed row holds `effect`, an effect other than `Error`, or
    /// a function a rule body hands over whose row holds one: a rule body performs no effect
    /// (kernel-language §5.3). `call` is the operation the call dispatched to, or the
    /// relation or operation the function is handed to (`handed`); `None` for a `let` or a
    /// `match`, whose body performs it.
    RuleBodyEffect {
        span: Option<Span>,
        /// The rule's head functor; `None` only if the head carries none.
        rule: Option<Symbol>,
        call: Option<Symbol>,
        handed: bool,
        effect: Value,
        site: &'static std::panic::Location<'static>,
    },
    /// WI-565: the refinement of [`TypeError::UnknownApplyFunctor`] for the specific case
    /// where the unresolved bare functor IS the short name of a MEMBER operation
    /// of one or more sorts (`owning_sorts`). A member's bare name is in scope
    /// only WITHIN its defining sort (a sibling member can bare-call it); from
    /// outside it must be qualified `Sort.member(…)` or dot-dispatched
    /// `receiver.member(…)`. The scoping is correct — this variant only carries a
    /// better diagnostic that names the owning sort(s) and the qualified/dot
    /// remedy, instead of the terse "unknown functor". `owning_sorts` is deduped
    /// (by qualified name) and sorted for a deterministic message.
    ///
    /// WI-898 widened it past member OPERATIONS to member EQUATION FUNCTORS (`ite`
    /// on `Bool`), which is why `dot_dispatchable` exists: only an operation answers
    /// `receiver.member(…)`, so the remedy names that spelling only when one is
    /// among the candidates.
    BareMemberCall {
        span: Option<Span>,
        member: Symbol,
        owning_sorts: SmallVec<[Symbol; 2]>,
        dot_dispatchable: bool,
    },
    /// WI-898: a citation of an EQUATION-INTRODUCED functor
    /// ([`crate::intern::SymbolKind::EquationFunctor`]) — `ite(gte(a, b), a, b)` —
    /// that the `@[simp]` rewriter left standing. Such a name denotes a function
    /// DEFINED BY REWRITING; a citation of it is answered before dispatch or not at
    /// all, so one that survives to the typer has nothing left to mean.
    ///
    /// IT IS THE DIAGNOSTIC WI-898 EXISTS FOR. The kind used to be `Goal`, which
    /// routed the name into WI-714's relation machinery; that found zero clauses
    /// (an equation's clauses are indexed under the `eq`/`unify` connective) and
    /// reported [`Self::UnresolvedName`] — a name that resolved perfectly well,
    /// described as unresolved, on exactly the spelling WI-894 recommends.
    ///
    /// `census` is [`crate::kb::simp_rewrite::equation_clause_census`]'s, taken at
    /// construction (the message needs a `&mut KnowledgeBase` the renderers do not
    /// have) — it decides WHICH of the two failures this is: inert clauses that want
    /// a `@[simp]` tag, or firing clauses none of which matched.
    UnreducedEquationFunctor {
        span: Option<Span>,
        functor: Symbol,
        census: crate::kb::simp_rewrite::ClauseCensus,
    },
    /// Spec-op dispatch found no impl whose per-call bindings match the
    /// inferred type arguments. `op` is the qualified spec-op symbol
    /// (e.g. `anthill.prelude.Additive.add`).
    ///
    /// WI-869 — `unmet` is the goal the search actually failed on, as the search
    /// itself rendered it (never re-derived here; the WI-828 rule). For a
    /// CONDITIONAL provision that is the condition, not the call: `Ord.compare`
    /// on a `Pair[Float, Int64]` is refused because `Ord[T = Float]` has no
    /// provider, and without naming it the message says only that the pair has no
    /// ordering — true, and useless for finding out why.
    DispatchNoMatch {
        span: Option<Span>,
        op: Symbol,
        unmet: Option<Box<DispatchFailure>>,
    },
    /// Spec-op dispatch found multiple impls and the call selected none —
    /// proposal 058 §4.1 **tier 3**, the refusal WI-843 moved here from load time.
    ///
    /// Before that move this variant said only "multiple impls match (coherence
    /// rule)", which was enough because the *declarations* had already been refused
    /// — the author's repair was to delete one, and the load error naming the pair
    /// said so. Now the pair is legal and this is the whole diagnostic, so it
    /// carries what the author needs AT the call: which providers answered, and the
    /// bracket that picks one. See [`crate::kb::load::LoadError::UnselectedInstance`].
    DispatchAmbiguous {
        span: Option<Span>,
        op: Symbol,
        /// The tie, by SYMBOL and stamped at the level it was observed — see
        /// [`InstanceTie`] for why both matter. Rendering (and the concreteness
        /// scan it needs) happens at `format` / `to_load_error`, not here.
        tie: InstanceTie,
        /// The call is written as a rule's own term, which takes no bracket; see
        /// [`render_call_tie`].
        in_rule_own_term: bool,
    },
    /// WI-1012 — the STATIC face of [`crate::eval::EvalError::AmbiguousSpecOpDispatch`]:
    /// a statically CONCRETE carrier has two or more runnable suppliers of one spec op
    /// ([`carrier_override_suppliers`]), so the WI-444 override pin declines and the
    /// program has not said which implementation to run. Same name as the eval variant
    /// on purpose — one refusal with two faces, like `MacroRejected` (WI-757).
    ///
    /// WHY IT IS NOT [`Self::DispatchAmbiguous`], verified rather than assumed: that
    /// variant's [`InstanceTie`] carries PROVIDER symbols, and for a route-1-vs-route-2
    /// tie both providers canonicalize to the SAME carrier — `render_instance_tie`
    /// would print `Leaf, Leaf` and advise a bracket that names one of two equal names,
    /// which describes a different failure entirely. This tie is between TEXTS supplying one carrier, so its candidates
    /// are rendered by SUPPLY ROUTE ([`SpecOpSupplier::render`]) — the only wording
    /// that can name an instance fact, which has no name of its own (058 §4.3).
    ///
    /// WHY AT LOAD AT ALL, given eval refuses it too: raising only at the call means
    /// `anthill check` passes on a program the interpreter will refuse, a tie in a
    /// branch that never runs never reports, and — the reason this exists — on the SLD
    /// path the refusal DEGRADES TO SILENCE, since `resolve.rs`'s bridge residualizes
    /// `AmbiguousSpecOpDispatch` to `None` and the enclosing rule simply stops
    /// answering. The eval site STAYS: the WI-444 block fires only on a statically
    /// concrete carrier, so an unpinnable one still needs the late refusal. That is an
    /// argument for SHARING the message body
    /// ([`ambiguous_spec_op_dispatch_message`]), not for having only one site.
    ///
    /// Candidates are rendered at CONSTRUCTION, unlike `DispatchAmbiguous`'s symbols,
    /// for a reason stronger than the one first written here: [`SpecOpSupplier`] and
    /// [`SupplyRoute`] are `pub(crate)` while this enum is `pub`, so carrying them
    /// would leak a private type through a public interface. (The eval face also has
    /// no `&KnowledgeBase` at `Display` time, which is what fixes the shared body's
    /// `&[String]` signature — but that alone would not rule out symbols HERE.)
    /// What pre-rendering does discard is the routes, so the repair that depends on
    /// them is computed at the same moment and carried beside the strings.
    /// WI-1119 — a dot on a `requires`-constrained TYPE-PARAMETER receiver whose member
    /// name is declared by TWO of the specs constraining it, with neither refining the
    /// other (§8.7's requires-REFINEMENT rule, [`most_refined_spec`], already settled the
    /// orderable case). Refused rather than resolved by the order the clauses are written
    /// — see [`find_spec_op_for_constrained_param`], which owns the reasoning.
    ///
    /// NOT [`Self::AmbiguousSpecOpDispatch`], which is a different question at a different
    /// moment: there ONE operation is named and two TEXTS supply an implementation of it
    /// for one carrier, so its candidates render by supply route. Here two distinct
    /// operations answer to one member NAME and no implementation has been looked for yet;
    /// naming the specs is the whole repair, since qualifying the call (`Desc.describe(x)`)
    /// is what resolves it.
    AmbiguousConstrainedParamMember {
        span: Option<Span>,
        /// The member name written after the dot.
        member: Symbol,
        /// The receiver's rendered type — the parameter, e.g. `?PT`.
        receiver: String,
        /// The tied constraining specs, in the order their clauses are written.
        specs: Vec<Symbol>,
    },
    AmbiguousSpecOpDispatch {
        span: Option<Span>,
        /// The spec op being dispatched, e.g. `ns.Desc.describe`.
        op: Symbol,
        /// The one carrier every candidate supplies an implementation FOR.
        carrier: Symbol,
        /// Each supplier rendered by its route — see [`render_suppliers`].
        candidates: Vec<String>,
        /// Whether any rival can be NAMED — see [`SupplierTieRepair`].
        repair: SupplierTieRepair,
        /// WI-20261025-7K84M — the requirement, rendered, whose dictionary the call was
        /// building when the tie was met ([`RequirementRefusal::into_type_error`]): the call
        /// names the callee, and the tied operation may be one the callee never calls.
        in_dictionary: Option<String>,
    },
    /// `op[bindings](args)` named a binding key that doesn't correspond
    /// to any of the op's declared type-parameters. Replaces the
    /// WI-269 Phase D silent-drop site in `seed_op_type_args`.
    ///
    /// WI-839: raised for a callee with NO op-level type parameters too. That case
    /// used to return early (`op.type_params.is_empty()`), so `plain[Bogus = Int64](n)`
    /// loaded clean and meant nothing — and proposal 058 reuses this very channel for
    /// instance selection, so an accepted-but-inert spelling is the hazard the arc
    /// starts by closing (058 §2.2 / §9 phase 0).
    NoSuchTypeParam {
        span: Option<Span>,
        op: Symbol,
        name: Symbol,
    },
    /// WI-839: a call-site bracket supplies more POSITIONAL type arguments than the
    /// callee has parameters left to bind — `plain[Int64](n)` on a param-less callee,
    /// `idy[Int64, String](n)` on a one-param one, `idy[T = Int64, String](n)` where a
    /// NAMED binding already took the only slot. The named twin of this drop is
    /// [`Self::NoSuchTypeParam`]; positionals had their own silent `continue` in
    /// `seed_op_type_args` and needed a diagnostic of their own, since an
    /// unmatched positional has no key to name.
    ExcessCallTypeArgs {
        span: Option<Span>,
        op: Symbol,
        /// Positional bindings written in the bracket.
        given: usize,
        /// Parameters left for them — declared MINUS those a named key already took,
        /// not simply declared: `idy[T = Int64, String]` over-applies a ONE-param
        /// callee, and counting against `declared` would call that within budget.
        free: usize,
    },
    /// WI-839: one call-site bracket binds the same type parameter TWICE —
    /// `two[A = Int64, A = String](…)`. Both keys resolve to the same parameter var,
    /// so the second unification contradicts the first and its failure is discarded:
    /// `A = String` is written and means nothing. The same defect WI-805 / WI-808 /
    /// WI-809 refused for tuple labels, entity fields and named ARGUMENT lists —
    /// this is the type-argument list, which had no such guard.
    DuplicateCallTypeArg {
        span: Option<Span>,
        op: Symbol,
        name: Symbol,
    },
    /// WI-20260911-RS2G4 (058 rule 1, the SORT half of the BINDING): a form-(3)
    /// companion receiver's bracket and the CALLEE's own bracket bind one of the
    /// enclosing sort's type parameters to two different types —
    /// `Map[K = Bool, V = Bool].empty[K = String, V = Int64]()`.
    ///
    /// Both spellings bind the SAME variable now (rule 1 spans the operation's scope
    /// and its enclosing sort's, and the receiver reaches that seeding as of this
    /// ticket), so two disagreeing brackets are a contradiction the author wrote, not
    /// a precedence question. Before, the receiver silently won and the arguments were
    /// checked against its claim — one written binding meant nothing, which is exactly
    /// the silent drop WI-839 refused for the other channel.
    ///
    /// ITS OWN VARIANT rather than a [`Self::TypeMismatch`]: the two sides are two
    /// BRACKETS, not an expression and the context that rejected it, and the message
    /// has to say which spelling said what — a bare `expected X, got Y` would send the
    /// author to neither.
    ReceiverBracketConflict {
        span: Option<Span>,
        /// The callee — whose call carries both brackets.
        op: Symbol,
        /// The enclosing sort's parameter both brackets bind.
        param: Symbol,
        /// What the RECEIVER's bracket wrote for it.
        receiver: Value,
        /// What the call had ALREADY bound it to when the receiver was read. The only
        /// earlier writer at this point is [`seed_op_type_args`] — `subst` is fresh and
        /// nothing else has touched it — so this is the callee bracket's value.
        callee: Value,
    },
    /// WI-839: a call-site bracket on a callee that is not an OPERATION at all — a
    /// function VALUE (arrow-typed variable or lambda), an applied rule citation
    /// (WI-714), a bare-functor constructor invocation. Only an operation carries the
    /// type-parameter list a bracket binds, so no key could ever match; this is
    /// deliberately NOT [`Self::NoSuchTypeParam`], which would imply that some OTHER
    /// key would have been accepted and would render a local binder through
    /// `qualified_name_of` as though it were an operation.
    TypeArgsOnNonOperation {
        span: Option<Span>,
        callee: Symbol,
    },
    /// A call-site bracket on a dot (`p.x[T = Int64]()`) that the typer does not replace
    /// by an operation call: `reading` says what it is instead. Only the call a dot
    /// resolves to takes the bracket, as the call written applicatively would. A type
    /// member is not among them: a bracket is written with parentheses only, and a type
    /// member read with them is refused as a call of a type.
    DotBracketUnread {
        span: Option<Span>,
        member: Symbol,
        reading: UnreadDotBracket,
    },
    /// WI-20261011-CR6GD: a call, in an operation body, of an operation whose one
    /// definition is clauses ([`clause_defined_own_operation`]). Clauses answer a goal
    /// and a relation cited by name; a call names the operation, and this one has no
    /// body, host mapping or builtin for eval to enter. It loaded clean and died
    /// `OperationBodyMissing` at the call. `arity` is the operation's own, which the
    /// refusal reads the clauses against to spell the goal that does answer.
    CallOfClauseDefinedOperation {
        span: Option<Span>,
        op: Symbol,
        arity: usize,
    },
    /// A call, in what eval runs — an operation's body or a constant's value — of an
    /// operation with no body: its `@[simp]` equations alone define it
    /// ([`crate::kb::load::OperationRoute::SimpEquations`]), and none rewrote the call
    /// (`simp_calls_left`, on the stored tree). An equation rewrites a call at load, where
    /// it is proved to apply. One not proved there is not applied, and that is no error
    /// of the equation's: the call is a call of an operation with no body, refused as
    /// such. Nothing rewrites a call when it runs, so it loaded clean and died
    /// `OperationBodyMissing`. `span` is the call the author wrote, and `text` says whose
    /// text the refused call is there.
    CallOfOperationWithoutBody {
        span: Option<Span>,
        op: Symbol,
        text: CallText,
    },
    /// A call of `op` that the `@[simp]` equation `rule` applies to where the chain of
    /// rewrites that led to it already took `limit` steps, the load's
    /// ([`crate::kb::KnowledgeBase::simp_limit`];
    /// [`crate::kb::simp_rewrite::FireRefusal::RewriteLimit`]). Raised where the typer
    /// fires, in whatever it types. `span` is the call the author wrote.
    SimpRewriteLimit {
        span: Option<Span>,
        op: Symbol,
        rule: RuleId,
        limit: usize,
    },
    /// WI-20260909-M8QWJ: a call, in an operation body, of a member of a sort that may be
    /// provided, where nothing can select a provider: the operation's signature names no
    /// carrier ([`signature_names_no_carrier`]) or names the sort in its result alone
    /// (`result_only`, WI-20261017-CK7PP), nothing in scope supplies the sort
    /// ([`nothing_in_scope_selects`]), and the call writes no bracket — so it runs at the
    /// sort itself, and there it reaches `reached` (the operation called, or a member its
    /// body calls), which has no body, host mapping or builtin. It loaded clean and died
    /// `OperationBodyMissing` at the call. `clauses` is whether clauses are indexed under
    /// `reached`, which changes the repair the refusal names.
    CallOfUnselectableSpecOperation {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        reached: Symbol,
        clauses: bool,
        /// `op` names `spec` in its result alone, as `spec` itself
        /// ([`SignatureCarrier::ResultOnly`]): no argument names a provider of such a
        /// member, and the repair is the provider's own member.
        result_only: bool,
        /// Some sort provides `spec`; where none does, the repair is a provider.
        provided: bool,
    },
    /// A call, in an operation body, of a body-less member `op` of `spec` whose carrier is
    /// a sort other than `spec`, known at load — `carrier` — which supplies no member for
    /// it, while `op` itself has no body, host mapping or builtin: the dispatch reaches `op`
    /// at `carrier`, and nothing there runs (kernel-language.md §5.4).
    CarrierSuppliesNoMember {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        carrier: Symbol,
    },
    /// WI-20261025-ZAWX9 — a call of the defaulted operation `op` whose instance's
    /// dictionary cannot answer it: its provider supplies `op` differently at the sorts it
    /// provides the spec at and the dictionary names no sort (`detail` is
    /// [`per_application_supply`]'s sentence), or what it supplies reads requirements that
    /// dictionary carries no slot for.
    DictionaryCannotAnswer {
        span: Option<Span>,
        op: Symbol,
        detail: String,
    },
    /// A call, in an operation body, of a member of a sort that may be provided, with no
    /// receiver, that fixes none of the sort's parameters — by its bracket, its arguments or
    /// the type expected of its result — and that no single provision answers. A `requires`
    /// in scope does not stand in: it supplies the evidence for the instance a call names.
    /// `suggestion` is the call with the bracket written.
    CallNamesNoInstance {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        suggestion: String,
    },
    /// A rule-body call of `op` whose instance of `spec` is open at a spec nothing provides,
    /// in a clause whose sort does not require it: no value can carry an instance, so no
    /// condition of the clause could hold (requirement-channel.md §5.2's refused class).
    ConditionAtUnprovidedSpec {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
    },
    /// A call of a body-less member `op` of `spec` that leaves spec parameters `open` with
    /// nothing at the call to fix them, while the provisions at the parameters it does fix
    /// name different types for them (`providers`): the requested instance conforms to none
    /// of them for every type the open parameters could be. `suggestion` is the instance
    /// written — on the call's receiver in a rule body (`Conv[A = Meters, B = …].tag(…)`),
    /// the call's bracket elsewhere.
    ParameterNamedApart {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        open: Vec<String>,
        providers: SmallVec<[Symbol; 2]>,
        suggestion: String,
    },
    /// WI-841 (058 §4.2 rule 2): a bracket key matched the SPEC SHORT NAME of two or
    /// more of the callee's anonymous requirement slots — `requires Monoid[T],
    /// Monoid[U]`, or two specs sharing a last segment. The short name is a GATED
    /// shorthand: the gate is exactly "unambiguous among the remaining anonymous
    /// slots", and without it this would be the short-name identity comparison
    /// WI-672 deleted. The fix is to NAME the slot (§4.7), which makes it a type
    /// parameter and so puts it under rule (1) — the complete mechanism.
    AmbiguousRequirementKey {
        span: Option<Span>,
        op: Symbol,
        /// The written key.
        name: Symbol,
        /// The qualified spec of each slot it matched.
        slots: Vec<String>,
    },
    /// WI-841: `f[Spec = 42](…)` — a key that names a requirement SLOT, bound to
    /// something that is not a sort. The value position of a slot binding denotes a
    /// WITNESS, so there is no provider to check and no impl to pin. Its own variant
    /// rather than [`Self::WitnessDoesNotProvide`], which would have to name the
    /// non-sort as the witness and would render "Spec does not provide Spec".
    SelectionValueNotASort {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
    },
    /// WI-870: `f[Spec = W[Slot = X]](…)` where `W`'s named slot `Slot` cannot be
    /// located in `W`'s DICTIONARY chain. The two indexings coincide by construction
    /// ([`dict_chain_index_of_named_slot`] states why), so this is an internal
    /// disagreement rather than an author error — and it is an ERROR rather than a
    /// dropped binding because pinning the wrong slot is silent: it resolves a real
    /// goal with a real provider and computes a wrong answer.
    SlotSelectionUnindexable {
        span: Option<Span>,
        op: Symbol,
        /// The witness whose slot could not be indexed.
        owner: Symbol,
        /// The slot's binder as written.
        binder: Symbol,
    },
    /// WI-1094 (058 §3.4/§3.9): a call whose callee declares a NAMED requirement slot
    /// the enclosing signature left UNIVERSALLY QUANTIFIED — `size(s: SortedSet[T =
    /// String])` calling `SortedSet.toList(s)` — with nothing in the frame supplying its
    /// dictionary. §3.4 makes omission in TYPE position mean "any", so the value flowing
    /// in already chose; §3.9 leaves two lawful answers, forward the value's dictionary
    /// or refuse, and forwarding is unavailable BY CONSTRUCTION — a dictionary rides in a
    /// FRAME, never in a value, so a signature declaring no slot for it has nothing to
    /// forward. Constructing one instead is a rival for a decision made elsewhere:
    /// MEASURED, a `Descending` set read back in ascending order.
    ///
    /// COUNT-INDEPENDENT, deliberately. Before this ticket the same shape was refused
    /// only when two or more providers happened to TIE
    /// ([`TypeError::DispatchAmbiguous`]); with one provider it loaded and constructed
    /// silently. `provider` is what the construction WOULD have picked — named because
    /// "it would have used this one" is what makes the refusal actionable, not because
    /// the count matters.
    ErasedRequirementSlot {
        span: Option<Span>,
        op: Symbol,
        /// The slot's binder as the callee declared it (`O`).
        binder: Symbol,
        /// The spec the slot demands (`Ord`).
        spec: Symbol,
        /// The provider a construction would have chosen at this call's bindings, when
        /// one exists. `None` where the element is abstract and only a FORWARD was
        /// available — the case whose wrong dictionary comes out of the caller's own
        /// chain rather than out of a search.
        provider: Option<Symbol>,
        /// WI-20260921-EE0EP — which residue this is, and therefore which repair the
        /// message names. See [`ErasedSlotReason`].
        reason: ErasedSlotReason,
    },
    /// WI-841 (058 §4.4 check 1): `f[Spec = W](…)` named a witness that does not
    /// provide that spec at all — no `SortProvidesInfo(sort_ref = W, spec = Spec[…])`
    /// exists. Names BOTH, since either half can be the typo.
    WitnessDoesNotProvide {
        span: Option<Span>,
        op: Symbol,
        witness: Symbol,
        spec: Symbol,
        /// WI-841: the witness DOES provide the spec, just not at this call's
        /// bindings. Distinguished because the two need opposite advice — MEASURED,
        /// one message told the author of `[Monoid = StrM]` (which declares `fact
        /// Monoid[T = String]`) to add a `fact Monoid[…]` that already existed, and
        /// never named the bindings, which are the whole content of the mismatch.
        at_bindings: bool,
    },
    /// WI-841 (058 §4.2): a call selected two DIFFERENT witnesses for ONE requirement.
    ///
    /// WI-20261013-0K8WD — one REQUIREMENT, where it was one required sort: a selection
    /// is kept by the requirement it is for ([`SelectedSlot`]), so a provider for each of
    /// `requires OK: WeakOrd[T = K]` and `requires OV: WeakOrd[T = V]` is two selections
    /// and no conflict.
    ///
    /// WI-20261013-50ZMN — and so is a provider for each of `requires A: WeakOrd[T]` and
    /// `requires B: WeakOrd[T]`: two names are two requirements at one type as at two.
    /// What is left is a requirement stated again by a line with NO name of its own —
    /// an operation's `requires Monoid[T = HT]` under its sort's `requires m: Monoid[T =
    /// HT]`, selected once as `m` and once as `Monoid`. The frame holds two entries for
    /// it and both are the one requirement, so two providers for it have no meaning to
    /// give: whichever were kept, one would answer where the other was written.
    ///
    /// WI-844: the same refusal for the OTHER producer of a selection — the ARGUMENT
    /// TYPES, where one of the pair is written in a type and the other in a bracket.
    ///
    /// The message names the two witnesses and NOT which producer wrote each, and that
    /// is deliberate: a MIXED pair is reachable (one name bracketed, the other read off
    /// the argument's type), so any sentence attributing both to one producer would be
    /// false for it. [`push_selection`] owns the rule for all of them.
    ConflictingSelection {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        first: Symbol,
        second: Symbol,
    },
    /// WI-20261013-50ZMN — a call of the spec operation `op`, written in a declaration
    /// that states two requirements of `spec` at one type under two names (`first`,
    /// `second`), which names neither: `Mon.combine(a, b)` under `requires Plus:
    /// Mon[T]`, `requires Times: Mon[T]`. Both cover the call's goal and nothing in it
    /// tells them apart, so it is read from neither
    /// ([`read_requirement_by_name`](super::read_requirement_by_name)); read from the
    /// first written it would be an answer by the order of two lines.
    ///
    /// `by_name` is whether `first.member(…)` is a spelling that reads the call
    /// (`operation_through_requirement_name`): it is where the required sort declares
    /// the operation or provides the sort that does, and not where the dictionary
    /// holds it only past a `requires` — `PartialEq.eq` under two requirements on
    /// `Ord`, which only the call written in full names. The refusal advises the
    /// spellings that load.
    /// Proposal 074 stage 3 — a call of `op`, an operation of the sort `spec` with a dictionary
    /// and no parameter, in an operation handed two providers of `spec` (`first` and `second`,
    /// described: a parameter typed at it, or a clause), which nothing in the call tells apart
    /// ([`handed_providers_tie`]).
    HandedProvidersTie {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        first: String,
        second: String,
    },
    RequirementReadTie {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        first: Symbol,
        second: Symbol,
        by_name: bool,
    },
    /// A call of the spec operation `op` that two requirements of the enclosing declaration
    /// with no name both cover, at two instances of `spec` — `first` and `second`, rendered —
    /// which nothing the call writes tells apart: `Conv.conv(x)` under `requires Conv[A = T, B
    /// = Int64]` and `requires Conv[A = T, B = Bool]`, `conv` taking no `B` (the user,
    /// 2026-11-19; kernel-language §5.2). Read from the first written it would be an answer by
    /// the order of two lines, as [`TypeError::RequirementReadTie`]'s is. `apart` names the
    /// parameters the two bind apart, which the call's bracket writes to pick one.
    UnnamedRequirementTie {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        first: String,
        second: String,
        apart: Vec<String>,
    },
    /// WI-20261013-50ZMN — a call that names a requirement of the enclosing
    /// declaration for the spec operation `op` (`[Mon = Plus]`, `Plus.combine(…)`),
    /// where that requirement is not the call's: it requires `held`, another instance
    /// of `spec` than the call is at. `held` is `None` where the place the call is
    /// written holds no dictionary under the name at all.
    NamedRequirementNotAtCall {
        span: Option<Span>,
        op: Symbol,
        spec: Symbol,
        binder: Symbol,
        held: Option<String>,
    },
    /// WI-20261013-50ZMN — a `requires` line of the operation `owner` with NO name,
    /// beside two requirements of its frame under two names (`first`, `second`) that it
    /// could equally state: `requires Mon[T]` on an operation whose sort states
    /// `requires Plus: Mon[T]` and `requires Times: Mon[T]`. A line with no name states
    /// the requirement the line beside it names, and here there are two; read as the
    /// first written, a selection for it would follow the order of two lines. `spec` is
    /// the line as written.
    UnnamedRequirementBesideTwo {
        span: Option<Span>,
        owner: Symbol,
        spec: String,
        first: Symbol,
        second: Symbol,
    },
    /// WI-709: a parameterized type WRITTEN AS A VALUE (WI-707 —
    /// `is_modifiable(Cell[W = Int64])`) whose type arguments do not fit the sort's
    /// declared params. The value-position face of
    /// [`LoadError::InvalidTypeArgument`]:
    /// both are decided by [`KnowledgeBase::check_sort_type_args`], so the written and
    /// the evaluated spelling of one type agree on what is admissible — without which
    /// they would build DIFFERENT terms for the same source text, defeating the
    /// hash-consing identity WI-707 established. Raised here rather than left to eval's
    /// `finish_sort_type` guard, so a typo is heard at load.
    InvalidTypeArgument {
        span: Option<Span>,
        sort: Symbol,
        problem: crate::kb::TypeArgProblem,
    },
    /// A call's type-param could not be pinned from explicit bindings,
    /// from caller-side expected type, or from argument inference. Names
    /// the unconstrained parameter so the user can fix the call by
    /// writing `op[T = …](args)`.
    ///
    /// WI-20261006-XQGEW — `type_param` is the parameter's name in the operation's list,
    /// which says by itself whether it is one the member sugar minted for `Spec.Member`.
    /// That one is named by its spelling, and advised otherwise: no bracket names it
    /// ([`unconstrained_type_param_text`]).
    UnconstrainedTypeParam {
        span: Option<Span>,
        op: Symbol,
        type_param: Symbol,
    },
    /// An argument whose type, unified with its parameter's, would make a variable hold
    /// itself: over `two[A, B](f: (x: A) -> B, g: (y: B) -> A)`, `two(lambda (x) -> [x],
    /// lambda (y) -> [y])` makes `B` a list of `A` at `f` and `A` a list of `B` at `g`. No
    /// finite type solves the call. `var` is the variable, `holds` the type it would have
    /// been, read through the call's σ; `context` names the argument that closes the cycle.
    NoFiniteType {
        span: Option<Span>,
        context: TypeErrorContext,
        var: Value,
        holds: Value,
        // WI-510: construction site — see `TypeMismatch::site`.
        site: &'static std::panic::Location<'static>,
    },
    /// WI-20260911-5G28A S1 — WI-270's rule at a RULE CITATION. The cited relation's
    /// columns mention a type parameter of its enclosing SORT, and nothing at the citation
    /// fixed it: not the receiver bracket, not an applied argument, not the type the
    /// consumer expects, and not an enclosing instance of the same sort. The relation
    /// value would carry a variable its consumer cannot recover. Names the one spelling
    /// that always fixes it — the receiver bracket — because a rule citation takes no
    /// callee bracket, which is what [`Self::UnconstrainedTypeParam`]'s message suggests.
    UnconstrainedCitationParam {
        span: Option<Span>,
        /// The cited relation.
        relation: Symbol,
        /// The sort that declares it, whose parameter this is.
        sort: Symbol,
        type_param: Symbol,
    },
    /// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — a citation of a relation leaves a type of one
    /// of its columns open: nothing at the citation — its arguments, its bracket, the type it
    /// is expected at, another goal of its clause — fixes a variable of the column's type, so
    /// the relation would read the type off a value when it runs, which §9 withdraws.
    UnfixedRelationColumn {
        span: Option<Span>,
        /// The cited relation.
        relation: Symbol,
        /// The column whose type is left open.
        column: Symbol,
        /// The column's type as the citation leaves it.
        ty: Value,
        /// What in `ty` is open, as the message names it (`its \`T\``, `its effect row`): the
        /// slot holding a variable nothing fixed, read where the refusal knows which those are
        /// ([`open_slot_named`]); `None` where none is told apart.
        slot: Option<String>,
        /// The type parameter the relation declares (`rule tag[T](…)`, 060.1 §9 items 1–2) that
        /// the open variable is, where it is one: the repair is then the citation's bracket.
        parameter: Option<Symbol>,
        /// Where the relation is cited, which says what fixes a type there.
        cited_at: CitedAt,
    },
    /// Proposal 060 §4 — a goal does not say which rules of its relation it calls: its rules write
    /// different types at `column`, and the load does not know which of them take the argument
    /// (`why`). `written` is what each rule that is left writes there, `None` for no type.
    RuleNotChosen {
        span: Option<Span>,
        relation: Symbol,
        column: Symbol,
        why: WhyUnchosen,
        written: Vec<Option<Value>>,
    },
    /// WI-20261221-KRBX3 — a provider's rule writes a type for a column that the sort's own
    /// declaration of the rule gives none. A goal on the rule reads the declaration, so it lets any
    /// value through, and nothing tests the value at the type that the provider's rule writes.
    ColumnTypeNotDeclared {
        span: Option<Span>,
        /// The sort that declares the rule, and the rule.
        spec: Symbol,
        member: Symbol,
        column: Symbol,
        written: Value,
    },
    /// Proposal 077 S3.4 (060.1 §8.13) — a goal over the FACTS of an entity fixes no type: nothing
    /// at the goal — its arguments, its receiver bracket, another goal of its clause, a typed
    /// column of its rule's head — fixes a slot its facts are selected by, so the goal would
    /// read the type off a value when it runs, which §9 withdraws.
    UnfixedFactGoal {
        span: Option<Span>,
        /// The entity's constructor, its sort, and the parameter that its receiver bracket fixes.
        relation: Symbol,
        sort: Symbol,
        param: Symbol,
        /// What the goal is at as its clause leaves it.
        ty: Value,
        /// What of `ty` is open, as the message names it ([`open_slot_named`]).
        slot: Option<String>,
    },
    /// WI-325: a spec-op call left at least one type parameter abstract
    /// AND the enclosing operation's `requires` chain does not cover the
    /// spec sort. Without a covering `requires`, the runtime has no impl
    /// to dispatch to — so we name this at body-load time rather than at
    /// the first call site that hits a fresh carrier. `spec_op_sym` is the
    /// spec op (e.g. `anthill.prelude.PartialEq.eq`), `spec_sort_sym` is the spec
    /// sort (e.g. `anthill.prelude.Eq`), and `abstract_params` lists the
    /// spec's short type-param names the call left abstract — used to
    /// suggest the exact `requires {spec}[{T = …}]` clause to add.
    MissingRequiresForSpecOp {
        span: Option<Span>,
        spec_op_sym: Symbol,
        spec_sort_sym: Symbol,
        abstract_params: SmallVec<[Symbol; 2]>,
        /// Where the covering clause is written: the calling operation's own `requires`, or
        /// its sort's, or a `requires(…)` goal in the clause a rule body calls from.
        site: RequiresSite,
    },
    /// Proposal 066 (WI-20260919-1Z3E7) — [`Self::MissingRequiresForSpecOp`] where the
    /// carrier DOES hold the evidence, as a condition of one of its provisions, and the
    /// body is not written in that provision's `where` block. The same refusal, told
    /// the way the author can act on: the repair is to move the operation into the
    /// block (or give it its own `requires`), not to add a sort-level `requires` that
    /// would condition every provision of the carrier.
    /// WI-590 — a call in an operation body (or a const's value) that a `requires` of the
    /// enclosing sort admits over the call's carrier, where no slot of the body's frame answers
    /// it at the call's types: nothing would run it, a dictionary being read from no value
    /// (proposal 073 §1).
    LicensedCallWithoutRoute {
        span: Option<Span>,
        spec_op_sym: Symbol,
        spec_sort_sym: Symbol,
    },
    ProvisionConditionOutOfScope {
        span: Option<Span>,
        /// The operation whose body made the call.
        op: Symbol,
        spec_op_sym: Symbol,
        spec_sort_sym: Symbol,
        /// The provisions (base specs) whose `:- goals` hold a `spec_sort_sym` condition.
        provisions: SmallVec<[Symbol; 2]>,
    },
    /// WI-20260917-NR6FJ — a rule body CALLS an operation whose declared `requires`
    /// names a CONCRETE carrier that provides no such spec, and this clause neither
    /// declares the obligation itself.
    ///
    /// THE SIBLING OF [`Self::MissingRequiresForSpecOp`] one call-shape over. That one
    /// refuses a rule-body call to a SPEC OP whose carrier provides nothing; this one
    /// refuses a call to an ORDINARY operation that declared the same obligation — the
    /// slot is inbound, the caller fills it, and here nothing can.
    ///
    /// MEASURED BEFORE IT, and the two outcomes are why this is load-blocking: with a
    /// BODY-LESS spec op the callee's body defers to its slot, the frame binds nothing
    /// and `bridge_op_to_eval` raises `EvalError::Internal` — a debug-build ABORT from a
    /// program that type-checked. With a DEFAULTED one the call silently folds the
    /// spec's default instead. The eval site's own comment asks for exactly this
    /// refusal: "it wants a LOAD refusal naming the carrier sort and the missing
    /// provision … WI-1102 puts the refusal at the CALL, at load, where the typer has
    /// both."
    ///
    /// AT THE CALL, NEVER AT THE DECLARATION. An operation may be declared here and its
    /// provision supplied by whoever loads the file — `wi840_named_requires_slot_test`
    /// declares a two-slot op over a spec no carrier provides and never calls it, which
    /// is a legitimate program and stays one.
    UnfillableOperationRequirement {
        span: Option<Span>,
        callee_op: Symbol,
        spec_sort_sym: Symbol,
        carrier_sym: Symbol,
    },
    /// WI-20260925-PRVA2 (c) — a call to a spec operation whose carriers, known at load, stand
    /// at spec parameters other than its carrier parameter, and NO provision binds them
    /// together: `Conv.conv(m(v: 3), 5)` where `Conv[A, B]`'s one provision is `sort Meters
    /// provides Conv[A = Meters, B = String]`. In a rule body and, since WI-20260926-Y6ZCD,
    /// in an operation body, where the call was passed to the run time and dispatched on the
    /// carrier at `A` alone.
    ///
    /// THE SIBLING OF [`Self::UnfillableOperationRequirement`], whose sentence is about ONE
    /// carrier — "`X` provides no `Spec`" — and is false here: `Int64` at `B` is a
    /// provision's binding, never a provider, and a sort that provides `Conv` at other
    /// bindings is not helped by providing it again. The repair is a provision at the
    /// combination.
    NoProvisionAtCarriers {
        span: Option<Span>,
        callee_op: Symbol,
        spec_sort_sym: Symbol,
        /// `(spec parameter, carrier sort)` for each known carrier, in parameter order.
        bindings: Vec<(Symbol, Symbol)>,
        body: CallBody,
        /// The body declares a requirement of the spec, which does not cover the call.
        declares: bool,
    },
    /// WI-20261010-9BKZ4 — the KB holds something that changes what a SEALED load's
    /// code means, and a sealed load's bodies are typed once (`typing::sealed`, where
    /// the shapes are and the message is built). A typer error so that EVERY typer run
    /// raises it, the pipeline's and one made by hand alike; it becomes
    /// [`crate::kb::load::LoadError::ChangesSealedCode`].
    ChangesSealedCode {
        span: Option<Span>,
        message: String,
    },
    /// 077 S3.4 — a later load files an earlier load's facts by other types, and an earlier
    /// clause that is not typed again selects them by the types they had
    /// (`typing::fact_goals`'s `retype_readers_of_refiled_relations`, where the message is
    /// built). It becomes [`crate::kb::load::LoadError::ChangesEarlierFactSelection`].
    ChangesEarlierFactSelection {
        span: Option<Span>,
        message: String,
    },
    /// WI-20260919-N31XX (proposal 065, "The rule") — a RIGID TYPE IS READ AS A VALUE
    /// AND NOTHING IN SCOPE SAYS IT MAY BE.
    ///
    /// `operation bad[B](x: B) -> Type = Cell[V = B]` reads `B` in value position. Under
    /// 065 that is well-formed only under `requires TypeValue[T = B]` among the
    /// requirements in scope — the operation's own, or its enclosing sort's. Otherwise
    /// the signature `f[B](x: B) -> R` would promise nothing about whether `f` inspects
    /// `B`, which is 065's opening complaint: parametricity is false, a provider's own
    /// parameter reached through a slot has no call site that could supply it, and an
    /// erasing backend has nothing to read.
    ///
    /// EXPLICIT, NOT INFERRED (user decision, 2026-09-19): the clause is part of the
    /// SIGNATURE, because the signature is what a caller — and a spec — reads. Inferring
    /// it from the body is deferred, not rejected (065 open question 1), and it could not
    /// apply to a body-less spec operation at all.
    ///
    /// WHAT IT DOES NOT COVER, each because the read is not a value read: a TYPE position
    /// (`x: B`, `-> List[T = B]`, a `requires` bracket) is static and erasable; a CONCRETE
    /// sort in value position (`Cell[V = Int64]`) reads no rigid and its `TypeValue` is
    /// discharged statically; and a RULE BODY unifies types rather than reading them.
    ///
    /// `param` is the parameter as the author wrote it; `op` is the operation whose
    /// signature must gain the clause.
    TypeValueReadUnbacked {
        span: Option<Span>,
        param: Symbol,
        op: Symbol,
    },
    /// Proposal 074 stage 6 (WI-20261113-FCMJA; kernel-language §8.2) — a type member off a
    /// parameter read as a VALUE (`x.T`, or `TypeValue.type_value[T = x.T]()` spelled) that
    /// no clause the signature writes backs, the parameter's type leaving it open: 065's
    /// rule at a member. Raised under `x: Num` too, whose dictionary would supply the clause:
    /// the clause is written, not inferred. Found by [`unwritten_member_value_read`].
    ///
    /// `read` is the projection as written (`x.T`); `op` the operation whose signature must
    /// gain the clause.
    TypeValueMemberReadUnbacked {
        span: Option<Span>,
        read: String,
        /// Where the path starts: off a parameter the clause backs it; off a field path
        /// (`k.s.T`, a contract clause carrying a single reference) or a binder of the body no
        /// clause can, and the refusal says where one can.
        place: MemberReadPlace,
        op: Symbol,
    },
    /// WI-20261020-VQPRP (kernel-language.md §4.8) — a variable read as a VALUE in an
    /// executable body that nothing binds: an anonymous `?`, or a `?y` with no parameter
    /// and no `let`, `lambda` or `match` binder named `y` in scope. Loaded, it was read
    /// as a call of its name when the body ran: `unknown operation: _` (MEASURED). Found
    /// on the typed body by [`unbound_value_variable`].
    ///
    /// `var` is the variable; `owner` the operation or const whose body reads it; `param`
    /// the parameter whose default does.
    UnboundVariableRead {
        span: Option<Span>,
        var: Var,
        owner: Symbol,
        param: Option<Symbol>,
    },
    /// WI-20261001-80ZV8 (user, 2026-10-04: "we should have error in get definition —
    /// something like projection without carrier") — an operation's signature uses a
    /// parameter of its sort, takes a value of that sort at an OPEN slot for it, and has no
    /// carrier: `operation get(c: Cell) -> V` inside `sort Cell[V]`. A bare `Cell` there is
    /// `Cell[V = ?]`, any cell (proposal 070 §1.3), so the `V` the signature uses is not
    /// `c`'s — and nothing else says whose it is, though the reader's eye ties the two.
    /// Left to load, `asString(c: Cell[V = Int64]) -> String = Cell.get(c)` did: the
    /// caller's expected type chose `V` (MEASURED).
    ///
    /// `op` is the operation, `sort` its sort, `sort_param` the parameter used (`V`) and
    /// `param` the operation's parameter that is the sort at an open `sort_param` (`c`) —
    /// or, `nested`, holds one (`xs: List[T = Cell]`). `through` is the alias that
    /// application is written through (`c: MyCell`), for the message. `defaulted` when the
    /// slot was left out and holds its parameter's default (proposal 069 §2) rather than an
    /// open `?`.
    /// The check and its scope are [`check_sort_parameter_carriers`]'s.
    SortParamWithoutCarrier {
        span: Option<Span>,
        op: Symbol,
        sort: Symbol,
        sort_param: Symbol,
        param: Symbol,
        nested: bool,
        through: Option<Symbol>,
        defaulted: bool,
    },
    /// WI-828: a cross-sort call (direct or op-as-function-value) to an
    /// operation of a `requires`-carrying sort whose requirement the call site
    /// can neither CONSTRUCT (no unique provider at the call's instantiation)
    /// nor FORWARD (every coarsely-covering caller entry σ-disagrees — the
    /// WI-821 gate) because a requirement element is genuinely UNCONSTRAINED
    /// at the call. Pre-WI-821 a sole covering wildcard entry silently
    /// forwarded a σ-disagreeing dictionary here (unsound); post-gate the
    /// refusal landed as a silent `dispatch_dict: None` that loaded clean and
    /// died at EVAL reading the unbound `__req_*`. This is the load-time face
    /// the loud-error principle demands. `usage` says which of the three sites owes the
    /// requirement, so the message names it ([`RequirementUse`]).
    UnsatisfiableRequirement {
        span: Option<Span>,
        op: Symbol,
        callee_sort: Symbol,
        usage: RequirementUse,
        /// Boxed so the cold refusal payload doesn't widen every
        /// `Result<_, TypeError>` on the typer's hot faces.
        refusal: Box<RequirementRefusal>,
    },
    /// WI-583: a NON-Bool-returning operation used bare as a rule-body goal
    /// (goal position) — e.g. `:- length(?l)` where `length: List -> Int`. A
    /// Bool-returning op in goal position IS meaningful: it is the operation's
    /// relational view, gated to `eq(op(args), true)` by WI-580's
    /// [`KnowledgeBase::bare_bodied_bool_relation`] (true ⇒ success, false ⇒
    /// fail, unground ⇒ suspend). A NON-Bool op has no such reading — today it
    /// falls through to a SILENT failed relation lookup (the goal never
    /// resolves, no diagnostic), which the repo principle "prefer a loud error
    /// over a silent skip" rejects. This is the static, load-time face of that
    /// resolve-time routing. `return_sort` is the op's declared (non-Bool)
    /// return sort head, for the diagnostic.
    NonBoolOpInGoalPosition {
        span: Option<Span>,
        op_sym: Symbol,
        /// The op's declared return sort head — always a concrete non-`Bool`
        /// sort (a non-concrete return is not flagged; see `check_goal_atom_reading`).
        return_sort: Symbol,
    },
    /// WI-20260822-J38JE item 4: a NON-BOOLEAN CONSTANT written in a rule-body GOAL
    /// position — `:- 42`, `:- "hello"`, `:- 1.5`.
    ///
    /// The sibling of [`Self::NonBoolOpInGoalPosition`] for the population that names
    /// NO NAME, and the reason it needed a variant of its own: WI-1034's "rule-body
    /// goal names nothing" refusal tests a goal's FUNCTOR, and a constant has none, so
    /// a literal fell through every existing gate. MEASURED before this: `rule p(1) :-
    /// 42` loaded clean and answered nothing, indistinguishable from a deliberate
    /// `:- false`, and `rule p(1) :- not(42)` answered ONE — a negation succeeding over
    /// a goal with no meaning.
    ///
    /// `true` / `false` are NOT this error: a BOOLEAN constant in goal position is a
    /// search (§5.3, the decided half of this ticket) — `true` succeeds, `false` fails.
    /// That is the one constant reading, and this variant is its complement.
    ConstantInGoalPosition {
        span: Option<Span>,
        /// The constant as written, for the diagnostic — `42`, `"hello"`, `1.5`.
        literal: String,
    },
    /// WI-20260822-NDG34: a `const` written as a rule-body GOAL that the loader did not
    /// fold to `true` / `false` (`Loader::goal_const_value`) — its type is not `Bool`, or
    /// its value is not known when the clause loads. The const sibling of
    /// [`Self::ConstantInGoalPosition`].
    ConstInGoalPosition {
        span: Option<Span>,
        name: Symbol,
        problem: crate::kb::load::ConstGoalProblem,
    },
    /// WI-20260902-8K4RB: the subject of a bodyless EQUATION
    /// ([`crate::intern::SymbolKind::EquationFunctor`]) written in a rule-body GOAL
    /// position — `rule reader(1) :- tauX` beside `rule tauX <=> 7 @[simp]`.
    ///
    /// The third member of the "this term has no goal reading" family, beside
    /// [`Self::NonBoolOpInGoalPosition`] and [`Self::ConstantInGoalPosition`], and it
    /// is the same argument: an equation's clauses are indexed under the `eq`/`unify`
    /// CONNECTIVE, never under its subject (WI-898, spec §5.3), so the subject owns no
    /// clause and a goal naming it matches nothing — in any program, in any branch,
    /// under any binding. That is why it is refused where a goal that merely NAMES
    /// NOTHING in a tolerated branch is not.
    ///
    /// NOT [`Self::UnreducedEquationFunctor`], though both are equation citations, and
    /// the difference is the REPAIR. That one is a VALUE-position citation the rewriter
    /// left standing, so its three branches send the author to tag the equation `@[simp]`
    /// or to inspect the left-hand patterns. Here the equation may be tagged AND firing
    /// and the goal still cannot answer, because `@[simp]` rewrites a VALUE and a goal is
    /// MATCHED rather than rewritten — so those repairs would send an author to inspect
    /// a clause that is fine. (Not "a rule body is not a rewrite site": measured, it IS
    /// one in a value slot — `?v = tauX()` stores the already-inlined `eq(?_, 7)`.)
    /// MEASURED on the ticket's own fixture, which is `@[simp]`-tagged with one defining
    /// clause: that census reaches the third branch, "none of its 1 `@[simp]` clause(s)
    /// fired here".
    ///
    /// WHY IT WAS SILENT UNTIL NOW: the name RESOLVES, so WI-1034's "names nothing"
    /// refusal declines it ([`KnowledgeBase::symbol_declares_nothing`] is false — the
    /// mint stamped a kind), and the goal-reading pass below fell through its
    /// `op_record` gate because an equation subject declares no operation.
    EquationSubjectInGoalPosition {
        span: Option<Span>,
        /// The equation subject, for the diagnostic — rendered QUALIFIED, the spelling
        /// that locates the equations.
        functor: Symbol,
    },
    /// WI-20261029-50361: a rule-body goal naming a namespace — the typer's face of
    /// [`crate::kb::load::LoadError::NamespaceAsGoal`], raised by the rule-body goal
    /// reading, which reads every goal the body proves.
    NamespaceAsGoal {
        span: Option<Span>,
        namespace: Symbol,
    },
    /// Proposal 062: a call or a construction makes an instance of a sort at which a goal
    /// the sort declares over its parameters does not hold — the typer's face of
    /// [`crate::kb::load::LoadError::SortGoalUnmet`], whose fields these are.
    SortGoalUnmet {
        span: Option<Span>,
        sort: String,
        goal: String,
        bindings: String,
        reason: String,
    },
    /// Bottom or other post-elaboration expression seen by the surface
    /// typer — emitted only by `req_insertion`, never user-written.
    BottomExpr {
        span: Option<Span>,
    },
    /// WI-20260824-JM6ZW (proposal 055 §1, `docs/design/055-implementation.md` §8) — a
    /// bare reference to a SORT reached the typer as a plain reference, not as the
    /// `Expr::TypeValue` every producer of an occurrence records it as. A loader defect,
    /// not a user error: it names the producer's omission rather than re-deciding the
    /// denotation from the expected sort, which is the classifier this ticket retired —
    /// "resolve the symbol once and classify loudly", never a retry as a type.
    UnclassifiedTypeValue {
        span: Option<Span>,
        sort: Symbol,
    },
    /// WI-279: a value-receiver dot form `?x.member(args)` / `?x.member`
    /// whose `member` resolves to no operation declared on the receiver's
    /// least sort (the dot-dispatch default fallback found nothing).
    /// `receiver_sort` is the receiver's `min_sort`, or `None` when the
    /// receiver's type is unresolved (dispatch then undecidable). Reported
    /// at the dot's source span.
    DotDispatchNoMatch {
        span: Option<Span>,
        member: Symbol,
        receiver_sort: Option<Symbol>,
        /// WI-1119 — the receiver's rendered TYPE, when it has no sort head but IS a type
        /// PARAMETER declared in scope, together with the specs a `requires` clause
        /// constrains that parameter by. `None` for every other unresolved receiver.
        ///
        /// The split is not cosmetic and is not read off the rendering: an anonymous
        /// unification variable renders `??logical_var` and genuinely has nothing to name,
        /// while `?PT` is a parameter the author wrote and whose constraints are the whole
        /// content of the repair — either "no clause constrains it" or "these do, and none
        /// of them declares this member". Membership in [`TypingEnv::param_rigids`] is what
        /// tells the two apart, not the string.
        receiver_param: Option<ConstrainedParamReceiver>,
        /// WI-20261105-MP9C8 — the receiver as written, where the dot stands in a clause and
        /// nothing in the clause gives the receiver a type. A dot is decided by its receiver's
        /// type, never by its value, so nothing decides this one when the goal runs, and the
        /// repair is a written type. `None` in an operation body, whose parameters have one.
        untyped_in_clause: Option<String>,
    },
    /// WI-369: a cross-scope projection (`s.field`) of a field whose owning
    /// entity is declared `internal`. The field name resolves, but the entity
    /// that declares it is hidden from the access scope (kernel-language.md
    /// §8.6), so reading the field would alias encapsulated state. `entity` is
    /// the owning (internal) constructor. Reported at the dot span.
    ForbiddenInternalField {
        span: Option<Span>,
        entity: Symbol,
        field: Symbol,
        /// WI-977 — the scope the projection was WRITTEN IN, so the `LoadError`
        /// conversion can name it. Carried rather than re-derived: it is the very
        /// scope [`hidden_field_owner`] asked the visibility question against, and
        /// the conversion runs far from the frame that knew it — which is why that
        /// conversion used to fill the slot with the literal `"another scope"`.
        /// A `ScopeId` and not the enclosing sort's `Symbol`, because top-level code
        /// has no enclosing sort and is written in the global scope, which no symbol
        /// from the frame names.
        from_scope: ScopeId,
    },
    /// An `internal` operation or constructor reached by a dot, from a scope that cannot
    /// see it: through a receiver that denotes its sort (`let t = Box; t.secret()`), or
    /// through a value (`b.peek()`). The written `Box.secret()` is refused where the name
    /// is resolved; this is the same refusal for the spelling that reaches the member
    /// without writing its name path.
    ForbiddenInternalMember {
        span: Option<Span>,
        member: Symbol,
        /// The scope the dot was written in.
        from_scope: ScopeId,
    },
    /// An `internal` name reached by a dotted name path from a scope that cannot see it
    /// (`zz.Q.Sec`), named by its qualified name as the import and the parameter type of
    /// the same name are refused.
    ForbiddenInternalPath {
        span: Option<Span>,
        hidden: Symbol,
        /// The scope the path was written in.
        from_scope: ScopeId,
    },
    /// WI-757 (the WI-722 macro contract's diagnostic channel): a `@[simp]` lowering
    /// whose macro-headed RHS was expanded here, and the MACRO rejected the
    /// occurrences it was handed — `where(λ c -> ite(true, true, false))`, whose
    /// condition is `Bool`-valued but not goal-expressible.
    ///
    /// Reported at the sub-expression the macro named, with the macro's own
    /// `expected`/`got` text. Its own variant, not [`Self::Other`]: the failing
    /// check ran in a MACRO, whose vocabulary is the source syntax it was handed,
    /// not the typer's expected-vs-inferred TYPES — flattening it through
    /// `TypeErrorContext` would have to name an operation parameter (`guarded_of.r`)
    /// the author never wrote, which is exactly the residual-template message this
    /// channel replaces.
    MacroRejected {
        span: Option<Span>,
        /// The macro that rejected — the `@[simp]` RHS head.
        macro_name: Symbol,
        /// The macro's own words, already rendered — see
        /// [`MacroRejection::detail`](crate::kb::simp_rewrite::MacroRejection).
        detail: String,
    },
    /// Aggregation node — collects multiple sibling failures
    /// (e.g. a list literal with two ill-typed elements).
    Multiple {
        errors: Vec<TypeError>,
    },
    /// WI-539 (proposal 050 "operation call" rule): a callee's VALUE precondition
    /// (`requires neq(b, 0)`) could not be proved from the local interpretation
    /// environment Γ at the call site — an undischarged obligation. `op` is the
    /// callee, `clause` the unproved precondition goal. Reported at the call span.
    UnsatisfiedPrecondition {
        span: Option<Span>,
        op: Symbol,
        clause: Value,
        /// WI-K88TN — which of the two ways the obligation went undischarged. They
        /// want OPPOSITE repairs, so they are two messages and not one message with a
        /// suffix (the WI-1049 shape the declared-effects error already uses).
        kind: PreconditionFailure,
    },
    /// A comparison of a contract or an effect guard (`=`, `eq`, `neq`), or a goal there of a
    /// body-less spec member (`Pred.ok(x)`), that does not type in the operation's signature: a
    /// comparison is a call of its carrier's member, and `cause` is why this one has none
    /// (`eq(c, 1)` over `c: Color`, `Pred.ok(x)` over an `x` whose type provides no `Pred`).
    /// Structural equality, which compares any two values, is written `===`.
    IllTypedComparison {
        span: Option<Span>,
        op: Symbol,
        part: ContractPart,
        comparison: Value,
        cause: Box<TypeError>,
    },
    /// Catchall for auxiliary typing-pass checks (effect declarations,
    /// match exhaustiveness, HO pattern fragment, rule var consistency).
    ///
    /// (See [`PreconditionFailure`] below for the `requires` split.)
    /// Promote to a dedicated variant when a consumer discriminates on it.
    Other {
        span: Option<Span>,
        context: TypeErrorContext,
        expected: String,
        actual: String,
        // WI-510: construction site — see `TypeMismatch::site`.
        site: &'static std::panic::Location<'static>,
    },
}

/// Where a contract comparison is written ([`TypeError::IllTypedComparison`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractPart {
    Requires,
    Ensures,
    /// A guard of the operation's effects row (`effects { Boom :- eq(c, Red) }`).
    EffectGuard,
}

impl ContractPart {
    /// The clause's keyword, as the operation's declaration writes it.
    pub fn keyword(self) -> &'static str {
        match self {
            ContractPart::Requires => "requires",
            ContractPart::Ensures => "ensures",
            ContractPart::EffectGuard => "effects",
        }
    }
}

/// The repair [`TypeError::IllTypedComparison`] names: what `cause` refuses, then the
/// structural spelling.
fn ill_typed_comparison_text(kb: &KnowledgeBase, comparison: &Value, cause: &TypeError) -> (String, String) {
    // A goal of a spec's member: what its call needs, and why it has none.
    let functor = match comparison.head(kb) {
        ViewHead::Functor { functor, .. } => Some(functor),
        _ => None,
    };
    if functor.is_some_and(|f| !is_equality_comparison(kb, f)) {
        return (
            format!(
                "`{}` to call a member its arguments' types provide",
                format_precondition_clause(kb, comparison)
            ),
            cause.format(kb),
        );
    }
    let why = match cause {
        // The operand that set the comparison's type, then the one that does not fit it.
        TypeError::TypeMismatch { expected, actual, .. } => {
            let (expected, actual) = render_mismatch_pair(kb, expected, actual);
            format!("{expected} compared with {actual}")
        }
        other => other.format(kb),
    };
    // A cause that already proposes it (a comparison's missing `requires`) is not told twice.
    let why = if why.contains(STRUCTURAL_EQUALITY) { why } else { format!("{why}; {STRUCTURAL_EQUALITY}") };
    (
        format!("`{}` to compare two values of one type", format_precondition_clause(kb, comparison)),
        why,
    )
}

/// What a refusal of an equality no type reaches proposes instead.
/// The sentence an equality no type reached is refused in where it runs (WI-20261105-CBRD2,
/// kernel-language §8.3): the resolver's goal and the interpreter's call alike.
pub(crate) fn equality_with_no_member_message(comparison: &str) -> String {
    format!(
        "`{comparison}` compares two values with no `eq` member: no type reached the comparison, \
         so no carrier's equality was chosen. Write it where it is typed — a rule body, a written \
         query, `KB.execute` — to compare at its carrier's member; {STRUCTURAL_EQUALITY}"
    )
}

pub(crate) const STRUCTURAL_EQUALITY: &str = "`===` compares any two values structurally";

/// [`STRUCTURAL_EQUALITY`] as a refusal's last clause, where the call it refuses is `eq` or
/// `neq`; empty for any other call.
pub(super) fn structural_equality_hint(kb: &KnowledgeBase, functor: Symbol) -> String {
    if is_equality_comparison(kb, functor) {
        format!("; {STRUCTURAL_EQUALITY}")
    } else {
        String::new()
    }
}

/// WI-20260824-JM6ZW — what [`TypeError::UnknownApplyFunctor`] adds after its terse
/// `unknown functor` when the functor is a SORT that is not its own constructor (§6.3):
/// that a sort applied as a call constructs (the surface gate, proposal 055 §2) and this
/// one constructs nothing, and how a type is written. `None` for every other functor.
///
/// SURFACE-NEUTRAL ON PURPOSE. The node may not have been written with parentheses — a
/// paren-less `Outer[T = Int64].Inner` stays the zero-argument call `Inner()`, and a node
/// made from a term carries no surface at all — so this says what the node IS, an
/// application of a sort, and never that the author wrote one. Found by `/code-review` on
/// a first cut that said "applied with parentheses".
///
/// A REFUSAL THIS TICKET MADE VISIBLE. The retired `Type` hint read `Cell(Int64)` in a
/// `Type`-declared slot as the type application `Cell[Int64]` — the expected sort deciding
/// the reading over the written surface — so `is_modifiable(Cell(Int64))` loaded.
fn sort_applied_as_call(kb: &KnowledgeBase, name: Symbol) -> Option<String> {
    kb.is_type_value_head(name).then(|| {
        let n = kb.local_name_of(name);
        format!(
            "unknown functor — `{n}` names a sort, and a sort applied as a call is a \
             construction, which `{n}` is not (it is not its own constructor); a type is \
             written with brackets, `{n}[…]`"
        )
    })
}

/// What an application of `name` that names no operation is, where its declaration says:
/// a sort's ([`sort_applied_as_call`]) or a const's ([`const_applied_as_call`]).
fn name_applied_as_call(kb: &KnowledgeBase, name: Symbol) -> Option<String> {
    sort_applied_as_call(kb, name).or_else(|| const_applied_as_call(kb, name))
}

/// WI-20260822-NDG34 — `flag()` where `const flag: Bool` is declared. A const is a value,
/// not an operation (§5.9), so the reference is `flag`. Surface-neutral, for the reason
/// [`sort_applied_as_call`] is. Not said of a const of a function type, which is a value an
/// application could be meant for.
fn const_applied_as_call(kb: &KnowledgeBase, name: Symbol) -> Option<String> {
    if !kb.has_kind(name, crate::intern::SymbolKind::Const) {
        return None;
    }
    let ty = kb.const_type(name)?;
    if type_is_callable(kb, ty) {
        return None;
    }
    let n = kb.local_name_of(name);
    Some(format!(
        "unknown functor — `{n}` names a const of type `{}`, a value and not an operation, \
         so nothing is applied to it: the reference is `{n}`",
        type_display_name_value(kb, ty)
    ))
}

/// `(declaring scope, name)` of an `internal` member, as both renderings of
/// [`TypeError::ForbiddenInternalMember`] name it ([`TypeError::ForbiddenInternalPath`]
/// takes the scope).
fn internal_member_address(kb: &KnowledgeBase, member: Symbol) -> (&str, &str) {
    let qualified = kb.qualified_name_of(member);
    qualified.rsplit_once('.').unwrap_or(("", qualified))
}

#[derive(Clone, Copy, Debug)]
pub enum RuleField {
    Head,
    Body,
    Whole,
}

impl RuleField {
    pub(super) fn name(self) -> &'static str {
        match self {
            RuleField::Head => "head",
            RuleField::Body => "body",
            RuleField::Whole => "rule",
        }
    }
}

/// The one wording of [`TypeError::UnboundVariableRead`], as the two halves a mismatch is
/// rendered from, shared by the two renderings so they cannot drift.
fn unbound_variable_detail(
    kb: &KnowledgeBase,
    var: Var,
    owner: Symbol,
    param: Option<Symbol>,
) -> (String, String) {
    let place = match param {
        Some(p) => format!("the default of `{}` in `{}`", kb.local_name_of(p), kb.qualified_name_of(owner)),
        None => format!("`{}`", kb.qualified_name_of(owner)),
    };
    let expected = "a value: a variable read where a body is evaluated is the parameter, or \
                    the `let`, `lambda` or `match` binder, of its name (kernel-language.md §4.8)"
        .to_string();
    let got = match var {
        Var::Global(v) if anonymous_var_name(kb, v.name()) => format!(
            "`?`, which is no value when {place} runs — an anonymous variable stands where a \
             type does (an annotation, a bracket, a type value's open slot) and where a \
             `@[simp]` rewrite discards the argument"
        ),
        Var::Global(v) => {
            let v = kb.local_name_of(v.name());
            format!("`?{v}`, and nothing binds `{v}` here, so it has no value when {place} runs")
        }
        // Not a variable an author writes in a body: the frame opens neither form.
        Var::Rigid(_) | Var::DeBruijn(_) => format!(
            "a {} variable no frame opens, left in {place} — a defect in the pass \
             that built this occurrence, not an error in the program",
            if var.is_rigid() { "rigid" } else { "clause" },
        ),
    };
    (expected, got)
}

/// The one wording of [`TypeError::SortParamWithoutCarrier`], as the two halves a mismatch
/// is rendered from — what the signature needs, and what it has — shared by the two
/// renderings so they cannot drift (WI-852).
fn sort_param_without_carrier_detail(
    kb: &KnowledgeBase,
    sort: Symbol,
    sort_param: Symbol,
    param: Symbol,
    nested: bool,
    through: Option<Symbol>,
    defaulted: bool,
) -> (String, String) {
    let s = short_name_of(kb.local_name_of(sort));
    let v = short_name_of(kb.local_name_of(sort_param));
    let c = kb.local_name_of(param);
    let me = crate::intern::SELF_TYPE_NAME;
    let what = if defaulted {
        format!("a `{s}` at `{v}`'s default")
    } else {
        format!("any `{s}`")
    };
    // Through an alias, the name written first: `b: MyBox` is "a `MyBox`, a `Box` at …".
    let what = match through {
        Some(alias) => format!("a `{}`, {what}", short_name_of(kb.local_name_of(alias))),
        None => what,
    };
    let (holds, is) = (format!("holds {what}"), format!("is {what}"));
    let left = if defaulted { "left out" } else { "left to a `?`" };
    let (is, repair) = if nested {
        (
            format!("`{c}` {holds}"),
            format!(
                "Write that `{s}` as `{me}` to make it the carrier; or, where it is another \
                 `{s}` on purpose, give its `{v}` a name of its own (`[X]`, `{s}[{v} = X]`)"
            ),
        )
    } else {
        (
            format!("`{c}` {is}"),
            format!(
                "Type `{c}` as `{me}` to make it the carrier, or write `{c}.{v}` where that \
                 `{s}`'s `{v}` is meant; or, where `{c}` is another `{s}` on purpose, give its \
                 `{v}` a name of its own (`[X]`, `{c}: {s}[{v} = X]`)"
            ),
        )
    };
    (
        format!(
            "a carrier for `{v}` — a parameter typed `{me}`, the `{s}` whose `{v}` the \
             signature uses"
        ),
        format!(
            "`{v}` used with no carrier: {is} — its `{v}` is {left} — so it is not the one \
             whose `{v}` this is, and no parameter is `{me}`. {repair}"
        ),
    )
}

#[derive(Clone, Debug)]
pub enum TypeErrorContext {
    EntityField {
        entity: Symbol,
        field: Symbol,
    },
    /// WI-385: an operation ARGUMENT whose inferred type does not conform to
    /// the declared parameter type. `op_name` is the called operation,
    /// `param` the declared parameter the argument was bound to.
    OperationArgument {
        op_name: Symbol,
        param: Symbol,
    },
    OperationReturn {
        op_name: Symbol,
        /// WI-20260820-5R2XT — the name the AUTHOR wrote at this call site, when
        /// `op_name` is a LOWERING of it and so names an operation no one wrote: the
        /// `join` behind a spliced `join_run`, the `where` behind a `where_run`. `None`
        /// when the callee IS what was written, which is every ordinary call.
        ///
        /// A required field, not an `Option` defaulted somewhere central, so that every
        /// construction site has to answer "does this site know what was written?" —
        /// most do not, because they have no call occurrence to ask.
        /// [`NodeOccurrence::surface_call_name`] is the one that does.
        surface: Option<Symbol>,
    },
    OperationEffects {
        op_name: Symbol,
    },
    OperationMatch {
        op_name: Symbol,
    },
    Rule {
        name: Symbol,
        field: RuleField,
    },
    LetBinding {
        var: Symbol,
    },
    /// A const's initializer whose type is not the const's declared type.
    ConstValue {
        name: Symbol,
    },
    /// WI-420: a bare operation reference rejected as a first-class function
    /// value (eta-expansion) because its enclosing sort carries a `requires`
    /// chain — the runtime `Value::OpRef` cannot carry the requirement
    /// dictionary yet, so it would crash at eval on an unbound `__req_*`.
    OperationAsFunctionValue {
        op_name: Symbol,
    },
    /// WI-374: a call that binds ONE type parameter inconsistently — two arguments, a
    /// bracket and an argument, a join that does not exist. (First the §3 parametricity
    /// tie's own refusal, `append(intList, strList)` binding `List.T` twice; that check went
    /// with the implicit tie, proposal 070 stage (e), and the context serves the others.)
    OperationTypeParams {
        op_name: Symbol,
    },
    /// WI-759: a dot projection `x.m` whose MEMBER is what is at fault, located by that
    /// member's name. Two populations, and the second is why this is not simply
    /// `DotDispatchNoMatch`:
    ///  - the member RESOLVES but its type does not — an abstract field type with no readable
    ///    interface, a variant-divergent field type. Naming it as MISSING would point the
    ///    user at the wrong thing, since it is right there.
    ///  - WI-20260818-7X7NK: the member is missing AND the surface says the author meant a
    ///    COLUMN — a `.( )` projection over a relation. `DotDispatchNoMatch` is true of it
    ///    and answers a question they did not ask; the projection's own message, which lists
    ///    the schema's columns, is the one that repairs the program.
    ///
    /// For a RENAME `r.(a: f)` the member is the SOURCE `f`, never the result key `a` — the
    /// key is the author's to invent, so it cannot be the thing that is wrong.
    DotProjection {
        member: Symbol,
    },
    /// WI-794: a pattern binder whose WRITTEN `: Type` annotation contradicts the type
    /// the context threads into that slot (a callback parameter, a tuple component, a
    /// destructured field). The binder is named because the annotation is per-BINDER —
    /// pointing at the whole lambda would leave the reader hunting which one is wrong.
    BinderAnnotation {
        binder: Symbol,
    },
    /// WI-20261012-80259 — a pattern written at a position that holds no value it could
    /// match: a literal of another type, an applied constructor of another sort
    /// ([`pattern_outside_position`]), a tuple pattern where no tuple can stand. `expected`
    /// is the position's type and `actual` the type the pattern's values have.
    PatternPosition {
        pattern: WrittenPattern,
    },
    /// WI-20260824-Q0093 (`docs/design/055-implementation.md` §3, the `conditionals`
    /// and `matching` rows) — a position whose destination is `Bool`: an `if`
    /// CONDITION and a `match` arm GUARD.
    ///
    /// Its own variant rather than a [`TypeErrorContext::Rule`] with a borrowed
    /// [`RuleField`], because the two neighbouring slots of the same construct are
    /// already spoken for: the `if`/`match` branch JOIN renders as `if.rule` /
    /// `match.rule` ([`compute_branch_join_type`]), so reusing that context would give
    /// a condition mismatch and a branch mismatch one name and make the two
    /// indistinguishable in a diagnostic — the defect [`TypeMismatchOrigin`] exists to
    /// undo.
    BooleanPosition {
        /// `"if"` / `"match"` — the enclosing construct.
        construct: &'static str,
        /// `"condition"` / `"guard"` — which of its slots.
        slot: &'static str,
    },
    /// WI-20260826-7JDWY — an ELEMENT of a `[…]` / `{…}` literal, checked against the
    /// element type its position declares or its siblings join to.
    ///
    /// It carries the element's INDEX because a literal names its elements nothing, and
    /// the position is the only way to say which one is wrong. Reporting the whole list
    /// instead — `expected List[T = Int64], got List[T = String]` at the slot — says a
    /// list is wrong without saying which element made it so.
    CollectionElement {
        /// `"list"` / `"set"` — which literal surface.
        construct: &'static str,
        /// The element's 0-based position, rendered 1-based.
        index: usize,
        /// WI-20260829-WBXGX — where the type on the `expected` side CAME FROM, which
        /// changes what the message means and so is in the tag rather than left for a
        /// reader to guess.
        source: ElementTypeSource,
    },
    /// A construction of `ctor` that the program may not write: one of the runtime's
    /// accounts ([`crate::kb::RuntimeAccount`]), which a program reads and does not build;
    /// or one in a clause that makes an instance of its sort at which a goal of the sort
    /// fails (proposal 062).
    Construction {
        ctor: Symbol,
    },
    /// Proposal 073 §2 — a spec application written where its spec over a parameter is
    /// expected, which is the instance: one that names no type, leaves a parameter unwritten,
    /// or that no provision answers.
    SpecInstance {
        spec: Symbol,
    },
    /// Proposal 073 §2 — a pair `Instance(dict, value)` a goal holds as a value (one a host
    /// read with `term_ser::decode_value` and built a goal of), at a place that gives it no type
    /// or that it does not fit (WI-20261129-AAGB8).
    InstancePair,
    /// Proposal 074 §2 — `Dictionary.instance[S]()` at an `S` that has no dictionary: a sort
    /// with constructors or with values of its own, a marker, an application leaving a
    /// parameter unwritten or fixed by nothing, or one no provision answers.
    DictionaryInstance,
    /// A rule goal's argument against the callee's column it fills — the type the callee's
    /// clauses give that column, written or inferred. `column` is the slot's label: a named
    /// slot's key, a positional one's `_N`.
    RuleColumn {
        relation: Symbol,
        column: Symbol,
    },
    /// A head's written bound against what the clause's body says of its variable.
    RuleBound {
        rule: Symbol,
        var: Symbol,
    },
    /// The enclosing sort's parameter, which a clause holds at every instance of, fixed by
    /// the clause's body.
    SortParameter {
        sort: Symbol,
        param: Symbol,
    },
    /// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — a type parameter a rule declares (`rule tag[T](…)`),
    /// which its clauses hold at every instance of, fixed by a clause's body.
    RuleTypeParameter {
        rule: Symbol,
        param: Symbol,
    },
    /// 077 S3.5c — a quantified constraint's goals, typed as one query (kernel-language §6.2):
    /// what is wrong with them as a whole, or a call in them no caller can pass a requirement
    /// to. A misfit at one goal's place keeps that place's own context.
    Constraint {
        label: Symbol,
    },
}

/// WI-20261012-80259 — which pattern [`TypeErrorContext::PatternPosition`] is about. A
/// literal names itself by its type, which the mismatch already prints; a constructor is
/// named, since `actual` is the sort it belongs to and a sort may have many.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WrittenPattern {
    Literal,
    Constructor(Symbol),
    Tuple,
}

/// WI-20260829-WBXGX — where the type a collection literal's element was judged against
/// came from.
///
/// A message reading `expected Int64, got String` means two different things depending on
/// the answer, and a reader repairing the program needs to know which: with a DECLARATION
/// the fix is usually the element, with a JOIN it may equally be any earlier element or the
/// declaration that is missing. [`TypeErrorContext::kind_tag`] renders them apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ElementTypeSource {
    /// The position's own declaration — a `List`/`Set`-headed expected type
    /// ([`declared_element_type`], WI-20260826-7JDWY).
    Declared,
    /// The JOIN of the literal's EARLIER elements; the position declares nothing
    /// (WI-20260829-WBXGX).
    Siblings,
}

impl TypeErrorContext {
    /// A clause of the relation `name`, at `field`.
    pub fn rule(name: Symbol, field: RuleField) -> Self {
        TypeErrorContext::Rule { name, field }
    }

    pub fn entity_name(&self, kb: &KnowledgeBase) -> String {
        match self {
            TypeErrorContext::EntityField { entity, .. } => kb.local_name_of(*entity).to_string(),
            TypeErrorContext::OperationArgument { op_name, .. } => {
                kb.local_name_of(*op_name).to_string()
            }
            // WI-20260820-5R2XT: a LOWERED call names BOTH — the `join` the author wrote
            // and the `join_run` the macro spliced. Not `join` alone: when the failure is
            // in the runner's own signature rather than in the operands, the internal
            // name is the only thing that leads a reader to it. `surface` is `None` for
            // every ordinary call, where the two would be the same name twice.
            TypeErrorContext::OperationReturn {
                op_name,
                surface: Some(surface),
            } => format!(
                "{} (expanded to {})",
                kb.local_name_of(*surface),
                kb.local_name_of(*op_name),
            ),
            // WI-20260903-2VPHT: an effect row is named by its operation's QUALIFIED name.
            // With the local one, two sorts each declaring an `operation div` whose body
            // raises an undeclared effect were one sentence, `type mismatch in div.effects
            // (op-effects): …`, and the reader could not tell which sort it was about or
            // whether there were two findings; the provider errors beside them named their
            // carrier and were two. The rest of this match keeps the local name, as it did.
            TypeErrorContext::OperationEffects { op_name } => {
                kb.qualified_name_of(*op_name).to_string()
            }
            TypeErrorContext::OperationReturn { op_name, .. }
            | TypeErrorContext::OperationMatch { op_name } => {
                kb.local_name_of(*op_name).to_string()
            }
            TypeErrorContext::Rule { name, .. } => kb.local_name_of(*name).to_string(),
            TypeErrorContext::LetBinding { var } => kb.local_name_of(*var).to_string(),
            TypeErrorContext::ConstValue { name } => kb.local_name_of(*name).to_string(),
            TypeErrorContext::OperationAsFunctionValue { op_name }
            | TypeErrorContext::OperationTypeParams { op_name } => {
                kb.local_name_of(*op_name).to_string()
            }
            // The receiver's identity is not carried — the member name is what locates the
            // projection for the reader, and it rides in `field_name` below.
            TypeErrorContext::DotProjection { .. } => "<dot projection>".to_string(),
            // The binder IS the subject here; there is no enclosing named entity to
            // report (a lambda is anonymous), so the name rides in `field_name` below.
            TypeErrorContext::BinderAnnotation { .. } => "<binder>".to_string(),
            TypeErrorContext::PatternPosition { .. } => "pattern".to_string(),
            TypeErrorContext::BooleanPosition { construct, .. } => (*construct).to_string(),
            TypeErrorContext::CollectionElement { construct, .. } => (*construct).to_string(),
            // (the `source` rides in `kind_tag`)
            TypeErrorContext::Construction { ctor } => kb.local_name_of(*ctor).to_string(),
            TypeErrorContext::SpecInstance { spec } => kb.local_name_of(*spec).to_string(),
            TypeErrorContext::DictionaryInstance => "Dictionary".to_string(),
            TypeErrorContext::InstancePair => "Instance".to_string(),
            TypeErrorContext::RuleColumn { relation, .. } => {
                kb.local_name_of(*relation).to_string()
            }
            TypeErrorContext::RuleBound { rule, .. } => kb.local_name_of(*rule).to_string(),
            TypeErrorContext::SortParameter { sort, .. } => kb.local_name_of(*sort).to_string(),
            TypeErrorContext::RuleTypeParameter { rule, .. } => kb.local_name_of(*rule).to_string(),
            TypeErrorContext::Constraint { label } => kb.local_name_of(*label).to_string(),
        }
    }

    /// WI-510: a stable, variant-identifying tag rendered alongside the
    /// flattened `entity.field` strings so two structurally different checks
    /// that happen to flatten to the same names (an `EntityField` field-arg
    /// check and an `OperationArgument` arg check both surfacing as
    /// `field_access.field`, WI-509) are distinguishable in the diagnostic.
    pub fn kind_tag(&self) -> &'static str {
        match self {
            TypeErrorContext::EntityField { .. } => "entity-field",
            TypeErrorContext::OperationArgument { .. } => "op-arg",
            TypeErrorContext::OperationReturn { .. } => "op-return",
            TypeErrorContext::OperationEffects { .. } => "op-effects",
            TypeErrorContext::OperationMatch { .. } => "op-match",
            TypeErrorContext::Rule { .. } => "rule",
            TypeErrorContext::LetBinding { .. } => "let-binding",
            TypeErrorContext::ConstValue { .. } => "const",
            TypeErrorContext::OperationAsFunctionValue { .. } => "op-as-fn-value",
            TypeErrorContext::OperationTypeParams { .. } => "op-type-params",
            TypeErrorContext::DotProjection { .. } => "dot-projection",
            TypeErrorContext::BinderAnnotation { .. } => "binder-annotation",
            TypeErrorContext::PatternPosition { .. } => "pattern-position",
            TypeErrorContext::BooleanPosition { .. } => "boolean-position",
            TypeErrorContext::CollectionElement {
                source: ElementTypeSource::Declared,
                ..
            } => "collection-element",
            TypeErrorContext::CollectionElement {
                source: ElementTypeSource::Siblings,
                ..
            } => "collection-element-join",
            TypeErrorContext::Construction { .. } => "construction",
            TypeErrorContext::SpecInstance { .. } => "instance",
            TypeErrorContext::DictionaryInstance => "dictionary-instance",
            TypeErrorContext::InstancePair => "instance-pair",
            TypeErrorContext::RuleColumn { .. } => "rule-column",
            TypeErrorContext::RuleBound { .. } => "rule-bound",
            TypeErrorContext::SortParameter { .. } => "sort-parameter",
            TypeErrorContext::RuleTypeParameter { .. } => "rule-type-parameter",
            TypeErrorContext::Constraint { .. } => "constraint",
        }
    }

    pub fn field_name(&self, kb: &KnowledgeBase) -> String {
        match self {
            TypeErrorContext::EntityField { field, .. } => kb.local_name_of(*field).to_string(),
            TypeErrorContext::OperationArgument { param, .. } => {
                kb.local_name_of(*param).to_string()
            }
            TypeErrorContext::OperationReturn { .. } => "return".to_string(),
            TypeErrorContext::OperationEffects { .. } => "effects".to_string(),
            TypeErrorContext::OperationMatch { .. } => "match".to_string(),
            TypeErrorContext::Rule { field, .. } => field.name().to_string(),
            TypeErrorContext::LetBinding { .. } => "annotation".to_string(),
            TypeErrorContext::ConstValue { .. } => "value".to_string(),
            TypeErrorContext::OperationAsFunctionValue { .. } => "function-value".to_string(),
            TypeErrorContext::OperationTypeParams { .. } => "type_args".to_string(),
            TypeErrorContext::DotProjection { member } => kb.local_name_of(*member).to_string(),
            TypeErrorContext::BinderAnnotation { binder } => kb.local_name_of(*binder).to_string(),
            TypeErrorContext::PatternPosition { pattern } => match pattern {
                WrittenPattern::Literal => "literal".to_string(),
                WrittenPattern::Constructor(ctor) => kb.local_name_of(*ctor).to_string(),
                WrittenPattern::Tuple => "tuple".to_string(),
            },
            TypeErrorContext::BooleanPosition { slot, .. } => (*slot).to_string(),
            // 1-BASED, because it is read by whoever wrote the literal and they counted
            // from one. The 0-based `index` is kept in the variant so the value is the
            // element's position in `pos_args` and needs no reader to undo the display.
            TypeErrorContext::CollectionElement { index, .. } => format!("element {}", index + 1),
            TypeErrorContext::Construction { .. } => "construction".to_string(),
            TypeErrorContext::SpecInstance { .. } => "instance".to_string(),
            TypeErrorContext::DictionaryInstance => "instance".to_string(),
            TypeErrorContext::InstancePair => "place".to_string(),
            TypeErrorContext::RuleColumn { column, .. } => kb.local_name_of(*column).to_string(),
            TypeErrorContext::RuleBound { var, .. } => kb.local_name_of(*var).to_string(),
            TypeErrorContext::SortParameter { param, .. } => kb.local_name_of(*param).to_string(),
            TypeErrorContext::RuleTypeParameter { param, .. } => kb.local_name_of(*param).to_string(),
            TypeErrorContext::Constraint { .. } => "goals".to_string(),
        }
    }
}

/// WI-K88TN — WHY a `requires` goal went undischarged, which decides what the author
/// is told to do about it.
///
/// The two are told apart by ONE question — does the judged clause still carry a
/// `Var::Rigid`? — and that is the same question [`value_carries_undecided_var`] asks to
/// let the clause through the gate at all, read at the other end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PreconditionFailure {
    /// The call decided every variable in the clause and the resulting goal is not
    /// provable from Γ + KB. The repair is at THIS call: establish the fact.
    AtCallSite,
    /// The clause is universally quantified over a type variable the ENCLOSING
    /// operation's signature binds — `relay(t: Text[L = ?m]) = send(t)` raising
    /// `∀m. flows_to(m, Public)` — and holds for no instantiation. Nothing at this call
    /// can establish it, because the caller of the ENCLOSING operation is what picks
    /// `?m`; the repair is to declare the clause on that operation, which propagates it
    /// to those callers (and is then discharged here from Γ — [`op_requires_gamma`]).
    /// `enclosing` is the operation that owes the declaration — NOT the callee the
    /// obligation came from, which is what the error is otherwise attributed to.
    UndeclaredInWrapper { enclosing: Symbol },
    /// The clause carries a rigid variable NO signature in scope binds, so there is no
    /// declaration that could name it and no call that could instantiate it.
    ///
    /// A `Var::Rigid` HAS TWO PRODUCERS WITH OPPOSITE QUANTIFIERS, and telling them
    /// apart is what this third case is for. `rigidify_op_type_params` /
    /// `rigidify_unwritten_sort_params` skolemize a signature's own parameters — ∀,
    /// declarable, the case above. `open_existential_return` mints a FRESH ρ per use as
    /// an ∃ WITNESS for a variable in a callee's return (`pick() -> Text[L = ?k]`), and
    /// that one is bound by nothing: `f() = send(pick())` cannot be repaired by writing
    /// `requires flows_to(?k, Public)` on `f`, because `?k` there is a new flex variable
    /// of `f`'s own and never meets ρ. MEASURED — the prescribed repair returned the
    /// BYTE-IDENTICAL error, which is a loop, not a diagnostic.
    ///
    /// The refusal itself is right either way (nothing may be assumed about an opaque
    /// witness, which is what makes the opening sound); only the repair differs, so this
    /// case says what is actually wrong instead of naming a line that will not help.
    /// Membership in [`TypingEnv::param_rigids`] is the discriminator, and
    /// [`constrained_param_receiver_type`] already states why that list is the precise
    /// question: it holds "exactly the parameters in scope", and such a variable "IS a
    /// parameter a `requires` clause can name and a call can instantiate".
    UndischargeableWitness,
}

impl TypeError {
    /// WI-510: capture the caller's source location. `#[track_caller]` makes
    /// `Location::caller()` return the location of *this* call — i.e. the
    /// `TypeError::TypeMismatch { site: TypeError::here(), … }` construction
    /// site — so every lossy `TypeError` records where it was built. Zero
    /// runtime cost (a `&'static` pointer).
    #[track_caller]
    pub fn here() -> &'static std::panic::Location<'static> {
        std::panic::Location::caller()
    }

    pub fn format(&self, kb: &KnowledgeBase) -> String {
        match self {
            TypeError::ChangesSealedCode { message, .. } => message.clone(),
            TypeError::ChangesEarlierFactSelection { message, .. } => message.clone(),
            TypeError::TypeMismatch {
                expected,
                actual,
                quoted,
                ..
            } => {
                // WI-795: the SAME pair renderer `to_load_error` uses. This is a
                // second, currently-unreached rendering of the same two values —
                // rendering them independently here would silently reintroduce the
                // `expected X, got X` arity blindness on whichever path reaches it
                // first. WI-20260824-Q0093: and the same quoted suffix, for the
                // same reason — two renderings of one error may not say different
                // things about it.
                let (expected, actual) = render_mismatch_pair(kb, expected, actual);
                let actual = match quoted {
                    Some(d) => format!("{actual} ({d})"),
                    None => actual,
                };
                format!("type mismatch: expected {expected}, got {actual}")
            }
            TypeError::NoFiniteType { var, holds, .. } => {
                let (expected, actual) = no_finite_type_text(kb, var, holds);
                format!("type mismatch: expected {expected}, got {actual}")
            }
            TypeError::NoParentSort { name } => {
                format!("entity has no parent sort: {}", kb.local_name_of(*name))
            }
            TypeError::UnresolvedName { name, .. } => {
                format!("unresolved name: {}", kb.local_name_of(*name))
            }
            TypeError::NamespaceHasNoValue { namespace, .. } => {
                crate::kb::load::namespace_has_no_value_message(kb.qualified_name_of(*namespace))
            }
            TypeError::DottedNameNamesNothing {
                path,
                prefix,
                missing,
                from_scope,
                ..
            } => crate::kb::load::dotted_name_names_nothing_message(
                path,
                prefix.map(|(p, kind)| (kind, kb.qualified_name_of(p))),
                missing,
                kb.scope_display_name(*from_scope),
            ),
            TypeError::NoConstructor { name, .. } => {
                format!("no constructor: {}", kb.local_name_of(*name))
            }
            TypeError::IncompleteConstruction { ctor, missing, .. } => {
                incomplete_construction_message(kb, *ctor, missing)
            }
            TypeError::UnknownApplyFunctor { name, .. } => match name_applied_as_call(kb, *name) {
                Some(advice) => format!("unknown apply functor: {}: {advice}", kb.local_name_of(*name)),
                None => format!("unknown apply functor: {}", kb.local_name_of(*name)),
            },
            TypeError::UndefinedDataFunctor { name, .. } => {
                crate::kb::load::undefined_rule_body_term_message(kb.qualified_name_of(*name))
            }
            TypeError::RuleBodyEffect {
                call,
                handed,
                effect,
                ..
            } => rule_body_effect_message(kb, *call, *handed, effect),
            TypeError::BareMemberCall {
                member,
                owning_sorts,
                dot_dispatchable,
                ..
            } => {
                let sort_names: Vec<String> = owning_sorts
                    .iter()
                    .map(|s| kb.local_name_of(*s).to_string())
                    .collect();
                bare_member_call_message(kb.local_name_of(*member), &sort_names, *dot_dispatchable)
            }
            TypeError::UnreducedEquationFunctor {
                functor, census, ..
            } => unreduced_equation_functor_message(kb.qualified_name_of(*functor), *census),
            TypeError::DispatchNoMatch { op, unmet, .. } => {
                format!(
                    "dispatch failed: no impl of {} for the per-call bindings{}",
                    kb.qualified_name_of(*op),
                    render_unmet(unmet),
                )
            }
            TypeError::DispatchAmbiguous { op, tie, in_rule_own_term, .. } => {
                let (candidates, repair) = render_call_tie(kb, tie, *in_rule_own_term);
                unselected_instance_message(
                    kb.qualified_name_of(*op),
                    kb.qualified_name_of(tie.spec),
                    &candidates,
                    &repair,
                )
            }
            // WI-1012: rendered by the channel's own owner, shared with the eval
            // `Display` and both `LoadError` renderings (the `MacroRejected` /
            // `unselected_instance_message` discipline).
            TypeError::AmbiguousSpecOpDispatch {
                op,
                carrier,
                candidates,
                repair,
                in_dictionary,
                ..
            } => ambiguous_spec_op_dispatch_message(
                kb.qualified_name_of(*op),
                kb.qualified_name_of(*carrier),
                candidates,
                *repair,
                in_dictionary.as_deref(),
            ),
            TypeError::NoSuchTypeParam { op, name, .. } => {
                format!(
                    "{} has no type parameter named '{}'{}",
                    kb.qualified_name_of(*op),
                    kb.local_name_of(*name),
                    members_no_bracket_names(kb, *op, Some(*name)),
                )
            }
            TypeError::ExcessCallTypeArgs {
                op, given, free, ..
            } => {
                format!(
                    "{} is over-applied at its type-argument bracket: {given} positional \
                     type argument(s) but {free} type parameter(s) left to bind{}",
                    kb.qualified_name_of(*op),
                    members_no_bracket_names(kb, *op, None),
                )
            }
            TypeError::DuplicateCallTypeArg { op, name, .. } => {
                format!(
                    "{} binds the type parameter '{}' more than once in one call-site \
                     bracket",
                    kb.qualified_name_of(*op),
                    kb.local_name_of(*name),
                )
            }
            TypeError::ReceiverBracketConflict {
                op,
                param,
                receiver,
                callee,
                ..
            } => {
                format!(
                    "the receiver and the callee bracket on the call to {} bind \
                     '{}' differently: '{}' at the receiver, '{}' at the callee",
                    kb.qualified_name_of(*op),
                    kb.local_name_of(*param),
                    type_display_name_value(kb, receiver),
                    type_display_name_value(kb, callee),
                )
            }
            TypeError::TypeArgsOnNonOperation { callee, .. } => {
                format!(
                    "'{}' is not an operation, so it has no type-parameter list a \
                     call-site `[…]` bracket could bind",
                    short_name_of(kb.qualified_name_of(*callee)),
                )
            }
            TypeError::DotBracketUnread { member, reading, .. } => {
                dot_bracket_unread_message(short_name_of(kb.local_name_of(*member)), *reading)
            }
            TypeError::CallOfClauseDefinedOperation { op, arity, .. } => {
                let qn = kb.qualified_name_of(*op);
                let short = short_name_of(qn);
                let goal = clause_defined_operation_goal(kb, *op, *arity);
                format!(
                    "a call of `{qn}`, which is defined by clauses alone: clauses answer \
                     a goal, not a call, and the operation has no body, host mapping or \
                     builtin to run. In a rule body write the goal `{goal}`. To call it, \
                     give the operation a body. To read its clauses as a value, write \
                     them as a rule alone — no `operation` line, a variable for each \
                     head argument — and cite the rule as a relation \
                     (`{short}(…).takeN(n)`)"
                )
            }
            TypeError::CallOfOperationWithoutBody { op, text, .. } => {
                call_without_body_message(kb, *op, *text)
            }
            TypeError::SimpRewriteLimit {
                op, rule, limit, ..
            } => simp_limit_message(kb, *op, *rule, *limit),
            TypeError::CallOfUnselectableSpecOperation {
                op,
                spec,
                reached,
                clauses,
                result_only,
                provided,
                ..
            } => {
                let qn = kb.qualified_name_of(*op);
                let spec_qn = kb.qualified_name_of(*spec);
                let short = short_name_of(qn);
                let body = short_name_of(kb.qualified_name_of(*reached));
                let what = if reached == op {
                    "it".to_string()
                } else {
                    format!(
                        "its body calls `{}` at that same sort, which",
                        kb.qualified_name_of(*reached)
                    )
                };
                let own = if *clauses {
                    format!(
                        "{what} is defined by clauses alone, and clauses answer a goal, not a call"
                    )
                } else if reached == op {
                    "it has no body, host mapping or builtin".to_string()
                } else {
                    format!("{what} has no body, host mapping or builtin")
                };
                let params = kb
                    .type_params_of_sort(*spec)
                    .iter()
                    .map(|p| format!("{p} = …"))
                    .collect::<Vec<_>>()
                    .join(", ");
                if !*provided {
                    return format!(
                        "a call of `{qn}` that nothing can run: nothing provides `{spec_qn}`, so \
                         no provider can be selected and the call reaches `{qn}` itself, and \
                         {own}. Declare a sort that provides `{spec_qn}` and supplies \
                         `{short}`, and call it at that instance, or give `{body}` a body"
                    );
                }
                // A sort with no parameter has no instance a bracket could name: the repair
                // is a provider's own member, as for a result-only member.
                if params.is_empty() && !*result_only {
                    return format!(
                        "a call of `{qn}` that nothing can run: `{spec_qn}` may be provided, \
                         but no provider can be selected here — no argument, result or effect \
                         of `{short}` stands at `{spec_qn}`, and no `requires {spec_qn}` is in \
                         scope — so the call reaches `{qn}` itself, and {own}. Call the member \
                         of a sort that provides `{spec_qn}` by that sort's name \
                         (`Provider.{short}(…)`), or give `{body}` a body"
                    );
                }
                if *result_only {
                    return format!(
                        "a call of `{qn}` that nothing can run: `{short}` names `{spec_qn}` in \
                         its result alone, and `Self` in `{spec_qn}` is `{spec_qn}`, so the \
                         call names no provider — no argument stands at `{spec_qn}` and no \
                         `requires {spec_qn}[…]` is in scope — and reaches `{qn}` itself, and \
                         {own}. Call the member of a sort that provides `{spec_qn}` by that \
                         sort's name (`Provider.{short}(…)`), or give `{body}` a body"
                    );
                }
                format!(
                    "a call of `{qn}` that nothing can run: `{spec_qn}` may be provided, but \
                     no provider can be selected here — no argument, result or effect of \
                     `{short}` stands at `{spec_qn}` or at a parameter of it, the call writes \
                     no bracket, and no `requires {spec_qn}[…]` is in scope — so the call \
                     reaches `{qn}` itself, and {own}. Name the instance in the call's \
                     bracket, `{qn}[{params}](…)`, with a `requires {spec_qn}[…]` on the \
                     enclosing operation where the bracket names a parameter of it, or give \
                     `{body}` a body",
                )
            }
            TypeError::DictionaryCannotAnswer { op, detail, .. } => {
                format!("a call of `{}` that no dictionary can answer: {detail}", kb.qualified_name_of(*op))
            }
            TypeError::CarrierSuppliesNoMember {
                op, spec, carrier, ..
            } => {
                let qn = kb.qualified_name_of(*op);
                let short = short_name_of(qn);
                let carrier_qn = kb.qualified_name_of(*carrier);
                format!(
                    "a call of `{qn}` at `{carrier_qn}` that nothing can run: `{carrier_qn}` \
                     provides `{}` but supplies no `{short}`, and `{qn}` has no body, host \
                     mapping or builtin. Give `{carrier_qn}` a member `{short}`, or call it \
                     on a value of a sort that supplies one",
                    kb.qualified_name_of(*spec),
                )
            }
            TypeError::CallNamesNoInstance {
                op,
                spec,
                suggestion,
                ..
            } => format!(
                "a call of `{}` that names no instance of `{}`: nothing at the call — its \
                 bracket, its arguments, the type expected of its result — fixes a parameter \
                 of `{1}`, and no single provision answers it. A `requires` in scope supplies \
                 the evidence for the instance a call names, and does not say which instance \
                 that is. Write the instance in the call's bracket: `{suggestion}`",
                kb.qualified_name_of(*op),
                kb.qualified_name_of(*spec),
            ),
            TypeError::ConditionAtUnprovidedSpec { op, spec, .. } => format!(
                "a call of `{}` whose instance of `{1}` this clause leaves open, and nothing \
                 provides `{1}`: no value can carry an instance of it, so no condition of the \
                 clause can hold. Declare a sort that provides `{1}`, or write the rule in a \
                 sort that `requires` it, whose citation supplies it",
                kb.qualified_name_of(*op),
                kb.qualified_name_of(*spec),
            ),
            TypeError::ParameterNamedApart {
                op,
                spec,
                open,
                providers,
                suggestion,
                ..
            } => {
                let quote = |xs: &mut dyn Iterator<Item = String>| {
                    xs.map(|x| format!("`{x}`")).collect::<Vec<_>>().join(" and ")
                };
                // One provider writing the provisions that disagree (WI-20261122-CXR5B, d5 of
                // `docs/design/spec-carrier-set.md`) is one subject.
                let provide = if providers.len() == 1 { "provides" } else { "provide" };
                let twice = if providers.len() == 1 { " more than once" } else { "" };
                format!(
                    "a call of `{}` that names no instance of `{}`: it leaves {} open, and {} \
                     {provide} `{1}`{twice} at what it fixes, naming different types for it. Write \
                     the instance: `{suggestion}`",
                    kb.qualified_name_of(*op),
                    kb.qualified_name_of(*spec),
                    quote(&mut open.iter().cloned()),
                    quote(&mut providers.iter().map(|p| kb.qualified_name_of(*p).to_string())),
                )
            }
            TypeError::AmbiguousRequirementKey {
                op, name, slots, ..
            } => {
                format!(
                    "'{}' names more than one requirement slot of {} ({}) — a spec's \
                     SHORT NAME selects a provider only when it picks out ONE anonymous \
                     slot; name the slot you mean (`requires <name>: {0}[…]`) and bind \
                     that name instead",
                    kb.local_name_of(*name),
                    kb.qualified_name_of(*op),
                    slots.join(", "),
                )
            }
            TypeError::SelectionValueNotASort { op, spec, .. } => {
                let spec_qn = kb.qualified_name_of(*spec);
                format!(
                    "the `[{} = …]` binding on {} selects a provider, so its value must \
                     name a WITNESS SORT — a sort declaring `provides {2}[…]`",
                    short_name_of(spec_qn),
                    kb.qualified_name_of(*op),
                    spec_qn,
                )
            }
            TypeError::SlotSelectionUnindexable {
                op, owner, binder, ..
            } => {
                format!(
                    "the `[{} = …]` binding on `{}` at {} names a requirement slot whose \
                     position in that sort's dictionary chain could not be established, \
                     so it cannot be honoured",
                    kb.local_name_of(*binder),
                    kb.qualified_name_of(*owner),
                    kb.qualified_name_of(*op),
                )
            }
            TypeError::ErasedRequirementSlot {
                op,
                binder,
                spec,
                provider,
                reason,
                ..
            } => {
                let would_take = match provider {
                    Some(p) => format!(
                        "; a construction here would answer for {}",
                        kb.qualified_name_of(*p)
                    ),
                    None => String::new(),
                };
                // WI-20260921-EE0EP — the common case is SUPPLIED now (a top-level
                // unwritten slot on a parameter takes that argument's own dictionary), so
                // these two arms are the residues, and each names the repair that exists.
                match reason {
                    ErasedSlotReason::AmbiguousWithFrame => format!(
                        "the call to {0} reads the named requirement slot `{1}: {2}` off a \
                         parameter whose type omits it — which would be supplied from \
                         that argument's own type, except that something else in this \
                         frame already answers `{2}` here (an anonymous `requires` of the \
                         same spec, a second parameter of the same carrier, or another \
                         slot of that carrier at the same type){3}. A body \
                         reads a GOAL and not a parameter, so there is no way to say which \
                         of them is meant, and answering from the wrong one is a silent \
                         wrong order. Name the slot and write that name in the parameter's \
                         type (`requires {1}: {2}[…]`, `… {1} = {1} …`) so the read is \
                         unambiguous",
                        kb.qualified_name_of(*op),
                        kb.local_name_of(*binder),
                        kb.qualified_name_of(*spec),
                        would_take,
                    ),
                    ErasedSlotReason::NoReceiver => format!(
                        "the call to {0} leaves its named requirement slot `{1}: {2}` \
                         universally quantified, and NOTHING HERE CAN SUPPLY IT: the \
                         argument's type names no provider either, so there is no \
                         dictionary to forward and any construction would answer for a \
                         value that already chose{4}. A bracket at THIS call does not \
                         reach it — `{3}[{1} = …]` and `{0}[{1} = …]` pin the PARAMETER's \
                         type while the argument's own stays a skolem, which unifies with \
                         nothing but itself. Write `{1}` where the value is PRODUCED: in \
                         the return type of the operation that builds it \
                         (`-> {3}[…, {1} = <witness>]`), or, for an element reached by a \
                         pattern match, in the element type itself",
                        kb.qualified_name_of(*op),
                        kb.local_name_of(*binder),
                        kb.qualified_name_of(*spec),
                        short_name_of(kb.qualified_name_of(*op)),
                        would_take,
                    ),
                }
            }
            TypeError::WitnessDoesNotProvide {
                op,
                witness,
                spec,
                at_bindings,
                ..
            } => {
                let spec_qn = kb.qualified_name_of(*spec);
                if *at_bindings {
                    format!(
                        "{} provides {}, but not at the bindings this call to {} needs \
                         — the selected witness must provide the spec AS INSTANTIATED \
                         here, not merely somewhere",
                        kb.qualified_name_of(*witness),
                        spec_qn,
                        kb.qualified_name_of(*op),
                    )
                } else {
                    // CHANNEL-NEUTRAL, and that is a correction (WI-20260911-6B67S).
                    // This read "a call-site `[Spec = W]` on {op}", which was true while
                    // the only producer was a written bracket. It is not: a selection is
                    // equally made by a TYPE that carries the slot — an argument's
                    // declared `s: SortedSet[T = Int64, O = NotOrd]`, with no bracket
                    // anywhere in the author's file — and once
                    // [`selections_from_slot_bindings`] runs check 1 that channel reaches
                    // this arm too. Telling that author to fix a bracket on a stdlib
                    // operation names syntax they never wrote, which is the same species
                    // of false diagnostic this ticket exists to remove. `Spec = W` is
                    // the SELECTION, which both channels really do make; the repair
                    // clause is what stays actionable and is unchanged.
                    format!(
                        "{} does not provide {} — a selection of `{} = {}` at {} must \
                         name a sort that declares `provides {1}[…]`",
                        kb.qualified_name_of(*witness),
                        spec_qn,
                        short_name_of(spec_qn),
                        short_name_of(kb.qualified_name_of(*witness)),
                        kb.qualified_name_of(*op),
                    )
                }
            }
            TypeError::HandedProvidersTie {
                op,
                spec,
                first,
                second,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*op);
                let member = short_name_of(op_qn);
                let spec_name = short_name_of(kb.qualified_name_of(*spec));
                format!(
                    "a call of `{op_qn}` that two providers of `{spec_name}` the operation is \
                     handed answer, {first} and {second}, and nothing in the call says which: \
                     hand one to a helper that takes it (`(c: {spec_name})`), or name the \
                     provider in the call's bracket, `{spec_name}.{member}[{spec_name} = …](…)`"
                )
            }
            TypeError::RequirementReadTie {
                op,
                spec,
                first,
                second,
                by_name,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*op);
                let member = short_name_of(op_qn);
                let spec_name = short_name_of(kb.qualified_name_of(*spec));
                let (first, second) = (kb.local_name_of(*first), kb.local_name_of(*second));
                let in_full = |name: &str| format!("`{spec_name}.{member}[{spec_name} = {name}](…)`");
                let advice = if *by_name {
                    format!(
                        "write `{first}.{member}(…)` or `{second}.{member}(…)`, which is {} \
                         in full",
                        in_full(first),
                    )
                } else {
                    format!("write {} or {}", in_full(first), in_full(second))
                };
                format!(
                    "a call of {op_qn} that two requirements of the enclosing declaration \
                     cover, `{first}` and `{second}` — one sort at one type under two \
                     names — and that names neither: {advice}",
                )
            }
            TypeError::UnnamedRequirementTie {
                op,
                spec,
                first,
                second,
                apart,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*op);
                let member = short_name_of(op_qn);
                let spec_name = short_name_of(kb.qualified_name_of(*spec));
                let written = apart.iter().map(|p| format!("{p} = …")).collect::<Vec<_>>().join(", ");
                format!(
                    "a call of {op_qn} that two requirements of the enclosing declaration with no \
                     name both cover, `{first}` and `{second}` — two instances of `{spec_name}`, \
                     which nothing the call writes tells apart: write the one meant in the call's \
                     bracket, `{spec_name}[…, {written}].{member}(…)`, or name the two \
                     requirements and call through the name",
                )
            }
            TypeError::UnnamedRequirementBesideTwo {
                spec,
                first,
                second,
                ..
            } => unnamed_requirement_line_detail(
                spec,
                kb.local_name_of(*first),
                kb.local_name_of(*second),
            ),
            TypeError::NamedRequirementNotAtCall {
                op,
                spec,
                binder,
                held,
                ..
            } => {
                let name = kb.local_name_of(*binder);
                match held {
                    Some(held) => format!(
                        "`{name}` is `requires {held}`, which is not the instance of {} this \
                         call of {} is at — a requirement answers a call at the type it is \
                         stated for",
                        kb.qualified_name_of(*spec),
                        kb.qualified_name_of(*op),
                    ),
                    None => format!(
                        "`{name}` names a requirement of the enclosing declaration, and no \
                         dictionary is held under that name where this call of {} is \
                         written",
                        kb.qualified_name_of(*op),
                    ),
                }
            }
            TypeError::ConflictingSelection {
                op,
                spec,
                first,
                second,
                ..
            } => {
                format!(
                    "two providers are selected for {} at the call to {}: {} and {} — \
                     for one requirement: a `requires` line with no name of its own \
                     states the requirement the line beside it names, and the one takes \
                     one provider",
                    kb.qualified_name_of(*spec),
                    kb.qualified_name_of(*op),
                    kb.qualified_name_of(*first),
                    kb.qualified_name_of(*second),
                )
            }
            TypeError::InvalidTypeArgument { sort, problem, .. } => problem.describe(kb, *sort),
            TypeError::UnconstrainedTypeParam { op, type_param, .. } => {
                let (param, advice) = unconstrained_type_param_text(kb, *op, *type_param);
                format!(
                    "type parameter '{param}' of {} is unconstrained — {advice}",
                    kb.qualified_name_of(*op),
                )
            }
            TypeError::UnconstrainedCitationParam {
                relation,
                sort,
                type_param,
                ..
            } => citation_param_message(kb, *relation, *sort, *type_param),
            TypeError::UnfixedRelationColumn {
                relation,
                column,
                ty,
                slot,
                parameter,
                cited_at,
                ..
            } => unfixed_relation_column_message(kb, *relation, *column, ty, slot.as_deref(), *parameter, *cited_at),
            TypeError::RuleNotChosen {
                relation,
                column,
                why,
                written,
                ..
            } => rule_not_chosen_message(kb, *relation, *column, why, written),
            TypeError::ColumnTypeNotDeclared { spec, member, column, written, .. } => {
                column_type_not_declared_message(kb, *spec, *member, *column, written)
            }
            TypeError::UnfixedFactGoal {
                relation,
                sort,
                param,
                ty,
                slot,
                ..
            } => unfixed_fact_goal_message(kb, *relation, *sort, *param, ty, slot.as_deref()),
            TypeError::MissingRequiresForSpecOp {
                spec_op_sym,
                spec_sort_sym,
                abstract_params,
                site,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*spec_op_sym);
                let clause = missing_requires_clause(kb, *spec_sort_sym, abstract_params);
                format!(
                    "spec op `{op_qn}` called at abstract type — {}, or specialize to a concrete carrier{}",
                    missing_requires_repair(kb, &clause, *spec_sort_sym, *spec_op_sym, *site),
                    structural_equality_hint(kb, *spec_op_sym),
                )
            }
            TypeError::LicensedCallWithoutRoute { spec_op_sym, .. } => format!(
                "a `requires` of the enclosing sort covers `{}` over its carrier, and no slot of \
                 the body's frame answers it at the call's types, so nothing would run it",
                kb.qualified_name_of(*spec_op_sym)
            ),
            TypeError::ProvisionConditionOutOfScope {
                op,
                spec_op_sym,
                spec_sort_sym,
                provisions,
                ..
            } => {
                let spec_short = short_name_of(kb.qualified_name_of(*spec_sort_sym)).to_string();
                let blocks: Vec<String> = provisions
                    .iter()
                    .map(|p| {
                        format!(
                            "`provides {}[…] :- … where … end`",
                            short_name_of(kb.qualified_name_of(*p))
                        )
                    })
                    .collect();
                format!(
                    "`{}` calls `{}`, whose `{}` evidence is a condition of {} — and a \
                     provision's conditions are in scope only for the operations written in \
                     its `where` block (proposal 066). Move `{}` into that block, or give it \
                     its own `requires {}[…]`",
                    kb.qualified_name_of(*op),
                    kb.qualified_name_of(*spec_op_sym),
                    spec_short,
                    blocks.join(" or "),
                    short_name_of(kb.qualified_name_of(*op)),
                    spec_short,
                )
            }
            TypeError::UnfillableOperationRequirement {
                callee_op,
                spec_sort_sym,
                carrier_sym,
                ..
            } => {
                let spec_qn = kb.qualified_name_of(*spec_sort_sym);
                format!(
                    "`{}` requires `{}` at carrier `{}`, and this clause can neither \
                     supply it nor declare it — `{}` provides no `{}`. Add a `provides \
                     {}[…]` for `{}` (or a witness sort that provides it), or declare it \
                     with the rule head's introducer, `rule r[A](…) :- {}[…]`, to take the \
                     obligation on",
                    kb.qualified_name_of(*callee_op),
                    spec_qn,
                    kb.qualified_name_of(*carrier_sym),
                    kb.qualified_name_of(*carrier_sym),
                    spec_qn,
                    short_name_of(spec_qn),
                    kb.qualified_name_of(*carrier_sym),
                    short_name_of(spec_qn),
                )
            }
            TypeError::NoProvisionAtCarriers {
                callee_op,
                spec_sort_sym,
                bindings,
                body,
                declares,
                ..
            } => {
                let spec_qn = kb.qualified_name_of(*spec_sort_sym);
                let short = short_name_of(spec_qn);
                let at = carrier_bindings_text(kb, bindings);
                let op_qn = kb.qualified_name_of(*callee_op);
                match body {
                    CallBody::Rule => format!(
                        "`{op_qn}` requires `{spec_qn}` at `{at}`, and no provision binds that — \
                         this clause can neither supply it nor declare it. Add a `provides \
                         {short}[{at}]` (on a sort, or a witness sort), or declare it with the \
                         rule head's introducer, `rule r[A](…) :- {short}[…]`, to take the \
                         obligation on"
                    ),
                    CallBody::Operation | CallBody::Constant => format!(
                        "`{op_qn}` requires `{spec_qn}` at `{at}`, and no provision binds that — \
                         {}. Add a `provides {short}[{at}]` (on a sort, or a witness sort){}",
                        body.own_requirement(short, *declares),
                        body.take_it_on_or_cover(short, *declares),
                    ),
                }
            }
            TypeError::SortParamWithoutCarrier {
                op,
                sort,
                sort_param,
                param,
                nested,
                through,
                defaulted,
                ..
            } => {
                let (expected, got) = sort_param_without_carrier_detail(
                    kb,
                    *sort,
                    *sort_param,
                    *param,
                    *nested,
                    *through,
                    *defaulted,
                );
                format!(
                    "in `{}`: expected {expected}, got {got}",
                    kb.qualified_name_of(*op)
                )
            }
            // WI-20260919-N31XX — 065's message verbatim: the parameter, the read, and
            // the clause to add, on the operation that must carry it.
            TypeError::TypeValueReadUnbacked { param, op, .. } => {
                let p = type_param_display_name(kb, *param);
                format!(
                    "`{p}` is read as a VALUE here, and nothing in scope requires \
                     `TypeValue[T = {p}]` — so the signature of `{}` promises nothing \
                     about whether it inspects `{p}` (proposal 065). Add `requires \
                     anthill.reflect.TypeValue[T = {p}]` to `{}`, or use `{p}` only in \
                     type position",
                    kb.qualified_name_of(*op),
                    short_name_of(kb.qualified_name_of(*op)),
                )
            }
            TypeError::TypeValueMemberReadUnbacked {
                read,
                place: MemberReadPlace::Parameter,
                op,
                ..
            } => format!(
                "`{read}` is read as a VALUE here, and no clause of `{}` requires \
                 `TypeValue[T = {read}]` — so its signature promises nothing about whether it \
                 inspects `{read}` (proposal 065). Add `requires anthill.reflect.TypeValue[T = \
                 {read}]` to `{}`, or use `{read}` only in type position",
                kb.qualified_name_of(*op),
                short_name_of(kb.qualified_name_of(*op)),
            ),
            TypeError::TypeValueMemberReadUnbacked { read, place, .. } => {
                unwritable_member_read(read, *place)
            }
            TypeError::UnboundVariableRead {
                var, owner, param, ..
            } => {
                let (expected, got) = unbound_variable_detail(kb, *var, *owner, *param);
                format!("expected {expected}, got {got}")
            }
            TypeError::UnsatisfiableRequirement {
                op,
                callee_sort,
                usage,
                refusal,
                ..
            } => refusal.render(kb, *op, *callee_sort, *usage),
            TypeError::NonBoolOpInGoalPosition {
                op_sym,
                return_sort,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*op_sym);
                format!(
                    "operation `{}` returns `{}`, not `Bool` — it cannot be used as a rule-body condition (goal position). Only a Bool-returning operation is gated there as `eq({}(…), true)`; a non-Bool operation has no relational reading — a goal binds its result in one more positional column or in a column named `result:` (`{}(…, result: ?r)`)",
                    op_qn,
                    kb.qualified_name_of(*return_sort),
                    short_name_of(op_qn),
                    short_name_of(op_qn),
                )
            }
            TypeError::ConstantInGoalPosition { literal, .. } => {
                crate::kb::load::constant_in_goal_position_message(literal)
            }
            TypeError::ConstInGoalPosition { name, problem, .. } => {
                crate::kb::load::const_in_goal_position_message(kb.qualified_name_of(*name), problem)
            }
            TypeError::EquationSubjectInGoalPosition { functor, .. } => {
                crate::kb::load::equation_subject_in_goal_position_message(
                    kb.qualified_name_of(*functor),
                )
            }
            TypeError::NamespaceAsGoal { namespace, .. } => crate::kb::load::namespace_as_goal_message(
                RULE_BODY_GOAL,
                kb.qualified_name_of(*namespace),
            ),
            TypeError::SortGoalUnmet {
                sort,
                goal,
                bindings,
                reason,
                ..
            } => crate::kb::load::sort_goal_unmet_message(sort, goal, bindings, reason),
            TypeError::BottomExpr { .. } => {
                "bottom or post-elaboration expression in surface IR".to_string()
            }
            TypeError::UnclassifiedTypeValue { sort, .. } => format!(
                "the sort `{}` reached the typer as a plain reference: a sort written in a \
                 value position is a type value, recorded where it is written (proposal 055 \
                 §1), and the producer of this occurrence did not record it",
                kb.qualified_name_of(*sort)
            ),
            TypeError::DotDispatchNoMatch {
                member,
                receiver_sort,
                receiver_param,
                untyped_in_clause,
                ..
            } => {
                let m = kb.local_name_of(*member);
                if let Some(receiver) = untyped_in_clause {
                    return crate::kb::load::dot_on_untyped_receiver_detail(receiver, m);
                }
                match (receiver_sort, receiver_param) {
                    (Some(s), _) => format!(
                        "no member '{}' on {}: dot dispatch found no operation '{}' declared on the receiver's sort",
                        m, kb.qualified_name_of(*s), m,
                    ),
                    // WI-1119 — a type PARAMETER receiver: name it, and say what does or
                    // does not constrain it. `<unresolved receiver>` was true and useless
                    // here — the parameter is written right there in the signature.
                    (None, Some(p)) => format!(
                        "no member '{}' on `{}`: {}",
                        m,
                        p.param,
                        constrained_param_repair(kb, &p.specs, m),
                    ),
                    (None, None) => format!(
                        "cannot dispatch `.{}`: the receiver's type is unresolved",
                        m,
                    ),
                }
            }
            TypeError::AmbiguousConstrainedParamMember {
                member,
                receiver,
                specs,
                ..
            } => {
                ambiguous_constrained_param_message(kb, kb.local_name_of(*member), receiver, specs)
            }
            TypeError::ForbiddenInternalField {
                entity,
                field,
                from_scope,
                ..
            } => {
                // WI-977 — names the scope, as the `LoadError` rendering of this same
                // diagnostic does. "another scope" was honest prose here (this is a
                // sentence, not a name slot) but it told the author nothing they did
                // not already know, and the variant now carries the scope.
                format!(
                    "'{}' is an internal field of {} and cannot be projected from scope '{}'",
                    kb.local_name_of(*field),
                    kb.qualified_name_of(*entity),
                    kb.scope_display_name(*from_scope),
                )
            }
            TypeError::ForbiddenInternalMember {
                member, from_scope, ..
            } => {
                let (declared_in, name) = internal_member_address(kb, *member);
                format!(
                    "'{}' is internal to '{}' and cannot be referenced from scope '{}'",
                    name,
                    declared_in,
                    kb.scope_display_name(*from_scope),
                )
            }
            TypeError::ForbiddenInternalPath {
                hidden, from_scope, ..
            } => {
                let (declared_in, _) = internal_member_address(kb, *hidden);
                format!(
                    "'{}' is internal to '{}' and cannot be referenced from scope '{}'",
                    kb.qualified_name_of(*hidden),
                    declared_in,
                    kb.scope_display_name(*from_scope),
                )
            }
            // WI-757: rendered by the channel's own owner (`eval::macro_rejection_message`),
            // shared with the eval `Display` and both `LoadError` renderings.
            TypeError::MacroRejected {
                macro_name, detail, ..
            } => crate::eval::macro_rejection_message(
                Some(kb.qualified_name_of(*macro_name)),
                detail,
            ),
            TypeError::Multiple { errors } => {
                let parts: Vec<String> = errors.iter().map(|e| e.format(kb)).collect();
                parts.join("; ")
            }
            TypeError::UnsatisfiedPrecondition {
                op,
                clause,
                kind: PreconditionFailure::AtCallSite,
                ..
            } => {
                format!(
                    "unsatisfied precondition `{}` for call to `{}`: the `requires` goal could not be proved at the call site (establish it with an enclosing `if`/`match` guard, a prior `ensures`, or a KB fact)",
                    format_precondition_clause(kb, clause),
                    kb.qualified_name_of(*op),
                )
            }
            TypeError::UnsatisfiedPrecondition {
                op,
                clause,
                kind: PreconditionFailure::UndeclaredInWrapper { enclosing },
                ..
            } => {
                // NOT the call-site advice: none of a guard / a prior `ensures` / a KB
                // fact can establish a goal universally quantified over a variable the
                // enclosing operation's own CALLER picks. The one repair is to declare
                // it, so the message is the line to write and the operation to write it
                // on — both named, since the obligation came from a THIRD operation.
                let goal = format_precondition_clause(kb, clause);
                format!(
                    "undischarged precondition `{goal}` from the call to `{}`: it is universally quantified over a type variable `{}`'s signature binds, so it holds for every instantiation or for none — declare it on `{}` (`requires {goal}`) to pass the obligation to its callers",
                    kb.qualified_name_of(*op),
                    kb.qualified_name_of(*enclosing),
                    kb.qualified_name_of(*enclosing),
                )
            }
            TypeError::UnsatisfiedPrecondition {
                op,
                clause,
                kind: PreconditionFailure::UndischargeableWitness,
                ..
            } => {
                // NEITHER repair applies, and saying so is the whole point of this case
                // (WI-K88TN): the variable is an opaque witness opened from a callee's
                // return, so no `requires` can name it and no call can instantiate it.
                // Prescribing a declaration here returned the byte-identical error.
                format!(
                    "undischargeable precondition `{}` from the call to `{}`: it names a type variable no signature in scope binds — an opaque witness from a callee's return type — so no `requires` clause can name it and no call can decide it. Give the value a type whose parameter is known here, or take it as a parameter so the caller's own decides it",
                    format_precondition_clause(kb, clause),
                    kb.qualified_name_of(*op),
                )
            }
            TypeError::IllTypedComparison {
                op,
                part,
                comparison,
                cause,
                ..
            } => {
                let (expected, actual) = ill_typed_comparison_text(kb, comparison, cause);
                format!(
                    "type mismatch in {}.{}: expected {expected}, got {actual}",
                    kb.qualified_name_of(*op),
                    part.keyword()
                )
            }
            TypeError::Other {
                expected, actual, ..
            } => {
                format!("expected {}, got {}", expected, actual)
            }
        }
    }

    pub fn span(&self, _kb: &KnowledgeBase) -> Option<Span> {
        match self {
            TypeError::TypeMismatch { span, .. }
            | TypeError::UnresolvedName { span, .. }
            | TypeError::NamespaceHasNoValue { span, .. }
            | TypeError::DottedNameNamesNothing { span, .. }
            | TypeError::NoConstructor { span, .. }
            | TypeError::IncompleteConstruction { span, .. }
            | TypeError::UnknownApplyFunctor { span, .. }
            | TypeError::UndefinedDataFunctor { span, .. }
            | TypeError::RuleBodyEffect { span, .. }
            | TypeError::BareMemberCall { span, .. }
            | TypeError::UnreducedEquationFunctor { span, .. }
            | TypeError::DispatchNoMatch { span, .. }
            | TypeError::DispatchAmbiguous { span, .. }
            | TypeError::AmbiguousSpecOpDispatch { span, .. }
            | TypeError::UnfillableOperationRequirement { span, .. }
            | TypeError::NoProvisionAtCarriers { span, .. }
            | TypeError::ChangesSealedCode { span, .. }
            | TypeError::ChangesEarlierFactSelection { span, .. }
            | TypeError::TypeValueReadUnbacked { span, .. }
            | TypeError::TypeValueMemberReadUnbacked { span, .. }
            | TypeError::UnboundVariableRead { span, .. }
            | TypeError::SortParamWithoutCarrier { span, .. }
            | TypeError::AmbiguousConstrainedParamMember { span, .. }
            | TypeError::NoSuchTypeParam { span, .. }
            | TypeError::ExcessCallTypeArgs { span, .. }
            | TypeError::DuplicateCallTypeArg { span, .. }
            | TypeError::ReceiverBracketConflict { span, .. }
            | TypeError::TypeArgsOnNonOperation { span, .. }
            | TypeError::DotBracketUnread { span, .. }
            | TypeError::CallOfClauseDefinedOperation { span, .. }
            | TypeError::CallOfOperationWithoutBody { span, .. }
            | TypeError::SimpRewriteLimit { span, .. }
            | TypeError::CallOfUnselectableSpecOperation { span, .. }
            | TypeError::CarrierSuppliesNoMember { span, .. }
            | TypeError::DictionaryCannotAnswer { span, .. }
            | TypeError::CallNamesNoInstance { span, .. }
            | TypeError::ParameterNamedApart { span, .. }
            | TypeError::ConditionAtUnprovidedSpec { span, .. }
            | TypeError::AmbiguousRequirementKey { span, .. }
            | TypeError::SelectionValueNotASort { span, .. }
            | TypeError::SlotSelectionUnindexable { span, .. }
            | TypeError::ErasedRequirementSlot { span, .. }
            | TypeError::WitnessDoesNotProvide { span, .. }
            | TypeError::ConflictingSelection { span, .. }
            | TypeError::RequirementReadTie { span, .. }
            | TypeError::HandedProvidersTie { span, .. }
            | TypeError::UnnamedRequirementTie { span, .. }
            | TypeError::NamedRequirementNotAtCall { span, .. }
            | TypeError::UnnamedRequirementBesideTwo { span, .. }
            | TypeError::InvalidTypeArgument { span, .. }
            | TypeError::UnconstrainedTypeParam { span, .. }
            | TypeError::NoFiniteType { span, .. }
            | TypeError::UnconstrainedCitationParam { span, .. }
            | TypeError::UnfixedRelationColumn { span, .. }
            | TypeError::RuleNotChosen { span, .. }
            | TypeError::ColumnTypeNotDeclared { span, .. }
            | TypeError::UnfixedFactGoal { span, .. }
            | TypeError::MissingRequiresForSpecOp { span, .. }
            | TypeError::ProvisionConditionOutOfScope { span, .. }
            | TypeError::LicensedCallWithoutRoute { span, .. }
            | TypeError::UnsatisfiableRequirement { span, .. }
            | TypeError::NonBoolOpInGoalPosition { span, .. }
            | TypeError::ConstantInGoalPosition { span, .. }
            | TypeError::ConstInGoalPosition { span, .. }
            | TypeError::EquationSubjectInGoalPosition { span, .. }
            | TypeError::NamespaceAsGoal { span, .. }
            | TypeError::SortGoalUnmet { span, .. }
            | TypeError::DotDispatchNoMatch { span, .. }
            | TypeError::ForbiddenInternalField { span, .. }
            | TypeError::ForbiddenInternalMember { span, .. }
            | TypeError::ForbiddenInternalPath { span, .. }
            | TypeError::UnsatisfiedPrecondition { span, .. }
            | TypeError::IllTypedComparison { span, .. }
            | TypeError::MacroRejected { span, .. }
            | TypeError::BottomExpr { span }
            | TypeError::UnclassifiedTypeValue { span, .. } => *span,
            TypeError::Other { span, .. } => *span,
            TypeError::NoParentSort { .. } => None,
            TypeError::Multiple { errors } => errors.iter().find_map(|e| e.span(_kb)),
        }
    }

    /// Flatten a `Multiple` into its leaf errors; non-`Multiple` becomes
    /// a single-element vec. Lets the operation-body driver push each
    /// sibling failure as its own load error.
    pub fn flatten(self) -> Vec<TypeError> {
        match self {
            TypeError::Multiple { errors } => {
                let mut out = Vec::with_capacity(errors.len());
                for e in errors {
                    out.extend(e.flatten());
                }
                out
            }
            other => vec![other],
        }
    }

    /// Lossy conversion to LoadError for legacy callers (load.rs, CLI).
    /// Resolves spans, formats type terms via `type_display_name`.
    pub fn to_load_error(&self, kb: &KnowledgeBase) -> crate::kb::load::LoadError {
        use crate::kb::load::{LoadError, TypeMismatchOrigin};
        match self {
            TypeError::ChangesSealedCode { span, message } => LoadError::ChangesSealedCode {
                message: message.clone(),
                span: *span,
            },
            TypeError::ChangesEarlierFactSelection { span, message } => {
                LoadError::ChangesEarlierFactSelection {
                    message: message.clone(),
                    span: *span,
                }
            }
            TypeError::TypeMismatch {
                context,
                expected,
                actual,
                quoted,
                site,
                ..
            } => {
                // WI-795: rendered as a PAIR, not as two independent sides — two sides
                // that render alike are named as such. See [`render_mismatch_pair`].
                let (expected_type, actual_type) = render_mismatch_pair(kb, expected, actual);
                // WI-20260824-Q0093: …and the type value, or the expression as written, after
                // the type when that type is `Type` — `got Type (Cell[V = Int64])`, `got Type
                // (u)` (design 055 §8). Appended rather than folded into the pair renderer:
                // that renderer answers about the two TYPES, and this is the third thing.
                let actual_type = match quoted {
                    Some(d) => format!("{actual_type} ({d})"),
                    None => actual_type,
                };
                LoadError::TypeMismatch {
                    origin: Some(TypeMismatchOrigin {
                        error_kind: "TypeMismatch",
                        context_kind: context.kind_tag(),
                        site: *site,
                    }),
                    entity_name: context.entity_name(kb),
                    field_name: context.field_name(kb),
                    expected_type,
                    actual_type,
                    span: self.span(kb),
                }
            }
            TypeError::NoParentSort { name } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.local_name_of(*name).to_string(),
                field_name: "parent_sort".to_string(),
                expected_type: "parent sort".to_string(),
                actual_type: "none".to_string(),
                span: None,
            },
            TypeError::UnresolvedName { name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.local_name_of(*name).to_string(),
                field_name: "name".to_string(),
                expected_type: "resolved name".to_string(),
                actual_type: "unresolved".to_string(),
                span: self.span(kb),
            },
            TypeError::NamespaceHasNoValue { namespace, .. } => LoadError::NamespaceHasNoValue {
                namespace: kb.qualified_name_of(*namespace).to_string(),
                span: self.span(kb),
            },
            TypeError::DottedNameNamesNothing {
                path,
                prefix,
                missing,
                from_scope,
                ..
            } => LoadError::DottedNameNamesNothing {
                path: path.clone(),
                prefix: prefix.map(|(p, kind)| (kind, kb.qualified_name_of(p).to_string())),
                missing: missing.clone(),
                scope_name: kb.scope_display_name(*from_scope).to_string(),
                span: self.span(kb),
            },
            TypeError::NoConstructor { name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.local_name_of(*name).to_string(),
                field_name: "constructor".to_string(),
                expected_type: "known constructor".to_string(),
                actual_type: "unknown".to_string(),
                span: self.span(kb),
            },
            TypeError::IncompleteConstruction { ctor, missing, .. } => {
                LoadError::IncompleteConstruction {
                    ctor: kb.local_name_of(*ctor).to_string(),
                    missing: missing.iter().map(|f| kb.local_name_of(*f).to_string()).collect(),
                    span: self.span(kb),
                }
            }
            // WI-20260901-92VA4 — SAYS WHAT THE RULE BODY SAYS. The phrase "unknown
            // functor" is kept verbatim and in place: ~15 assertions match on it, and
            // `wi557::genuinely_unknown_bare_functor_stays_terse` uses it to separate this
            // from WI-565's `BareMemberCall` member hint. What is added around it is the
            // census and the repair, from the same two functions
            // `undefined_rule_body_goal_message` reads — so an author who writes
            // `field_access(q, q)` in an operation body and one who writes it as a
            // rule-body goal are told the same thing about the same name. Before 92VA4 the
            // operation body did not reach this at all for that spelling: the accessor
            // ladder rescued it (`kb/load.rs`, the `is_minted` gate).
            //
            // NOT MERGED INTO `UndefinedRuleBodyGoal`. That variant's sentence states a
            // consequence this position does not have ("the rule it is written in can
            // never fire"), and this one is a `TypeMismatch` carrying the `.apply` field
            // slot its readers key on.
            TypeError::UnknownApplyFunctor { name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.local_name_of(*name).to_string(),
                field_name: "apply".to_string(),
                expected_type: "known operation or arrow-typed variable".to_string(),
                actual_type: if kb.symbol_declares_nothing(*name) {
                    format!(
                        "unknown functor — {}. {}",
                        crate::kb::load::no_declaration_census(),
                        crate::kb::load::undefined_name_repair(kb.local_name_of(*name)),
                    )
                } else if let Some(advice) = name_applied_as_call(kb, *name) {
                    advice
                } else {
                    "unknown functor".to_string()
                },
                span: self.span(kb),
            },
            TypeError::UndefinedDataFunctor { name, .. } => LoadError::UndefinedRuleBodyTerm {
                functor: kb.qualified_name_of(*name).to_string(),
                span: self
                    .span(kb)
                    .unwrap_or_else(|| crate::span::Span::new(0, 0)),
            },
            TypeError::RuleBodyEffect {
                rule,
                call,
                handed,
                effect,
                site,
                ..
            } => LoadError::TypeMismatch {
                origin: Some(TypeMismatchOrigin {
                    error_kind: "RuleBodyEffect",
                    context_kind: "rule",
                    site: *site,
                }),
                entity_name: rule.map_or_else(|| "rule".to_string(), |r| kb.local_name_of(r).to_string()),
                field_name: RuleField::Body.name().to_string(),
                expected_type: if *handed {
                    "a function that performs no effect".to_string()
                } else {
                    "a call that performs no effect".to_string()
                },
                actual_type: rule_body_effect_message(kb, *call, *handed, effect),
                span: self.span(kb),
            },
            TypeError::BareMemberCall {
                member,
                owning_sorts,
                dot_dispatchable,
                ..
            } => LoadError::BareMemberCall {
                span: self.span(kb),
                member: kb.local_name_of(*member).to_string(),
                owning_sorts: owning_sorts
                    .iter()
                    .map(|s| kb.local_name_of(*s).to_string())
                    .collect(),
                dot_dispatchable: *dot_dispatchable,
            },
            TypeError::UnreducedEquationFunctor {
                functor, census, ..
            } => LoadError::UnreducedEquationFunctor {
                span: self.span(kb),
                functor: kb.qualified_name_of(*functor).to_string(),
                census: *census,
            },
            TypeError::DispatchNoMatch { op, unmet, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "dispatch".to_string(),
                expected_type: "matching impl for per-call bindings".to_string(),
                // WI-869: the unmet goal is APPENDED, never substituted — several
                // suites assert on the "no impl matches" text, and a conditional
                // provision's refusal is an addition to that story, not a different
                // one.
                actual_type: format!("no impl matches{}", render_unmet(unmet)),
                span: self.span(kb),
            },
            // WI-843: its OWN variant, not a `TypeMismatch` — nothing here is a
            // type mismatch (every candidate typed fine; the program just never
            // said which to run), and the "expected X, got Y" frame has no room
            // for the candidate list and the repair syntax that make a use-site
            // refusal actionable.
            TypeError::DispatchAmbiguous { op, tie, in_rule_own_term, .. } => {
                let (candidates, repair) = render_call_tie(kb, tie, *in_rule_own_term);
                LoadError::UnselectedInstance {
                    op: kb.qualified_name_of(*op).to_string(),
                    spec: kb.qualified_name_of(tie.spec).to_string(),
                    candidates,
                    repair,
                    span: self.span(kb),
                }
            }
            // WI-1012: its OWN variant for WI-843's reason one ticket over — the
            // "expected X, got Y" frame has no room for the candidate list, which is
            // the whole diagnostic (the author has to know which of three syntaxes to
            // delete). Spanned: the typer holds the call's span at the moment it
            // declines to pin.
            TypeError::AmbiguousSpecOpDispatch {
                op,
                carrier,
                candidates,
                repair,
                in_dictionary,
                ..
            } => LoadError::AmbiguousSpecOpDispatch {
                op: kb.qualified_name_of(*op).to_string(),
                carrier: kb.qualified_name_of(*carrier).to_string(),
                candidates: candidates.clone(),
                repair: *repair,
                in_dictionary: in_dictionary.clone(),
                span: self.span(kb),
            },
            TypeError::NoSuchTypeParam { op, name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: "declared type-param name".to_string(),
                actual_type: format!(
                    "unknown type-param '{}'{}",
                    kb.local_name_of(*name),
                    members_no_bracket_names(kb, *op, Some(*name)),
                ),
                span: self.span(kb),
            },
            TypeError::ExcessCallTypeArgs {
                op, given, free, ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: format!("at most {free} positional type argument(s)"),
                actual_type: format!(
                    "{given} — the callee is over-applied{}",
                    members_no_bracket_names(kb, *op, None),
                ),
                span: self.span(kb),
            },
            TypeError::DuplicateCallTypeArg { op, name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: "each type parameter bound at most once".to_string(),
                actual_type: format!(
                    "type-param '{}' bound twice in one bracket",
                    kb.local_name_of(*name),
                ),
                span: self.span(kb),
            },
            TypeError::ReceiverBracketConflict {
                op,
                param,
                receiver,
                callee,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_args".to_string(),
                expected_type: format!(
                    "the receiver's {} = {}",
                    kb.local_name_of(*param),
                    type_display_name_value(kb, receiver),
                ),
                actual_type: format!(
                    "the callee bracket's {} = {}",
                    kb.local_name_of(*param),
                    type_display_name_value(kb, callee),
                ),
                span: self.span(kb),
            },
            TypeError::DotBracketUnread { .. } => LoadError::InvalidTypeArgument {
                detail: self.format(kb),
                span: self.span(kb),
            },
            TypeError::TypeArgsOnNonOperation { callee, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*callee).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: "an operation, which declares the type parameters a \
                                call-site `[…]` bracket binds"
                    .to_string(),
                actual_type: "a callee with no type-parameter list (a function value, \
                              an applied rule, a constructor)"
                    .to_string(),
                span: self.span(kb),
            },
            // The operation may run; it is the rewriting of the call that does not stop.
            TypeError::SimpRewriteLimit { op, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "call".to_string(),
                expected_type: "a call whose `@[simp]` rewriting ends".to_string(),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // One string for both faces, as the selection refusals below have it: the
            // message carries the whole repair.
            TypeError::CallOfClauseDefinedOperation { op, .. }
            | TypeError::CallOfOperationWithoutBody { op, .. }
            | TypeError::CallOfUnselectableSpecOperation { op, .. }
            | TypeError::CarrierSuppliesNoMember { op, .. }
            | TypeError::DictionaryCannotAnswer { op, .. }
            | TypeError::CallNamesNoInstance { op, .. }
            | TypeError::ParameterNamedApart { op, .. }
            | TypeError::ConditionAtUnprovidedSpec { op, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "call".to_string(),
                expected_type: "an operation a call can run".to_string(),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // WI-841 — the four selection refusals. Each renders through `format`, so
            // the load-facing text and the typer-facing text are ONE string: these
            // messages carry the whole explanation (which slots, which witness, which
            // spec), and a second hand-written summary here could only drift from it.
            TypeError::AmbiguousRequirementKey { op, name, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: format!(
                    "'{}' to name ONE requirement slot",
                    kb.local_name_of(*name),
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // `selection`, not `type_arg`, for the reason given at
            // [`TypeError::WitnessDoesNotProvide`] above — WI-20260911-6B67S gave this
            // refusal the same two channels.
            TypeError::SelectionValueNotASort { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "selection".to_string(),
                expected_type: format!("a witness sort for {}", kb.qualified_name_of(*spec),),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::SlotSelectionUnindexable {
                op, owner, binder, ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: format!(
                    "a locatable requirement slot `{}` on {}",
                    kb.local_name_of(*binder),
                    kb.qualified_name_of(*owner),
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::ErasedRequirementSlot {
                op, binder, spec, ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requires".to_string(),
                expected_type: format!(
                    "a supplied `{}: {}` slot (write it in the type, or declare it)",
                    kb.local_name_of(*binder),
                    kb.qualified_name_of(*spec),
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // WI-20260911-6B67S: `selection`, not `type_arg` — the SAME rule WI-844 states
            // three arms down for `ConflictingSelection`, and for the same reason. Once
            // `selections_from_slot_bindings` runs check 1, this refusal is reached by a
            // selection carried in an ARGUMENT'S TYPE as well as by a written bracket, so
            // `type_arg` named where it was written and got it wrong: MEASURED,
            // `type mismatch in …SortedSet.toList.type_arg` on a program with no type arg
            // anywhere. The field names WHAT is wrong.
            TypeError::WitnessDoesNotProvide { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "selection".to_string(),
                expected_type: format!("a provider of {}", kb.qualified_name_of(*spec)),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // WI-20260911-TX0G6: `selection`, the rule the two arms above follow. The
            // receiver spelling reaches this refusal too, and its three refusals of one
            // written selection should name one field.
            // WI-844: `selection`, not `type_arg` — a conflicting pair can be written
            // in a bracket, carried in an argument's TYPE, or one of each, so the field
            // names what is wrong rather than where it was written.
            // WI-20261013-50ZMN: `requirement` — what is wrong is which requirement of
            // the enclosing declaration the call reads, however the call spelled it.
            TypeError::UnnamedRequirementTie { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requirement".to_string(),
                expected_type: format!(
                    "the requirement of {} this call reads, as its bracket writes it",
                    kb.qualified_name_of(*spec)
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::HandedProvidersTie { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "provider".to_string(),
                expected_type: format!(
                    "one provider of {} the call is handed, or one its bracket names",
                    kb.qualified_name_of(*spec)
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::RequirementReadTie { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requirement".to_string(),
                expected_type: format!(
                    "the requirement of {} this call reads, by its name",
                    kb.qualified_name_of(*spec)
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::UnnamedRequirementBesideTwo { owner, .. } => {
                unnamed_requirement_line_error(
                    kb.qualified_name_of(*owner),
                    self.format(kb),
                    self.span(kb),
                )
            }
            TypeError::NamedRequirementNotAtCall { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requirement".to_string(),
                expected_type: format!(
                    "a requirement of {} at this call's type",
                    kb.qualified_name_of(*spec)
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::ConflictingSelection { op, spec, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "selection".to_string(),
                expected_type: format!(
                    "one provider for a requirement of {}",
                    kb.qualified_name_of(*spec)
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // WI-709: the SAME `LoadError` the type position raises — one written type,
            // one diagnostic, wherever it appears.
            TypeError::InvalidTypeArgument { sort, problem, .. } => {
                LoadError::InvalidTypeArgument {
                    detail: problem.describe(kb, *sort),
                    span: self.span(kb),
                }
            }
            TypeError::NoFiniteType {
                context,
                var,
                holds,
                site,
                ..
            } => {
                let (expected_type, actual_type) = no_finite_type_text(kb, var, holds);
                LoadError::TypeMismatch {
                    origin: Some(TypeMismatchOrigin {
                        error_kind: "NoFiniteType",
                        context_kind: context.kind_tag(),
                        site: *site,
                    }),
                    entity_name: context.entity_name(kb),
                    field_name: context.field_name(kb),
                    expected_type,
                    actual_type,
                    span: self.span(kb),
                }
            }
            TypeError::UnconstrainedTypeParam { op, type_param, .. } => {
                let (param, advice) = unconstrained_type_param_text(kb, *op, *type_param);
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*op).to_string(),
                    field_name: "type_arg".to_string(),
                    expected_type: format!("a type for '{param}'"),
                    actual_type: format!("unconstrained — {advice}"),
                    span: self.span(kb),
                }
            }
            TypeError::UnfixedRelationColumn {
                span,
                relation,
                column,
                ty,
                slot,
                parameter,
                cited_at,
            } => LoadError::UnfixedRelationColumn {
                message: unfixed_relation_column_message(
                    kb,
                    *relation,
                    *column,
                    ty,
                    slot.as_deref(),
                    *parameter,
                    *cited_at,
                ),
                span: *span,
            },
            TypeError::RuleNotChosen {
                span,
                relation,
                column,
                why,
                written,
            } => LoadError::RuleNotChosen {
                message: rule_not_chosen_message(kb, *relation, *column, why, written),
                span: *span,
            },
            TypeError::ColumnTypeNotDeclared { span, spec, member, column, written } => {
                LoadError::UnfixedRelationColumn {
                    message: column_type_not_declared_message(kb, *spec, *member, *column, written),
                    span: *span,
                }
            }
            TypeError::UnfixedFactGoal {
                span,
                relation,
                sort,
                param,
                ty,
                slot,
            } => LoadError::UnfixedRelationColumn {
                message: unfixed_fact_goal_message(kb, *relation, *sort, *param, ty, slot.as_deref()),
                span: *span,
            },
            TypeError::UnconstrainedCitationParam {
                relation,
                sort,
                type_param,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*relation).to_string(),
                field_name: "type_arg".to_string(),
                expected_type: format!("a type for '{}'", kb.local_name_of(*type_param)),
                actual_type: citation_param_message(kb, *relation, *sort, *type_param),
                span: self.span(kb),
            },
            TypeError::MissingRequiresForSpecOp {
                spec_op_sym,
                spec_sort_sym,
                abstract_params,
                site,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*spec_op_sym);
                let spec_short = short_name_of(kb.qualified_name_of(*spec_sort_sym));
                let clause = missing_requires_clause(kb, *spec_sort_sym, abstract_params);
                let suggestion = format!(
                    "missing {}{}",
                    missing_requires_place(kb, &clause, *spec_sort_sym, *spec_op_sym, *site),
                    structural_equality_hint(kb, *spec_op_sym),
                );
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: op_qn.to_string(),
                    field_name: "requires".to_string(),
                    expected_type: format!(
                        "`requires {}[…]` covering abstract type parameter",
                        spec_short
                    ),
                    actual_type: suggestion,
                    span: self.span(kb),
                }
            }
            TypeError::LicensedCallWithoutRoute {
                spec_op_sym,
                spec_sort_sym,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*spec_op_sym).to_string(),
                field_name: "requires".to_string(),
                expected_type: format!(
                    "a slot of the body's frame answering `{}` at this call's types",
                    short_name_of(kb.qualified_name_of(*spec_sort_sym)),
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            TypeError::ProvisionConditionOutOfScope {
                op, spec_sort_sym, ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requires".to_string(),
                expected_type: format!(
                    "`{}` evidence in scope for this body",
                    short_name_of(kb.qualified_name_of(*spec_sort_sym)),
                ),
                actual_type: self.format(kb),
                span: self.span(kb),
            },
            // The operation is the entity and the parameter that looks like the carrier
            // the field: that is the declaration to change.
            TypeError::SortParamWithoutCarrier {
                op,
                sort,
                sort_param,
                param,
                nested,
                through,
                defaulted,
                ..
            } => {
                let (expected_type, actual_type) = sort_param_without_carrier_detail(
                    kb,
                    *sort,
                    *sort_param,
                    *param,
                    *nested,
                    *through,
                    *defaulted,
                );
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*op).to_string(),
                    field_name: kb.local_name_of(*param).to_string(),
                    expected_type,
                    actual_type,
                    span: self.span(kb),
                }
            }
            // WI-20260919-N31XX — the operation is the entity (it is the signature that
            // must change) and `requires` the field, as the sibling above has it.
            TypeError::TypeValueReadUnbacked { param, op, .. } => {
                let p = type_param_display_name(kb, *param);
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*op).to_string(),
                    field_name: "requires".to_string(),
                    expected_type: format!("`requires anthill.reflect.TypeValue[T = {p}]`"),
                    actual_type: format!(
                        "`{p}` is read as a VALUE and nothing in scope requires \
                         `TypeValue[T = {p}]`, so the signature promises nothing about \
                         whether this operation inspects `{p}` (proposal 065). Add the \
                         clause, or use `{p}` only in type position"
                    ),
                    span: self.span(kb),
                }
            }
            TypeError::TypeValueMemberReadUnbacked {
                read,
                place: place @ (MemberReadPlace::FieldPath | MemberReadPlace::Local),
                op,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "body".to_string(),
                expected_type: "a type member read as a value off a parameter, `x.T`, under \
                                `requires anthill.reflect.TypeValue[T = x.T]`"
                    .to_string(),
                actual_type: unwritable_member_read(read, *place),
                span: self.span(kb),
            },
            TypeError::TypeValueMemberReadUnbacked {
                read,
                place: MemberReadPlace::Parameter,
                op,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requires".to_string(),
                expected_type: format!("`requires anthill.reflect.TypeValue[T = {read}]`"),
                actual_type: format!(
                    "`{read}` is read as a VALUE and no clause of the signature requires \
                     `TypeValue[T = {read}]`, so it promises nothing about whether this \
                     operation inspects `{read}` (proposal 065). Add the clause, or use \
                     `{read}` only in type position"
                ),
                span: self.span(kb),
            },
            // The body that reads it is the entity's field: the operation's body, a
            // parameter's default, a const's value.
            TypeError::UnboundVariableRead {
                var, owner, param, ..
            } => {
                let (expected_type, actual_type) = unbound_variable_detail(kb, *var, *owner, *param);
                let field_name = match param {
                    Some(p) => kb.local_name_of(*p).to_string(),
                    None if kb.has_kind(*owner, crate::intern::SymbolKind::Const) => "value".to_string(),
                    None => "body".to_string(),
                };
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*owner).to_string(),
                    field_name,
                    expected_type,
                    actual_type,
                    span: self.span(kb),
                }
            }
            TypeError::UnfillableOperationRequirement {
                callee_op,
                spec_sort_sym,
                carrier_sym,
                ..
            } => {
                let spec_qn = kb.qualified_name_of(*spec_sort_sym);
                let carrier_qn = kb.qualified_name_of(*carrier_sym);
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*callee_op).to_string(),
                    field_name: "requires".to_string(),
                    expected_type: format!(
                        "a `{spec_qn}` this clause can supply for carrier `{carrier_qn}`"
                    ),
                    actual_type: format!(
                        "`{carrier_qn}` provides no `{spec_qn}`, and this clause declares \
                         no `{}` requirement of its own — so no call here can discharge it. \
                         Add a `provides {}[…]` for `{carrier_qn}` (or a witness sort that \
                         provides it), or take the obligation on in this clause with the rule \
                         head's introducer and a guard",
                        short_name_of(spec_qn),
                        short_name_of(spec_qn),
                    ),
                    span: self.span(kb),
                }
            }
            TypeError::NoProvisionAtCarriers {
                callee_op,
                spec_sort_sym,
                bindings,
                body,
                declares,
                ..
            } => {
                let spec_qn = kb.qualified_name_of(*spec_sort_sym);
                let short = short_name_of(spec_qn);
                let at = carrier_bindings_text(kb, bindings);
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*callee_op).to_string(),
                    field_name: "requires".to_string(),
                    expected_type: format!("a `{spec_qn}` provision binding `{at}`"),
                    actual_type: format!(
                        "no provision of `{spec_qn}` binds `{at}`, and {} — so no call here can \
                         discharge it. Add a `provides {short}[{at}]` (on a sort, or a witness \
                         sort){}",
                        body.own_requirement(short, *declares),
                        body.take_it_on_or_cover(short, *declares),
                    ),
                    span: self.span(kb),
                }
            }
            TypeError::UnsatisfiableRequirement {
                op,
                callee_sort,
                usage,
                refusal,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*op).to_string(),
                field_name: "requires".to_string(),
                expected_type: format!("a requirement suppliable at this {}", usage.site()),
                actual_type: refusal.render(kb, *op, *callee_sort, *usage),
                span: self.span(kb),
            },
            TypeError::NonBoolOpInGoalPosition {
                op_sym,
                return_sort,
                ..
            } => {
                let op_qn = kb.qualified_name_of(*op_sym).to_string();
                let ret = kb.qualified_name_of(*return_sort).to_string();
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: op_qn,
                    field_name: "goal".to_string(),
                    expected_type:
                        "a Bool-returning operation (gated as `eq(op(…), true)`) or a relation"
                            .to_string(),
                    actual_type: format!(
                        "operation returning `{ret}` in rule-body goal position — no relational \
                         reading; write `result: ?r` for the call's result"
                    ),
                    span: self.span(kb),
                }
            }
            TypeError::ConstantInGoalPosition { literal, .. } => {
                LoadError::ConstantInGoalPosition {
                    literal: literal.clone(),
                    // WI-1034's convention: the span is the GOAL's own text, which is
                    // where the author must look. A constant carries no functor to name
                    // a citing rule by, so the location is the whole diagnostic's anchor.
                    span: self.span(kb).unwrap_or_default(),
                }
            }
            TypeError::ConstInGoalPosition { name, problem, .. } => LoadError::ConstInGoalPosition {
                name: kb.qualified_name_of(*name).to_string(),
                problem: problem.clone(),
                // WI-1034's convention, as the literal sibling above: the goal's own text.
                span: self.span(kb).unwrap_or_default(),
            },
            TypeError::EquationSubjectInGoalPosition { functor, .. } => {
                LoadError::EquationSubjectInGoalPosition {
                    functor: kb.qualified_name_of(*functor).to_string(),
                    // WI-1034's convention, as the neighbour above: the span is the
                    // GOAL's own text — the citation, not the equation it names.
                    span: self.span(kb).unwrap_or_default(),
                }
            }
            TypeError::NamespaceAsGoal { namespace, .. } => LoadError::NamespaceAsGoal {
                position: RULE_BODY_GOAL,
                namespace: kb.qualified_name_of(*namespace).to_string(),
                span: self.span(kb).unwrap_or_default(),
            },
            TypeError::SortGoalUnmet {
                span,
                sort,
                goal,
                bindings,
                reason,
            } => LoadError::SortGoalUnmet {
                sort: sort.clone(),
                goal: goal.clone(),
                bindings: bindings.clone(),
                reason: reason.clone(),
                span: *span,
            },
            TypeError::BottomExpr { .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: "<bottom>".to_string(),
                field_name: "expr".to_string(),
                expected_type: "surface expression".to_string(),
                actual_type: "bottom / post-elaboration form".to_string(),
                span: self.span(kb),
            },
            // A DEFECT OF THE WALK THAT BUILT THE NODE, carried as `TypeMismatch` as the
            // typer's other invariant (`BottomExpr`) is: it is the variant that keeps the
            // span, which `LoadError::Other` does not. The `actual` says whose defect it is,
            // so the line cannot be read as the program's own mismatch.
            TypeError::UnclassifiedTypeValue { sort, .. } => LoadError::TypeMismatch {
                origin: None,
                entity_name: kb.qualified_name_of(*sort).to_string(),
                field_name: "reference".to_string(),
                expected_type: "a type value recorded where the sort is written (proposal 055 §1)"
                    .to_string(),
                actual_type: "a plain reference to the sort — a defect in the walk that built \
                              this occurrence, not an error in the program"
                    .to_string(),
                span: self.span(kb),
            },
            TypeError::DotDispatchNoMatch {
                member,
                untyped_in_clause: Some(receiver),
                ..
            } => LoadError::DotOnUntypedReceiver {
                receiver: receiver.clone(),
                member: kb.local_name_of(*member).to_string(),
                span: self.span(kb),
            },
            TypeError::DotDispatchNoMatch {
                member,
                receiver_sort,
                receiver_param,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: match (receiver_sort, receiver_param) {
                    (Some(s), _) => kb.qualified_name_of(*s).to_string(),
                    // WI-1119 — the parameter as written, not `<unresolved receiver>`.
                    (None, Some(p)) => p.param.clone(),
                    (None, None) => "<unresolved receiver>".to_string(),
                },
                field_name: kb.local_name_of(*member).to_string(),
                expected_type: match receiver_param {
                    // WI-1119 — what the author must supply differs by receiver: a sort
                    // needs the member declared ON it, a constrained parameter needs a
                    // constraining SPEC to declare it.
                    Some(_) => "operation declared by a spec constraining the receiver's \
                                type parameter"
                        .to_string(),
                    None => "operation declared on the receiver's sort".to_string(),
                },
                actual_type: match receiver_param {
                    Some(p) => format!(
                        "no such member (dot dispatch) — {}",
                        constrained_param_repair(kb, &p.specs, kb.local_name_of(*member)),
                    ),
                    None => "no such member (dot dispatch)".to_string(),
                },
                span: self.span(kb),
            },
            // WI-1119 — its OWN variant for the reason `AmbiguousSpecOpDispatch` is one:
            // the candidate list IS the diagnostic, and the "expected X, got Y" frame has
            // no room for it. Rendered through the shared body so the `format` face and
            // this one cannot drift.
            TypeError::AmbiguousConstrainedParamMember {
                member,
                receiver,
                specs,
                ..
            } => LoadError::TypeMismatch {
                origin: None,
                entity_name: receiver.clone(),
                field_name: kb.local_name_of(*member).to_string(),
                expected_type: "one spec constraining the receiver's type parameter to \
                                declare this member"
                    .to_string(),
                actual_type: ambiguous_constrained_param_message(
                    kb,
                    kb.local_name_of(*member),
                    receiver,
                    specs,
                ),
                span: self.span(kb),
            },
            TypeError::ForbiddenInternalField {
                entity,
                field,
                from_scope,
                ..
            } => {
                let declared_in = {
                    let q = kb.qualified_name_of(*entity);
                    q.rsplit_once('.')
                        .map(|(p, _)| p.to_string())
                        .unwrap_or_else(|| q.to_string())
                };
                LoadError::ForbiddenInternalAccess {
                    name: kb.local_name_of(*field).to_string(),
                    declared_in,
                    // WI-977 — the scope the projection was written in. Was the
                    // literal `"another scope"`, which the renderer wrapped as
                    // `from scope 'another scope'`: a `scope_name` slot filled with
                    // prose, reading as a scope so named. The variant carries the
                    // real one now, so this is the same answer as every other site.
                    scope_name: kb.scope_display_name(*from_scope).to_string(),
                    span: self.span(kb).unwrap_or_default(),
                }
            }
            TypeError::ForbiddenInternalMember {
                member, from_scope, ..
            } => {
                let (declared_in, name) = internal_member_address(kb, *member);
                LoadError::ForbiddenInternalAccess {
                    name: name.to_string(),
                    declared_in: declared_in.to_string(),
                    scope_name: kb.scope_display_name(*from_scope).to_string(),
                    span: self.span(kb).unwrap_or_default(),
                }
            }
            TypeError::ForbiddenInternalPath {
                hidden, from_scope, ..
            } => {
                let (declared_in, _) = internal_member_address(kb, *hidden);
                LoadError::ForbiddenInternalAccess {
                    name: kb.qualified_name_of(*hidden).to_string(),
                    declared_in: declared_in.to_string(),
                    scope_name: kb.scope_display_name(*from_scope).to_string(),
                    span: self.span(kb).unwrap_or_default(),
                }
            }
            // WI-757: SPANNED and its own variant, for the reason WI-819 gave —
            // it is user-reachable, and an unspanned diagnostic renders with no
            // `line:col` at all.
            TypeError::MacroRejected {
                macro_name, detail, ..
            } => LoadError::MacroRejected {
                macro_name: kb.qualified_name_of(*macro_name).to_string(),
                detail: detail.clone(),
                span: self.span(kb).unwrap_or_default(),
            },
            TypeError::Multiple { errors } => {
                // Lossy: keep the first error's structured form so legacy
                // single-error consumers see something. Callers that care
                // about all errors call `flatten()` and convert per-element.
                if let Some(first) = errors.first() {
                    first.to_load_error(kb)
                } else {
                    LoadError::TypeMismatch {
                        origin: None,
                        entity_name: "<empty>".to_string(),
                        field_name: "".to_string(),
                        expected_type: String::new(),
                        actual_type: String::new(),
                        span: None,
                    }
                }
            }
            TypeError::IllTypedComparison {
                op,
                part,
                comparison,
                cause,
                ..
            } => {
                let (expected_type, actual_type) = ill_typed_comparison_text(kb, comparison, cause);
                LoadError::TypeMismatch {
                    origin: None,
                    entity_name: kb.qualified_name_of(*op).to_string(),
                    field_name: part.keyword().to_string(),
                    expected_type,
                    actual_type,
                    span: self.span(kb),
                }
            }
            TypeError::UnsatisfiedPrecondition {
                op, clause, kind, ..
            } => LoadError::TypeMismatch {
                origin: None,
                // WI-K88TN — THE DECLARATION THE AUTHOR MUST EDIT, which for the wrapper
                // case is not the callee. `<entity>.<field>` heads the message, and
                // naming `send.requires` there says "send's contract is wrong" when
                // send's contract is fine and `relay`'s is missing; the span already
                // points inside `relay`'s body, so the two now agree. The other two
                // cases keep the callee: an unsatisfied obligation IS the callee's
                // `requires`, and for an opaque witness there is no declaration to name.
                entity_name: match kind {
                    PreconditionFailure::UndeclaredInWrapper { enclosing } => {
                        kb.qualified_name_of(*enclosing).to_string()
                    }
                    _ => kb.qualified_name_of(*op).to_string(),
                },
                field_name: "requires".to_string(),
                expected_type: match kind {
                    PreconditionFailure::AtCallSite => format!(
                        "precondition `{}` provable at the call site",
                        format_precondition_clause(kb, clause)
                    ),
                    // WI-K88TN: says what is WANTED, and the want is a declaration —
                    // "provable at the call site" would send the author to a line whose
                    // repair does not exist.
                    PreconditionFailure::UndeclaredInWrapper { .. } => format!(
                        "precondition `{}` declared here or provable for every instantiation",
                        format_precondition_clause(kb, clause)
                    ),
                    PreconditionFailure::UndischargeableWitness => format!(
                        "precondition `{}` over a type variable some signature in scope binds",
                        format_precondition_clause(kb, clause)
                    ),
                },
                actual_type: match kind {
                    PreconditionFailure::AtCallSite => "unsatisfied precondition".to_string(),
                    PreconditionFailure::UndeclaredInWrapper { .. } => {
                        "undischarged precondition over a universally quantified type variable"
                            .to_string()
                    }
                    PreconditionFailure::UndischargeableWitness => {
                        "undischargeable precondition over an opaque witness from a callee's return"
                            .to_string()
                    }
                },
                span: self.span(kb),
            },
            TypeError::Other {
                context,
                expected,
                actual,
                site,
                ..
            } => LoadError::TypeMismatch {
                origin: Some(TypeMismatchOrigin {
                    error_kind: "Other",
                    context_kind: context.kind_tag(),
                    site: *site,
                }),
                entity_name: context.entity_name(kb),
                field_name: context.field_name(kb),
                expected_type: expected.clone(),
                actual_type: actual.clone(),
                span: self.span(kb),
            },
        }
    }
}

/// WI-20261006-XQGEW — the tail a bracket refusal owes where the operation has parameters
/// no call's bracket names — the member sugar's, and (WI-20260911-VNQTR) the variables its
/// signature writes: for a KEY, those it reads as (`[E = …]` over a signature naming
/// `Tagger.E`, `[c = …]` over one writing `?c`); for a positional left over, all of them.
/// Empty where the operation has none such, which is every bracket refusal there was before.
///
/// Said because the key and the count are what an author writes who takes such a parameter
/// for one of the bracket's — the reading the list gave until its name was its own — and
/// "unknown type-param 'E'" beside a signature that says `Tagger.E` explains nothing.
fn members_no_bracket_names(kb: &KnowledgeBase, op: Symbol, key: Option<Symbol>) -> String {
    let Some(info) = crate::kb::op_info::lookup_operation_info(kb, op) else {
        return String::new();
    };
    let named: Vec<(String, bool)> = info
        .type_params
        .iter()
        .filter_map(|(name, _)| {
            let (spelling, member) = match kb.minted_param(*name)? {
                MintedParam::Member { .. } => (member_param_spelling(kb, *name)?, true),
                MintedParam::Inline => (type_param_display_name(kb, *name), false),
                // A rule's slot and spelling, and a refused annotation's stand-in, are no
                // operation's parameter.
                MintedParam::UnwrittenSlot { .. }
                | MintedParam::PatternSlot
                | MintedParam::RuleSlot { .. }
                | MintedParam::RuleOpen
                | MintedParam::RuleSpelled
                | MintedParam::Refused => return None,
            };
            // A key reads as one by its own name (`[E = …]`, `[c = …]`) or by its whole
            // spelling (`[Tagger.E = …]`), which is what the signature says.
            key.is_none_or(|key| {
                let key = kb.local_name_of(key);
                key == kb.local_name_of(*name) || key == spelling
            })
            .then_some((spelling, member))
        })
        .collect();
    let spelled = |named: &[(String, bool)]| {
        named
            .iter()
            .map(|(s, _)| format!("`{s}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match named.as_slice() {
        [] => String::new(),
        [(one, true)] => format!(" — `{one}` is a member's parameter, which no bracket names"),
        [(one, false)] => {
            format!(" — `{one}` is a variable the signature writes, which no bracket names")
        }
        several if several.iter().all(|(_, member)| *member) => format!(
            " — {} are members' parameters, which no bracket names",
            spelled(several)
        ),
        several => format!(
            " — {} are parameters the signature writes as members or as variables, which no \
             bracket names",
            spelled(several)
        ),
    }
}

/// What [`TypeError::NoFiniteType`] says it expected and got, for both of its renderings:
/// `a finite type` and `?A = List[T = List[T = ?A]]`.
fn no_finite_type_text(kb: &KnowledgeBase, var: &Value, holds: &Value) -> (String, String) {
    (
        "a finite type".to_string(),
        format!(
            "{} = {}, a type inside itself",
            type_display_name_value(kb, var),
            type_display_name_value(kb, holds),
        ),
    )
}

/// What [`TypeError::UnconstrainedTypeParam`] names the parameter and advises, for both of
/// its renderings: `(parameter, advice)`.
///
/// A parameter the operation writes in its bracket is pinned by writing it at the call.
/// One the member sugar minted for `Spec.Member` (WI-20261006-XQGEW) has no name a bracket
/// could write, so the advice that fits the first names a key that is refused for the
/// second. What fixes it at a call is the provision of the spec at a carrier the call
/// passes, an argument typed by it, or the type its result is expected at — and NOT a
/// selected provider: MEASURED, `eo[X = W](1)` over `eo(n: Int64) effects {X.E}` and
/// `eo2[X = AnyX[El = Int64]](1, opaque(v: 3))` over a witness that leaves `E` to its own
/// `El` both stay unconstrained.
///
/// THE MESSAGE CLAIMS NO MORE THAN THAT THIS CALL FIXED IT BY NONE OF THEM. It does not
/// say a provision is missing: a signature that names the member and no carrier has no
/// provision to read at all. Where none of the three can fix it the repair is the
/// declaration's, and is the one spelling that always works — the parameter written in the
/// operation's own bracket, which a call can bind.
fn unconstrained_type_param_text(
    kb: &KnowledgeBase,
    op: Symbol,
    type_param: Symbol,
) -> (String, String) {
    let param = type_param_display_name(kb, type_param);
    let op_short = short_name_of(kb.qualified_name_of(op));
    let advice = match kb.minted_param(type_param) {
        // A variable the signature writes inline has no bracket either (WI-20260911-VNQTR).
        Some(MintedParam::Inline) => format!(
            "no bracket names a variable the signature writes: at a call `{param}` is fixed by \
             an argument typed by it or by the type the result is expected at, and this call \
             fixes it by neither. Where neither can, write the parameter in `{op_short}`'s own \
             bracket, which a call can bind"
        ),
        // Nor has one the signature leaves out inside a parameter's type (proposal 077.1 §5).
        Some(MintedParam::UnwrittenSlot { slot }) => {
            let sort = kb
                .qualified_name_of(slot)
                .rsplit('.')
                .nth(1)
                .unwrap_or_default();
            format!(
                "a parameter of `{op_short}` leaves out `{sort}`'s `{}`: at a call an argument, or \
                 the type the result is expected at, gives its type, and this call has neither. \
                 Write the parameter in `{op_short}`'s own bracket, which a call can bind",
                short_name_of(kb.local_name_of(slot)),
            )
        }
        // A rule's slot and spelling, and a refused annotation's stand-in, are no operation's
        // parameter.
        None
        | Some(
            MintedParam::PatternSlot
            | MintedParam::RuleSlot { .. }
            | MintedParam::RuleOpen
            | MintedParam::RuleSpelled
            | MintedParam::Refused,
        ) => {
            format!("use `{op_short}[{param} = …](…)`")
        }
        Some(MintedParam::Member { head, .. }) => format!(
            "no bracket names a member's parameter: at a call `{param}` is fixed by the \
             provision of `{}` at a carrier the call passes, by an argument typed by it, or \
             by the type the result is expected at, and this call fixes it by none of them. \
             Where none can, write the parameter in `{op_short}`'s own bracket, which a call \
             can bind",
            kb.local_name_of(head),
        ),
    };
    (param, advice)
}

/// WI-20260911-5G28A S1 — the wording of [`TypeError::UnconstrainedCitationParam`], ONE
/// owner for both renderings (the type error's own message and the `LoadError` it becomes),
/// so the repair the two print cannot drift.
fn citation_param_message(
    kb: &KnowledgeBase,
    relation: Symbol,
    sort: Symbol,
    type_param: Symbol,
) -> String {
    let sort_short = short_name_of(kb.qualified_name_of(sort)).to_string();
    format!(
        "type parameter '{param}' of `{sort_qn}` is not determined at this citation of `{rel}` \
         — no bracket, argument or expected type fixes it; write it: `{sort_short}[{param} = …].{rel_short}`",
        param = kb.local_name_of(type_param),
        sort_qn = kb.qualified_name_of(sort),
        rel = kb.qualified_name_of(relation),
        rel_short = short_name_of(kb.qualified_name_of(relation)),
    )
}

/// Where a relation is cited, as [`TypeError::UnfixedRelationColumn`] names what fixes a type
/// there (060.1 §9 item 2): a rule body's or a query's goal, or an operation body's citation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CitedAt {
    /// A goal of a rule body, a query or a constraint.
    Goal,
    /// A citation in an operation's (or a `const`'s) body.
    Citation,
}

/// The wording of [`TypeError::UnfixedRelationColumn`], ONE text for the typer's rendering and
/// the load error's. Names the column, the type the citation leaves it at — with its rows, so an
/// open effect row shows — and what is open there (`slot`, [`open_slot_named`]), what at the
/// citation could have fixed it, and the repair.
fn unfixed_relation_column_message(
    kb: &KnowledgeBase,
    relation: Symbol,
    column: Symbol,
    ty: &Value,
    slot: Option<&str>,
    parameter: Option<Symbol>,
    cited_at: CitedAt,
) -> String {
    let rel = short_name_of(kb.qualified_name_of(relation));
    let fixers = match cited_at {
        CitedAt::Goal => "its arguments, its bracket, another goal of the clause",
        CitedAt::Citation => "its arguments, its bracket, the type it is expected at",
    };
    // 060.1 §9 item 2 — a type parameter the relation declares is fixed by the citation's
    // bracket, which is the repair to name.
    if let Some(parameter) = parameter {
        let param = short_name_of(kb.local_name_of(parameter));
        return format!(
            "the type of `{rel}`'s column `{col}` is left open at this {what}: it is `{ty}`, and \
             nothing fixes `{rel}`'s type parameter `{param}` — not {fixers}. A relation reads no \
             type off a value (proposal 060.1 §9): write it in the bracket, `{rel}[{param} = …](…)`",
            col = kb.local_name_of(column),
            what = match cited_at {
                CitedAt::Goal => "goal",
                CitedAt::Citation => "citation",
            },
            ty = type_display_with_rows(kb, ty),
        );
    }
    format!(
        "the type of `{rel}`'s column `{col}` is left open at this {what}: it is `{ty}`, and \
         nothing fixes {open} — not {fixers}. A relation reads no type off a value (proposal \
         060.1 §9): give the argument there a type, or write the column's type in `{rel}`'s head",
        col = kb.local_name_of(column),
        what = match cited_at {
            CitedAt::Goal => "goal",
            CitedAt::Citation => "citation",
        },
        ty = type_display_with_rows(kb, ty),
        open = slot.unwrap_or("it"),
    )
}

/// [`TypeError::ColumnTypeNotDeclared`]'s message, for the typer's rendering and the load error's.
fn column_type_not_declared_message(
    kb: &KnowledgeBase,
    spec: Symbol,
    member: Symbol,
    column: Symbol,
    written: &Value,
) -> String {
    let (spec, member, column) = (kb.local_name_of(spec), kb.local_name_of(member), kb.local_name_of(column));
    format!(
        "a rule `{member}` that answers the one of `{spec}` writes the type `{}` for its column `?{column}`, \
         and `{spec}` declares `{member}` with no type at that column. A goal on `{member}` reads the \
         declaration, so nothing would hold its value to the type. Write the column's type in the \
         declaration, or leave it out here",
        type_display_name_value(kb, written),
    )
}

/// [`TypeError::RuleNotChosen`]'s message, ONE text for the typer's rendering and the load
/// error's: the types the relation's rules write at the column, what the load knows of the
/// argument, and what to write.
fn rule_not_chosen_message(
    kb: &KnowledgeBase,
    relation: Symbol,
    column: Symbol,
    why: &WhyUnchosen,
    written: &[Option<Value>],
) -> String {
    let rel = short_name_of(kb.qualified_name_of(relation));
    let col = kb.local_name_of(column);
    // Two function types may differ in their effects alone, which the short spelling leaves out.
    let distinct = |show: fn(&KnowledgeBase, &Value) -> String| {
        let mut said: Vec<String> = Vec::new();
        for ty in written {
            let text = match ty {
                None => "no type".to_string(),
                Some(ty) if resolved_var(kb, ty).is_some() => "a type parameter".to_string(),
                Some(ty) => format!("`{}`", show(kb, ty)),
            };
            if !said.contains(&text) {
                said.push(text);
            }
        }
        said
    };
    let (short, full) = (distinct(type_display_name_value), distinct(type_display_with_rows));
    let one_spelling = |a: &Value, b: &Value| type_display_name_value(kb, a) == type_display_name_value(kb, b);
    let with_rows = short.len() < full.len()
        || matches!(why, WhyUnchosen::Wider { argument, column } if one_spelling(argument, column));
    let types = if with_rows { full } else { short };
    let show = |ty: &Value| if with_rows { type_display_with_rows(kb, ty) } else { type_display_name_value(kb, ty) };
    let types = types.join(" and ");
    let (known, repair) = match why {
        WhyUnchosen::NewVariable => (
            "the argument is a variable that no goal before this one has, so it has no one type".to_string(),
            "write a rule for each type, and in it a goal before this one that gives the variable that type",
        ),
        WhyUnchosen::NoType => (
            "nothing gives the argument one type".to_string(),
            "give the argument a type",
        ),
        WhyUnchosen::Wider { argument, column } => (
            format!(
                "the argument is a `{}`, and some of its values may be a `{}` and some not",
                show(argument),
                show(column),
            ),
            "write a rule for each type, or match the argument with a pattern in the body",
        ),
        WhyUnchosen::TypeParameter { argument, column } => (
            format!(
                "the argument is at `{}`, and only a caller of this rule says whether that is `{}`",
                show(argument),
                show(column),
            ),
            "write a rule for each type",
        ),
    };
    format!(
        "this goal does not say which rules of `{rel}` it calls: they write {types} at the column \
         `{col}`, and {known}. The rules of a goal are chosen when the program is loaded (proposal \
         060 §4): {repair}"
    )
}

/// [`TypeError::UnfixedFactGoal`]'s message: the goal's type as its clause leaves it, what of it
/// is open, and the repair, the receiver bracket.
fn unfixed_fact_goal_message(
    kb: &KnowledgeBase,
    relation: Symbol,
    sort: Symbol,
    param: Symbol,
    ty: &Value,
    slot: Option<&str>,
) -> String {
    let rel = short_name_of(kb.qualified_name_of(relation));
    let ty = type_display_with_rows(kb, ty);
    let open = slot.unwrap_or("it");
    let why = "A goal over facts selects them by their type (proposal 060.1 §9, §8.13), and reads \
               no type off a value";
    let sort = short_name_of(kb.qualified_name_of(sort));
    let param = short_name_of(kb.local_name_of(param));
    format!(
        "this goal over `{rel}`'s facts leaves its type open: it is at `{ty}`, and nothing \
         fixes {open} — not its arguments, its receiver bracket or another goal of the \
         clause. {why}: write the type in the receiver bracket, `{sort}[{param} = …].{rel}(…)`, \
         or give the argument a type"
    )
}

/// What of `ty` is open, as [`TypeError::UnfixedRelationColumn`]'s message names it: the slot
/// holding one of the variables `open` — the ones nothing fixed — or an unknown of the operation
/// typer's (a `TypeVar` placeholder), read breadth first, so the shallowest such slot and the
/// first of a level in its written order. A slot at the top is named alone (`its \`T\``), one
/// below by the sort whose slot it is (`its \`Wrap.T\`` in `List[T = Wrap[T = ?t]]`); an arrow
/// whose row holds one is `its effect row` (`the effect row at its \`List.T\`` below the top).
/// `None` where nothing of `ty` is told apart.
pub(super) fn open_slot_named(kb: &mut KnowledgeBase, ty: &Value, open: &[VarId]) -> Option<String> {
    let is_open = |kb: &mut KnowledgeBase, v: &Value| -> bool {
        resolved_var(kb, v).is_some_and(|x| open.iter().any(|o| o.raw() == x.raw()))
            || matches!(type_head(kb, v), TypeHead::TypeVar(_))
    };
    let row_open = |kb: &mut KnowledgeBase, row: &Value| -> bool {
        let mut vars: Vec<VarId> = Vec::new();
        crate::kb::node_occurrence::collect_value_type(kb, row, &mut vars, &mut HashSet::new());
        vars.iter().any(|x| open.iter().any(|o| o.raw() == x.raw()))
    };
    // Each type of a level, with the slot it stands at (`None` at the top).
    let mut level: Vec<(Value, Option<String>)> = vec![(ty.clone(), None)];
    while !level.is_empty() {
        let mut next: Vec<(Value, Option<String>)> = Vec::new();
        for (v, at) in level {
            if type_head_is_callable(kb, &v) {
                if let Some((params, result, row)) = arrow_parts(kb, &v) {
                    if row.as_ref().is_some_and(|r| row_open(kb, r)) {
                        return Some(match at {
                            None => "its effect row".to_string(),
                            Some(at) => format!("the effect row at its `{at}`"),
                        });
                    }
                    next.extend(params.into_iter().chain(std::iter::once(result)).map(|c| (c, at.clone())));
                    continue;
                }
            }
            let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, &v) else {
                continue;
            };
            for (key, arg) in &bindings {
                let slot = short_name_of(kb.local_name_of(*key)).to_owned();
                let name = match at {
                    None => slot,
                    Some(_) => format!("{}.{slot}", short_name_of(kb.qualified_name_of(base))),
                };
                if is_open(kb, arg) {
                    return Some(format!("its `{name}`"));
                }
                next.push((arg.clone(), Some(name)));
            }
        }
        level = next;
    }
    None
}

/// `A = Meters, B = anthill.prelude.Int64` — a [`TypeError::NoProvisionAtCarriers`]'s
/// carriers as the bracket a provision would write, each parameter by its short name.
fn carrier_bindings_text(kb: &KnowledgeBase, bindings: &[(Symbol, Symbol)]) -> String {
    bindings
        .iter()
        .map(|&(param, carrier)| {
            format!(
                "{} = {}",
                short_name_of(kb.qualified_name_of(param)),
                kb.qualified_name_of(carrier)
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// WI-20261013-50ZMN — what is wrong with a `requires` line that has no name and stands
/// beside two requirements of one sort at one type under two names. One wording for the
/// two places it is found: a sort's own lines, where the loader reads them
/// (`Loader::load_requires_decl`), and an operation's, where its frame is known
/// ([`TypeError::UnnamedRequirementBesideTwo`]).
pub(crate) fn unnamed_requirement_line_detail(spec: &str, first: &str, second: &str) -> String {
    format!(
        "`requires {spec}` with no name, beside the requirements `{first}` and `{second}` \
         — two of that sort at one type, each under a name of its own. A line with no name \
         states the requirement the line beside it names, and here that is either of two: \
         give the line a name of its own, which makes it a third, or leave it out"
    )
}

/// The load error for [`unnamed_requirement_line_detail`], on the declaration `owner`.
pub(crate) fn unnamed_requirement_line_error(
    owner: &str,
    detail: String,
    span: Option<Span>,
) -> LoadError {
    LoadError::TypeMismatch {
        origin: None,
        entity_name: owner.to_string(),
        field_name: "requires".to_string(),
        expected_type: "a requirement this line states, or a name of its own".to_string(),
        actual_type: detail,
        span,
    }
}

/// The clause [`TypeError::MissingRequiresForSpecOp`] asks for, `Spec[T = …]`: the spec's
/// short name and the parameters the call left abstract.
fn missing_requires_clause(
    kb: &KnowledgeBase,
    spec: Symbol,
    abstract_params: &[Symbol],
) -> String {
    let params: Vec<String> = abstract_params
        .iter()
        .map(|p| format!("{} = …", kb.local_name_of(*p)))
        .collect();
    format!("{}[{}]", short_name_of(kb.qualified_name_of(spec)), params.join(", "))
}

/// Where that clause goes, as a repair: on the calling operation or its sort; in a rule body,
/// the instance written at the call (`Conv[A = …].tag(…)`), or the call made through a
/// requirement the clause declares under a name (`require s: Conv[…]`, `s.tag(…)`) — the one
/// spelling that names an instance at the clause's own type parameter, which a rule-body
/// call's bracket cannot write. Proposal 060.1 §5 removed the clause's `require[…]`; an
/// unnamed guard supplies the evidence for an instance a call names, as an operation's
/// `requires` line does, and does not say which instance that is.
fn missing_requires_repair(
    kb: &KnowledgeBase,
    clause: &str,
    spec: Symbol,
    spec_op: Symbol,
    site: RequiresSite,
) -> String {
    match site {
        RequiresSite::Operation { op, sort: Some(sort) } => format!(
            "add `requires {clause}` to `{}` or to its sort `{}`",
            kb.qualified_name_of(op),
            kb.qualified_name_of(sort)
        ),
        RequiresSite::Operation { op, sort: None } => {
            format!("add `requires {clause}` to `{}`", kb.qualified_name_of(op))
        }
        RequiresSite::Clause => format!(
            "write the instance at the call, `{clause}.{op}(…)`, or call it through a \
             requirement the clause declares under a name, `require s: {spec}[…]` and \
             `s.{op}(…)`",
            op = kb.local_name_of(spec_op),
            spec = short_name_of(kb.qualified_name_of(spec)),
        ),
    }
}

/// The same place, as what is missing from it.
fn missing_requires_place(
    kb: &KnowledgeBase,
    clause: &str,
    spec: Symbol,
    spec_op: Symbol,
    site: RequiresSite,
) -> String {
    match site {
        RequiresSite::Operation { op, sort: Some(sort) } => format!(
            "`requires {clause}` on `{}` or on its sort `{}`",
            kb.qualified_name_of(op),
            kb.qualified_name_of(sort)
        ),
        RequiresSite::Operation { op, sort: None } => {
            format!("`requires {clause}` on `{}`", kb.qualified_name_of(op))
        }
        RequiresSite::Clause => format!(
            "the instance written at the call, `{clause}.{op}(…)`, or a call through a \
             requirement the clause declares under a name (`require s: {spec}[…]`, \
             `s.{op}(…)`)",
            op = kb.local_name_of(spec_op),
            spec = short_name_of(kb.qualified_name_of(spec)),
        ),
    }
}

/// [`TypeError::IncompleteConstruction`]'s words: the load error's, read off the symbols.
fn incomplete_construction_message(kb: &KnowledgeBase, ctor: Symbol, missing: &[Symbol]) -> String {
    let missing: Vec<String> = missing.iter().map(|f| kb.local_name_of(*f).to_string()).collect();
    crate::kb::load::incomplete_construction_message(kb.local_name_of(ctor), &missing)
}

/// [`TypeError::RuleBodyEffect`]'s words. The effect is named as an operation body's
/// undeclared one is; the run-time decline of a call no clause wrote ends with the same clause,
/// "and a rule body performs no effect".
fn rule_body_effect_message(
    kb: &KnowledgeBase,
    call: Option<Symbol>,
    handed: bool,
    effect: &Value,
) -> String {
    let what = match (call, handed) {
        (Some(to), true) => format!("a function handed to `{}`", kb.qualified_name_of(to)),
        (None, true) => "a function handed over here".to_string(),
        (Some(op), false) => format!("the call `{}`", kb.qualified_name_of(op)),
        (None, false) => "this expression".to_string(),
    };
    format!(
        "{what}, which performs `{}`, and a rule body performs no effect",
        type_display_name_value(kb, effect),
    )
}

/// What a dot that carries a call-site bracket was read as, where it is no operation call
/// ([`TypeError::DotBracketUnread`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnreadDotBracket {
    /// A field of the receiver, or a component of a named tuple.
    Field,
    /// A column of a relation receiver.
    Column,
    /// The right-hand side of a `@[simp]` dot rule of the receiver's sort.
    DotRule,
    /// A member of the sort the receiver denotes.
    DenotedSort,
}

/// Whose text the call a [`TypeError::CallOfOperationWithoutBody`] refuses is, at the call
/// the author wrote: the refusal is located there, and says so when the call is not that
/// text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallText {
    /// The author's own, where it is written.
    Written,
    /// A parameter default, spliced into the call written there, which leaves the parameter
    /// out (proposal 069 §3).
    Default,
    /// The right-hand side of this equation, which rewrote the call written there.
    Rewrite(RuleId),
}

/// ` `label` at line:col` of the equation `rid`, each part when it has it.
fn equation_named(kb: &KnowledgeBase, rid: RuleId) -> String {
    let label = kb
        .rule_label(rid)
        .map(|l| format!(" `{}`", kb.qualified_name_of(l)))
        .unwrap_or_default();
    let at = kb
        .rule_head_span(rid)
        .map(|site| format!(" at {}", kb.render_site(site)))
        .unwrap_or_default();
    format!("{label}{at}")
}

/// Whose text a refused call is, when it is not the author's ([`CallText`]).
fn call_text_note(kb: &KnowledgeBase, call_text: CallText) -> String {
    match call_text {
        CallText::Written => String::new(),
        CallText::Default => " The call is in the default of a parameter that the call \
                               written here leaves out."
            .to_string(),
        CallText::Rewrite(rid) => format!(
            " The call is in the right-hand side of the equation{}, which rewrote the call \
             written here.",
            equation_named(kb, rid)
        ),
    }
}

/// [`TypeError::CallOfOperationWithoutBody`]'s text: the operation has no body, why no
/// equation stands in for one here, whose text the call is when not the author's, and
/// the repair. It does not say why each equation was not applied: an equation not proved
/// to apply is not applied, and that is no error of the equation's.
fn call_without_body_message(kb: &KnowledgeBase, op: Symbol, call_text: CallText) -> String {
    let name = kb.qualified_name_of(op);
    format!(
        "`{name}` has no body, and no `@[simp]` equation of it rewrote this call. An \
         equation rewrites a call at load, where it is proved to apply, and nothing \
         rewrites a call when it runs.{note} Give `{name}` a body, or call it where one of \
         its equations applies",
        note = call_text_note(kb, call_text)
    )
}

/// [`TypeError::SimpRewriteLimit`]'s text. It does not say the rewriting never ends: a
/// chain longer than the limit may end, and the limit is what was reached.
fn simp_limit_message(kb: &KnowledgeBase, op: Symbol, rule: RuleId, limit: usize) -> String {
    format!(
        "the `@[simp]` equation{named} applies to this call of `{op}`, which equations had \
         already rewritten {limit} times, the limit. An equation that applies is applied at \
         load. Make the equations end sooner, take `@[simp]` off one that undoes another, \
         or raise the limit (`--simp-limit`)",
        named = equation_named(kb, rule),
        op = kb.qualified_name_of(op),
    )
}

/// [`TypeError::DotBracketUnread`]'s message.
pub(super) fn dot_bracket_unread_message(member: &str, reading: UnreadDotBracket) -> String {
    let head = format!("call-site type arguments on the dot `.{member}[…](…)`");
    match reading {
        UnreadDotBracket::Field => format!(
            "{head} bind nothing: the dot reads the field `{member}` of its receiver, which \
             is no operation call"
        ),
        UnreadDotBracket::Column => format!(
            "{head} bind nothing: the dot selects the column `{member}` of its receiver, \
             which is no operation call"
        ),
        UnreadDotBracket::DotRule => format!(
            "{head} bind nothing: the dot is rewritten by a `@[simp]` dot rule of its \
             receiver's sort, and the rewrite takes none"
        ),
        UnreadDotBracket::DenotedSort => format!(
            "{head} are not read on a receiver that denotes a sort; write the call on the \
             sort, `Sort.{member}[…](…)`"
        ),
    }
}

/// Proposal 074 stage 6 — why `k.s.T`, or `y.T` off a lambda's binder, read as a value is
/// refused: no clause can name the path — a contract clause carries a single reference, and a
/// binder of the body is none of the signature's — while an operation handed the value as its
/// parameter can write it.
fn unwritable_member_read(read: &str, place: MemberReadPlace) -> String {
    let (receiver, member) = read.rsplit_once('.').unwrap_or((read, ""));
    let why = match place {
        MemberReadPlace::FieldPath => format!(
            "off the field path `{receiver}`, and a contract clause carries only a \
             single-reference receiver"
        ),
        _ => format!("off `{receiver}`, which is no parameter of the operation"),
    };
    format!(
        "`{read}` is read as a VALUE {why}, so no `requires TypeValue[T = {read}]` can back it: \
         hand `{receiver}` to an operation `(x: …)` that requires `TypeValue[T = x.{member}]` \
         and reads `x.{member}`"
    )
}
