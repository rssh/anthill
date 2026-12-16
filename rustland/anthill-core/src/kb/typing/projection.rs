//! WI-376: expression-carried projection elimination — receiver paths, projected
//! members and rigid projections.

use super::*;

// ── WI-376: expression-carried projection elimination ──────────

/// WI-1059 — does a type [`Value`] contain a `Var::Rigid` anywhere? The predicate behind
/// ONE invariant: **a skolem minted by the body check may not be written into the stored
/// tree.** Rigids are minted per body check ([`rigidify_op_type_params`], WI-392/WI-424,
/// and [`rigidify_unwritten_sort_params`]), so a stored node holding one is stale as soon
/// as the pass ends — and a second `type_check_sorts` over the same KB then compares last
/// pass's skolem against this pass's, which render identically and are not equal.
///
/// Structural rather than a head test, for the reason [`value_contains_projection`] gives:
/// the rigid that matters sits in a BINDING (`List[T = ?T]`), never at the head.
///
/// WI-1079 — THIS FUNCTION USED TO OPEN WITH ITS OWN CARRIER MATCH, two hand-rolled arms
/// testing `Value::Term{Var::Rigid}` and `Value::Var(Var::Rigid)` before delegating the rest
/// to [`extract_type`]. They were there because `extract_type` could not answer: a bare
/// variable classified as `TypeExtractor::Error`, so the ONE question this predicate asks had
/// to be asked twice, once per carrier, outside the boundary whose job it is. With
/// [`TypeExtractor::Skolem`] the arm below IS the answer, on both carriers and at every depth,
/// and the duplicate is gone. It is the smallest demonstration of what the ticket is for.
pub(super) fn value_contains_rigid(kb: &KnowledgeBase, ty: &Value) -> bool {
    // A FLEX variable is the other half of the distinction this predicate turns on: it is
    // not a skolem, it is what a skolem is minted INSTEAD of, and a stored tree holding one
    // is fine — [`type_any_part`] answers `false` for it, as for every leaf.
    type_any_part(kb, ty, &|te| {
        matches!(te, TypeExtractor::Skolem { .. }).then_some(true)
    })
}

/// WI-20260923-32XFQ — does any PART of type `ty` answer yes? The one walk under the
/// "does this type carry X" predicates read through [`extract_type`] — so a
/// `Value::Node` type is walked exactly as a term is — which each spelled for itself:
/// [`value_contains_rigid`] and [`contains_projection`].
///
/// `probe` is asked of every node FIRST: `Some(answer)` is the answer and STOPS the
/// descent there, `None` descends. The children are every type position a node has —
/// parameterized bindings; an arrow's parameter, result and effects; named-tuple fields;
/// an effect row's inner expression; an expression-carried projection's value; a rigid
/// projection's subject; a ∀'s body AND its context (WI-1083: its binders are flexible by
/// construction, so they are not; WI-20260904-50B2K (c): a constraint is a type, so it
/// is). Every other form is a leaf and answers `false`.
///
/// THE STOP IS WHAT LETS ONE WALK SERVE BOTH, and it is not a formality: the projection
/// walk answers the two projection forms at the node — `x.E` always, `P.Key` per its
/// flag — and so never reaches their children, where the rigid walk (whose probe answers
/// only a skolem) descends through both. Asked through `None`, a projection question
/// would newly look inside a `P.Key`'s subject: an answer changing, which WI-20260923-
/// N3W68 #6 settled by measurement the other way.
pub(super) fn type_any_part(
    kb: &KnowledgeBase,
    ty: &Value,
    probe: &impl Fn(&TypeExtractor) -> Option<bool>,
) -> bool {
    let te = extract_type(kb, ty);
    if let Some(answer) = probe(&te) {
        return answer;
    }
    let within = |v: &Value| type_any_part(kb, v, probe);
    match te {
        TypeExtractor::Parameterized { bindings, .. } => bindings.iter().any(|(_, v)| within(v)),
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders: _,
        } => within(&param) || within(&result) || within(&effects),
        TypeExtractor::NamedTuple(fields) => fields.iter().any(|(_, v)| within(v)),
        TypeExtractor::EffectsRows(e) => within(&e),
        TypeExtractor::ExprCarried { value, .. } => within(&value),
        TypeExtractor::RigidTypeProjection { subject, .. } => within(&subject),
        TypeExtractor::PolyType { context, body, .. } => {
            within(&body) || context.iter().any(within)
        }
        TypeExtractor::Skolem { .. }
        | TypeExtractor::FlexVar { .. }
        | TypeExtractor::Denoted(_)
        | TypeExtractor::SortRef(_)
        | TypeExtractor::TypeVar(_)
        | TypeExtractor::Nothing
        | TypeExtractor::Error => false,
    }
}

/// WI-20260909-S8CBV — does this type carry an EXPRESSION-CARRIED projection (`x.E`)
/// specifically, as opposed to any projection?
///
/// [`value_contains_projection`] answers `true` for a `RigidTypeProjection` too (`P.Key`,
/// WI-428) — a TYPE-headed projection that has been writable in a `requires` chain since
/// long before this ticket. The two refusals this ticket adds must not fire on it: each
/// justifies itself as "narrow by construction, a shape no program could write before",
/// and that argument is only true of the `ExprCarried` half. `/code-review` found the
/// wider predicate under both, where it would have taken away a sort-half supply that
/// used to work. So the REFUSALS ask this and the δ eliminations ask the wide one — they
/// are different questions and the narrow one belongs only to the new verdicts.
///
/// NARROW IN WHAT IT COUNTS, NOT IN WHERE IT LOOKS (WI-20260923-N3W68 #6). This predicate
/// used to be its own walk, and it descended only `Parameterized` and `NamedTuple` while
/// the wide one had since learned `Arrow`, `EffectsRows` and `PolyType` (WI-1083, 50B2K).
/// The exclusion above justifies dropping the `RigidTypeProjection` ANSWER, never a
/// shallower walk, and the shallower walk was reachable: `requires Desc[T = {x.E}]` hides
/// its `x.E` in an effect row, so both refusals looked straight past it. MEASURED before
/// the fix — a caller forwarding that requirement (`requires Desc[T = {b.E}] = pick(b)`)
/// and a rule body calling `pick` each LOADED CLEAN and then aborted a debug build with
/// `DeferToRequirement: __req_desc not bound in caller frame`, the exact outcome the two
/// refusals exist to prevent. One walk now answers both questions; they differ in the
/// one arm the exclusion names.
pub(super) fn value_contains_expr_carried(kb: &KnowledgeBase, ty: &Value) -> bool {
    contains_projection(kb, ty, false)
}

/// WI-376: does a type [`Value`] contain an expression-carried projection
/// (`ExprCarried`) anywhere in its structure? Carrier-agnostic (reads via
/// [`extract_type`], so a `Value::Node` parameterized type is walked too). Used both
/// to GATE the per-call elimination (skip the work for the >99% of signatures with no
/// projection) and to DETECT a projection nested inside a denoted-bearing `Value::Node`
/// — which the Node-carrier rewrite does not yet handle, so it is a loud error rather
/// than a silent leak.
///
/// A `RigidTypeProjection` (`P.Key`, WI-428) answers `true` too; the narrower
/// [`value_contains_expr_carried`] is the question that excludes it.
pub(super) fn value_contains_projection(kb: &KnowledgeBase, ty: &Value) -> bool {
    contains_projection(kb, ty, true)
}

/// The one walk behind [`value_contains_projection`] (`rigid_counts`) and
/// [`value_contains_expr_carried`] (not) — see each for its question.
///
/// Both projection forms are answered AT THE NODE, and neither is descended into (see
/// [`type_any_part`]'s stop). The ∀ is walked body and context: an eta'd member's ∀ body
/// carries its receiver projections (`mapElems(xs: List, f: (x: xs.T) -> Dst)`, WI-1083),
/// and this reader GATES [`eliminate_type_projections`], so a projection hiding in a
/// constraint (WI-20260904-50B2K (c)) it did not see would never reach the walk's refusal
/// of it. A logical variable of either
/// kind is a leaf: no children to hide a projection in, and not one.
fn contains_projection(kb: &KnowledgeBase, ty: &Value, rigid_counts: bool) -> bool {
    type_any_part(kb, ty, &|te| match te {
        TypeExtractor::ExprCarried { .. } => Some(true),
        TypeExtractor::RigidTypeProjection { .. } => Some(rigid_counts),
        _ => None,
    })
}

/// WI-398: the head parameter symbol of an expression-carried projection's RECEIVER
/// path. A single value reference `Ref(s)` is `s`; a field-access chain `s.f.g` bottoms
/// out in `Ref(s)`, so the head is `s`. Any other shape (not a value-reference path) is
/// `None`. Mirrors the descent in [`resolve_receiver_path_type`], returning the path's
/// bottom symbol rather than its type — the first of [`receiver_path_segs`], which
/// walks the same descent.
fn receiver_path_head_sym(kb: &KnowledgeBase, receiver: &Value) -> Option<Symbol> {
    // A path is never empty when present: its base case is `[head]`.
    receiver_path_segs(kb, receiver).map(|segs| segs[0])
}

/// WI-400 increment C: the full receiver-path SEGMENTS of a projection receiver value, in
/// outermost-head-first order — `Ref(s)` ⟹ `[s]`, `s.provider` (a `DotApply` chain) ⟹
/// `[s, provider]`. The path twin of [`receiver_path_head_sym`] (which returns only the
/// head). `None` for a non-value-reference receiver. Used by the eager-let-alias
/// canonicalization to rewrite a receiver whose head is aliased.
pub(super) fn receiver_path_segs(kb: &KnowledgeBase, receiver: &Value) -> Option<Vec<Symbol>> {
    if let Some(head) = extract_sort_ref_sym(kb, receiver) {
        return Some(vec![head]);
    }
    let (base, field) = bare_field_access(kb, receiver)?;
    let mut segs = receiver_path_segs(kb, &base)?;
    segs.push(field);
    Some(segs)
}

/// A BARE FIELD ACCESS `base.field` — a `dot_apply` with no call arguments — as `(base,
/// field)`, on EITHER carrier: an `Expr::DotApply` occurrence and its `dot_apply` term twin have
/// one view head with the same three keys (WI-814), so a receiver reads alike whichever it rides.
/// Read through the view, not by matching `Expr::DotApply`: a `let` annotation reaches a reader
/// on the TERM carrier, off its pattern (WI-819), and the occurrence-only match left `let t = s;
/// let k: t.provider.K = …` keyed to `t` where everything else said `s` (MEASURED: review 9's
/// /simplify).
///
/// A bare access carries an EMPTY `args` list — ABSENT, or the `nil` constructor, which heads as
/// a bare `Ref` (WI-436 / WI-511: a nullary constructor is stored as `Ref(c)`). Anything else — a
/// `cons` spine (a method CALL `s.f(x)`, not a path) OR an unresolved reflection `?args` Var — is
/// NOT a bare access. The Var case is spelled out rather than folded into a "not a Functor"
/// test: that test admitted it silently, and treating a call with unknown arguments as a field
/// path is the kind of quiet acceptance CLAUDE.md rules out.
fn bare_field_access(kb: &KnowledgeBase, receiver: &Value) -> Option<(Value, Symbol)> {
    let dot_sym = kb.try_resolve_symbol(dt::qualified(dt::DOT_APPLY))?;
    if !matches!(
        receiver.head(kb),
        ViewHead::Functor { functor: f, .. } if f == dot_sym
    ) {
        return None;
    }
    let key = |name: &str| kb.lookup_symbol(name);
    let nil_sym = kb.try_resolve_symbol("anthill.prelude.List.nil");
    let args_empty = match key("args").and_then(|k| receiver.named_arg(kb, k)) {
        None => true,
        Some(a) => matches!(
            (a.head(kb), nil_sym),
            (
                ViewHead::Functor {
                    functor: r,
                    pos_arity: 0,
                    named_arity: 0,
                },
                Some(n),
            ) if r == n
        ),
    };
    if !args_empty {
        return None;
    }
    let base = receiver.named_arg(kb, key("receiver")?)?.to_value();
    let field = extract_sort_ref_sym(kb, &receiver.named_arg(kb, key("name")?)?)?;
    Some((base, field_label(kb, field)))
}

/// The field a path's segment names, by its label: the bare name a constructor declares the
/// field by, and a field read (`field_access(ww, "k")`) and a pattern take it by. The name after
/// a dot is resolved where it is written, and beside a local binder of the same name it is that
/// binder (`ww.k` under `let k = …`): kept so, one path held two symbols, and `Car.pick(x, ww.k,
/// ww.k.s.t)` was refused, "expected ww.k.s.T, got ww.k.s.T" (MEASURED). A label no declaration
/// interned names no field, and is refused where the field is looked up.
fn field_label(kb: &KnowledgeBase, name: Symbol) -> Symbol {
    kb.lookup_symbol(short_name_of(kb.local_name_of(name)))
        .unwrap_or(name)
}

/// WI-400 increment C: the stable receiver PATH a `let`-bound value occurrence denotes,
/// if any. A value reference (`let y = z`) ⟹ `[z]`; a field-access chain
/// (`let y = s.provider`) ⟹ `[s, provider]`. Returns `None` for anything NOT a stable
/// path — a call (`let y = f()`), a literal, a constructor — so an unstable binding mints
/// its OWN neutral receiver rather than aliasing (the §4.1 stability rule). The occurrence
/// twin of [`receiver_path_segs`] (which reads a type-level receiver value).
pub(super) fn stable_receiver_path(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Option<Vec<Symbol>> {
    // A value reference is an `Expr::VarRef` (an unqualified let/lambda/param binder
    // read) or a `Ref`/`Ident` (a resolved reference); all denote a stable name — but a
    // bare NULLARY OPERATION, which is a zero-arg CALL (§5.4) and names no value: read as
    // one, `let y = mk` and `let z = mk` aliased one `mk`, and `same(y.s, z.s)` took two
    // calls' streams for one row (WI-20261003-P1PVT, MEASURED: its review).
    if let Some(name) = leaf_var_ref(occ) {
        if crate::kb::op_info::is_nullary_operation(kb, name) {
            return None;
        }
        return Some(vec![name]);
    }
    match occ.as_expr()? {
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } if pos_args.is_empty() && named_args.is_empty() && type_args.is_empty() => {
            let name = field_label(kb, *name);
            let mut segs = stable_receiver_path(kb, receiver)?;
            segs.push(name);
            Some(segs)
        }
        // WI-509: the typer's `?x.field` rewrite — `field_access(receiver,
        // "field")`. The same stable path as the surface `DotApply`: recurse the
        // receiver and append the field-name segment. Without this, the WI-506
        // effect re-key (which reads the projection HEAD off a `Cell.set` arg to
        // map `Modify[c]` → `Modify[arg]`) loses the head once a field-projection
        // op body is re-typed from its already-rewritten form, surfacing a
        // spurious undeclared `Modify`.
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } if named_args.is_empty()
            && pos_args.len() == 2
            && kb.try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS)) == Some(*functor) =>
        {
            let field_name = match pos_args[1].as_expr() {
                Some(Expr::Const(Literal::String(s))) => s.clone(),
                _ => return None,
            };
            let mut segs = stable_receiver_path(kb, &pos_args[0])?;
            segs.push(kb.intern(&field_name));
            Some(segs)
        }
        _ => None,
    }
}

/// WI-20260929-0RP29 — what an ARGUMENT is to the re-keys of the callee parameter it binds,
/// read only through [`ArgPlaces::record`] — so the call's own maps and a dispatched
/// override's ([`dispatched_impl_effects_of`]) cannot disagree about which shapes count.
enum ArgPlace {
    /// A variable: it re-keys a projection's receiver, a `denoted` and a return type; and the
    /// EFFECT re-key too, unless the name holds no place — a constructor, a nullary operation,
    /// a `const` — a label no declaration can spell (`placeable: false`, WI-20260823-4GBQV,
    /// [`names_no_place`]).
    Var { sym: Symbol, placeable: bool },
    /// A field path's head (`c.rep` ⟹ `c`, WI-506) or a nullary-constructor place: the EFFECT
    /// re-key only ([`arg_place_head`]).
    Head(Symbol),
    /// Names no place: nothing is re-keyed onto it, and a `Modify` over its parameter is
    /// refused where it is incurred ([`placeless_modify`]).
    Placeless,
}

/// A call's arguments by the callee parameter each binds, as [`arg_place`] classifies them —
/// the one conversion `check_apply_iter`'s two loops and a dispatched override's copy
/// ([`dispatched_impl_effects_of`]) fill, and the one EFFECT re-key ([`ArgPlaces::eff_rekey`])
/// both read.
#[derive(Default)]
pub(super) struct ArgPlaces {
    /// A variable argument: re-keys a projection's receiver, a `denoted`, a return type.
    pub(super) vars: HashMap<Symbol, Symbol>,
    /// A field path's or a nullary constructor's head (WI-506): the effect re-key only. Kept
    /// out of `vars` because the head loses the path, which a re-keyed RETURN type must not.
    pub(super) heads: HashMap<Symbol, Symbol>,
    /// An argument naming no place (WI-20260823-4GBQV) — a literal included, so NOT rare:
    /// `Cell.set(k, 1)` records the `1`. A `Modify` over its parameter is refused where it is
    /// incurred ([`placeless_modify`]); the effect re-key skips it.
    pub(super) placeless: HashMap<Symbol, Rc<NodeOccurrence>>,
}

impl ArgPlaces {
    /// Classify `occ`, the argument bound to `param` as the call's typing left it
    /// ([`typed_arg`]).
    pub(super) fn record(
        &mut self,
        kb: &mut KnowledgeBase,
        param: Symbol,
        occ: &Rc<NodeOccurrence>,
    ) {
        let occ = through_option_coercion(kb, occ);
        match arg_place(kb, occ) {
            ArgPlace::Var { sym, placeable } => {
                self.vars.insert(param, sym);
                if !placeable {
                    self.placeless.insert(param, Rc::clone(occ));
                }
            }
            ArgPlace::Head(head) => {
                self.heads.insert(param, head);
            }
            ArgPlace::Placeless => {
                self.placeless.insert(param, Rc::clone(occ));
            }
        }
    }

    /// The EFFECT re-key: each variable that names a place, and each head — borrowed when
    /// there is no head and nothing placeless, the commonest call.
    pub(super) fn eff_rekey(&self) -> std::borrow::Cow<'_, HashMap<Symbol, Symbol>> {
        if self.heads.is_empty() && self.placeless.is_empty() {
            return std::borrow::Cow::Borrowed(&self.vars);
        }
        let mut m: HashMap<Symbol, Symbol> = self
            .vars
            .iter()
            .filter(|(p, _)| !self.placeless.contains_key(*p))
            .map(|(k, v)| (*k, *v))
            .collect();
        for (k, v) in &self.heads {
            m.entry(*k).or_insert(*v);
        }
        std::borrow::Cow::Owned(m)
    }
}

/// What applying a function value does to the labels over its own parameters (proposal 050.1
/// §5.2): the binder at each position its arrow records ([`arrow_own_binders`]) is an alias of
/// the argument at that position, classified as a call of an operation by name classifies its
/// arguments ([`ArgPlaces`]). So `w(q)` over `(z: Cell[V = Int64]) -> Int64 @ {Modify[z]}`
/// writes `Modify[q]`, and an argument naming no place is refused where a `Modify` is over it
/// ([`placeless_modify`]). A binder taking the whole tuple of several arguments (`lambda (t:
/// (Cell[V = Int64], Int64))` applied as `w(p, 3)`) holds the tuple the application builds,
/// which lies in its components' memory (§2): a label over it is charged onto each component
/// that names a place, and a component that names none but can hold memory is refused as a
/// placeless argument is. A binder of one argument also has that argument's type, at which a
/// projection off the binder is read ([`Self::read_at_arguments`]).
#[derive(Default)]
pub(super) struct ApplicationPlaces {
    /// The binders of one argument each.
    one: ArgPlaces,
    /// The type of each one's argument.
    arg_types: HashMap<Symbol, Value>,
    /// Each binder taking the tuple of several arguments, and the places its components name.
    whole: Vec<(Symbol, Vec<Symbol>)>,
    /// Every binder given an argument, for [`placeless_modify`].
    binders: Vec<Symbol>,
}

impl ApplicationPlaces {
    /// Pair the binders of the function `fn_type` with the arguments of its application at
    /// `target`. Nothing is paired where the arguments meet no component one
    /// to one — an arity fault the application reports itself.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn of(
        kb: &mut KnowledgeBase,
        env: &TypingEnv,
        fn_type: &Value,
        target: &ApplicationTarget,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        pos_results: &[Result<TypeResult, TypeError>],
        named_results: &[Result<TypeResult, TypeError>],
    ) -> Self {
        let mut places = Self::default();
        // A function whose row names one of its own parameters records them; one that records
        // none names none, and nothing is re-keyed.
        let Some(binders) = arrow_own_binders(kb, fn_type) else {
            return places;
        };
        places.pair(kb, env, &binders, target, pos_args, named_args, pos_results, named_results);
        places
    }

    /// [`Self::of`] for one list of binders.
    #[allow(clippy::too_many_arguments)]
    fn pair(
        &mut self,
        kb: &mut KnowledgeBase,
        env: &TypingEnv,
        binders: &[Option<Symbol>],
        target: &ApplicationTarget,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        pos_results: &[Result<TypeResult, TypeError>],
        named_results: &[Result<TypeResult, TypeError>],
    ) {
        let places = self;
        let result = |at: &BoundArg| match *at {
            BoundArg::Pos(j) => pos_results[j].as_ref().ok(),
            BoundArg::Named(k) => named_results[k].as_ref().ok(),
        };
        let typed = |at: &BoundArg| typed_arg(at.of(pos_args, named_args), result(at));
        let every: Vec<BoundArg> = (0..pos_args.len())
            .map(BoundArg::Pos)
            .chain((0..named_args.len()).map(BoundArg::Named))
            .collect();
        let args: Vec<BoundArg> = match target {
            ApplicationTarget::Tuple(fields) => {
                match bound_args(kb, fields, pos_args.len(), named_args) {
                    Some(bound) => bound.into_vec(),
                    None => return,
                }
            }
            ApplicationTarget::Whole(_) | ApplicationTarget::Var(_) => every,
            ApplicationTarget::NoVerdict => return,
        };
        if binders.len() == args.len() {
            for (binder, at) in binders.iter().zip(args) {
                if let Some(binder) = *binder {
                    let arg = Rc::clone(typed(&at));
                    places.one.record(kb, binder, &arg);
                    places.binders.push(binder);
                    if let Some(r) = result(&at) {
                        places.arg_types.insert(binder, r.ty.clone());
                    }
                }
            }
            return;
        }
        let [Some(binder)] = binders else {
            return;
        };
        let mut onto = Vec::new();
        for at in args {
            let arg = Rc::clone(through_option_coercion(kb, typed(&at)));
            match arg_place(kb, &arg) {
                ArgPlace::Var {
                    sym,
                    placeable: true,
                } => onto.push(sym),
                ArgPlace::Head(head) => onto.push(head),
                ArgPlace::Var { .. } | ArgPlace::Placeless => {
                    let ty = result(&at).map(|r| r.ty.clone());
                    if !value_regions(kb, env, &arg, ty.as_ref()).is_empty() {
                        places.one.placeless.entry(*binder).or_insert(arg);
                    }
                }
            }
        }
        places.whole.push((*binder, onto));
        places.binders.push(*binder);
    }

    /// The first `Modify` among `labels` — the function's own row, as its arrow writes it — over
    /// a binder whose argument names no place, refused against the caller's own expression.
    pub(super) fn placeless_refusal(
        &self,
        kb: &mut KnowledgeBase,
        fn_sym: Symbol,
        labels: &[Value],
        span: Option<Span>,
    ) -> Option<TypeError> {
        if self.one.placeless.is_empty() {
            return None;
        }
        let keys = ModifyKeys::new(kb)?;
        let mut leak = labels
            .iter()
            .find_map(|l| placeless_modify(kb, &keys, &self.binders, l, &self.one.placeless))?;
        // Named by its own name beside the function's: a callback's place is `<op>.w.z`.
        let short = short_name_of(kb.local_name_of(leak.param)).to_owned();
        leak.param = kb.intern(&short);
        Some(placeless_modify_refusal(kb, fn_sym, &leak, span))
    }

    /// `ty` — a component of the function's `A`, its result or a label of its row — with each
    /// projection off one of the function's own parameters read at the argument that parameter
    /// takes (kernel-language §4.4): `(x: Box, y: x.E) -> x.E` applied to `box(v: 1)` and `7`
    /// takes `y: Int64` and answers `Int64`, and applied to a variable `b` of an open `Box`, `b.E`.
    /// A projection off any other receiver is the caller's own and is left as it is; so is `ty`
    /// when it projects none of the parameters.
    pub(super) fn read_at_arguments(
        &self,
        kb: &mut KnowledgeBase,
        ty: &Value,
        fn_sym: Symbol,
        span: Option<Span>,
    ) -> Result<Value, TypeError> {
        if self.arg_types.is_empty() || !value_contains_projection(kb, ty) {
            return Ok(ty.clone());
        }
        let mut receivers = Vec::new();
        collect_projection_receivers(kb, ty, &mut receivers);
        if !receivers.iter().any(|r| self.arg_types.contains_key(r)) {
            return Ok(ty.clone());
        }
        let ctx = TypeErrorContext::OperationReturn {
            op_name: fn_sym,
            surface: None,
        };
        Discharge {
            arg_syms: Some(&self.one.vars),
            others_kept: true,
            ..Discharge::new(&self.arg_types, Receivers::Call(None), &ctx, span)
        }
        .eliminate(kb, ty)
    }

    /// The function's result with each label over one of its own parameters at the argument's
    /// place, as a call of an operation by name re-keys its return: `(k: Cell[V = Int64]) ->
    /// (u: Unit) -> Unit @ {Modify[k]}` applied to `c` answers a function writing `c`.
    pub(super) fn result_at_arguments(&self, kb: &mut KnowledgeBase, ret: &Value) -> Value {
        let rekey = self.one.eff_rekey();
        if rekey.is_empty() || !view_bears_denoted(kb, ret) {
            return ret.clone();
        }
        substitute_ref_syms_value(kb, ret, &rekey)
    }

    /// `label`, a label of the function's own row, as the application incurs it: over the
    /// arguments' places where it is over a binder — one label per component a whole-tuple
    /// binder's label is charged onto.
    pub(super) fn at_call(&self, kb: &mut KnowledgeBase, label: &Value) -> Vec<Value> {
        let rekey = self.one.eff_rekey();
        let label = if rekey.is_empty() {
            label.clone()
        } else {
            substitute_ref_syms_value(kb, label, &rekey)
        };
        let resource = extract_effect_resource_sym(kb, &label);
        match self.whole.iter().find(|(binder, _)| resource == Some(*binder)) {
            Some((binder, onto)) => onto
                .iter()
                .map(|place| crate::kb::region::rekey_resource_value(kb, &label, *binder, *place))
                .collect(),
            None => vec![label],
        }
    }
}

/// The argument a call's typing left for a parameter, for [`ArgPlaces::record`]: the TYPED node
/// where the argument synthesized — a `@[simp]` rewrite applied (`same(c)` is `c`), a dot call
/// dispatched (`h.fresh()` is the call `Holder.fresh(h)`) — else the written one. Classified as
/// written, an argument a rewrite turned into a place was refused as the call it no longer is,
/// while its type was read off the rewrite; and a zero-argument method call, read as a field
/// path, re-keyed the callee's `Modify` onto its receiver — loading under `effects Modify[h]`, a
/// write the program never makes, and refused, unlocated, under `effects {}` (MEASURED).
pub(super) fn typed_arg<'a>(
    written: &'a Rc<NodeOccurrence>,
    typed: Option<&'a TypeResult>,
) -> &'a Rc<NodeOccurrence> {
    typed.map_or(written, |r| &r.node)
}

/// The argument under the typer's own `some(…)` coercion (WI-408) — a node a pass built, with no
/// text of its own, over the argument as its one `value`. The typed body stores the wrap, so a
/// body typed AGAIN — at a later load, `KB.loaded` among them — hands it to the classifier, and
/// `poke(x)` at an `Option`-typed `Modify` parameter was refused as "the constructor
/// `Option.some(…)`": a later load refusing what an earlier one accepted, reported in the
/// earlier file (MEASURED). Only the typer's wrap: an author's `some(x)`, and one a rewrite's
/// text spells, is a construction and names no place.
fn through_option_coercion<'a>(
    kb: &KnowledgeBase,
    occ: &'a Rc<NodeOccurrence>,
) -> &'a Rc<NodeOccurrence> {
    match &occ.kind {
        NodeKind::Expr {
            expr:
                Expr::Constructor {
                    name,
                    pos_args,
                    named_args,
                    ..
                },
            origin:
                crate::kb::node_occurrence::OccurrenceOrigin::Synthesized {
                    written_by: None, ..
                },
            ..
        } if pos_args.is_empty()
            && kb.qualified_name_of(*name) == "anthill.prelude.Option.some" =>
        {
            match named_args.as_slice() {
                [(label, value)] if kb.local_name_of(*label) == "value" => value,
                _ => occ,
            }
        }
        _ => occ,
    }
}

/// The [`ArgPlace`] of the argument `occ`.
fn arg_place(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> ArgPlace {
    match extract_var_ref_sym_node(occ) {
        Some(sym) => ArgPlace::Var {
            sym,
            placeable: !names_no_place(kb, sym),
        },
        None => match arg_place_head(kb, occ) {
            Some(head) => ArgPlace::Head(head),
            None => ArgPlace::Placeless,
        },
    }
}

/// Is `sym`, read as a name where a place is wanted, one that holds no place? Every
/// constructor ([`KnowledgeBase::is_unplaceable_constructor`]), a nullary operation — its bare
/// name is the call (§5.4), whose result is a fresh value — and a `const`, a constant. Stated
/// negatively for the reason that predicate gives: a binder carries no declared kind and stays
/// admitted. Read as a place, `touch(mk)` re-keyed the callee's `Modify[target]` onto `mk`
/// and was refused, unlocated, as undeclared, while the one declaration of it, `Modify[mk]`,
/// is refused as an ambient place (MEASURED); [`stable_receiver_path`] already declined a
/// nullary operation at a path's head.
pub(super) fn names_no_place(kb: &KnowledgeBase, sym: Symbol) -> bool {
    kb.is_unplaceable_constructor(sym)
        || crate::kb::op_info::is_nullary_operation(kb, sym)
        || kb.has_kind(sym, crate::intern::SymbolKind::Const)
}

/// WI-20260823-4GBQV — the PLACE an ARGUMENT names, for the effect re-key: the head
/// symbol a callee's `Modify[<param>]` should be re-keyed ONTO, or `None` when the
/// argument denotes no place at all.
///
/// NOT [`stable_receiver_path`] WIDENED, and the separation is the point. That function
/// answers the WI-400 §4.1 question "what stable path does this `let` binding ALIAS",
/// whose whole job is to return `None` for a call so an unstable binding mints its own
/// neutral receiver. A nullary CONSTRUCTOR is not a stable alias of anything — it is a
/// global constant — so widening it there would change the alias rule for a reader that
/// never asked this question. One source, two questions; this one gets its own name.
///
/// One shape: a stable path — a variable (`Cell.set(k, 1)`), or a field projection whose
/// HEAD is one (`Cell.set(c.rep, 1)` ⟹ `c`, WI-506 coverage). A nullary CONSTRUCTOR was a
/// second one, in both spellings (`set(counter(), n)`, `set(counter, n)`), naming the
/// ambient resource WI-20260823-4GBQV admitted into a `Modify` target; WI-20260902-JB6RS
/// retired it, so it is refused in either spelling, as the declaration refuses it.
pub(super) fn arg_place_head(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>) -> Option<Symbol> {
    if let Some(head) = stable_receiver_path(kb, occ).and_then(|p| p.into_iter().next()) {
        // GATED AGAINST WHAT THE DECLARATION REFUSES. `stable_receiver_path` answers a
        // different question (§4.1 alias stability) and takes any bare name, CONSTRUCTORS
        // included — so ungated it re-keyed `set(wrap, n)` onto a field-bearing
        // constructor and `set(Slot, n)` onto an eponymous one, minting
        // `Modify[T = wrap]` / `Modify[T = Slot]`: labels whose only lawful declaration is
        // a load error, leaving the program unwritable and the diagnostic pointing at
        // neither problem. A head this predicate rejects falls through to
        // [`placeless_modify`], which names the caller's own expression.
        //
        // The gate is the NEGATIVE test and not "does this name a place" — see
        // [`KnowledgeBase::is_unplaceable_constructor`] for why a binder with no declared
        // kind must stay admitted.
        if names_no_place(kb, head) {
            return None;
        }
        return Some(head);
    }
    // A nullary constructor APPLICATION (`counter()`) is no place either: it named the
    // ambient resource WI-20260823-4GBQV admitted, retired by WI-20260902-JB6RS —
    // `Modify[counter]` is the constructor's type, so no declaration could name the
    // effect re-keyed onto it.
    None
}

/// WI-20260823-4GBQV — a `Modify` the callee declares over a parameter whose argument names no
/// PLACE: the parameter, the target as the callee wrote it, and the argument, when `atom` is
/// one. Its refusal ([`placeless_modify_refusal`]) is reported against the CALLER's own
/// expression.
///
/// THE DEFECT THIS REPLACES. `Cell.set` declares `effects Modify[c]`; the re-key rewrites
/// `c` to whatever the argument names. When the argument names nothing —
/// `Cell.set(mk(), 1)` — the label survived un-re-keyed and surfaced far away as
/// `undeclared effect: Modify[T = c]`, naming `Cell.set`'s parameter: a symbol that
/// appears nowhere in the caller's text. Worse where the caller happens to own a
/// parameter spelled `c` too, since the two are different symbols in different scopes and
/// the message then read `expected declared: [Modify[T = c]], got undeclared effect:
/// Modify[T = c]` — the same rendering on both sides of a mismatch.
///
/// THE CONDITION IS THE EFFECT, NOT A PROXY FOR IT: the callers ask this of each atom the call
/// INCURS — one the guard discharge kept — so a guarded atom (`{Modify[c] :- g}`) whose guard
/// this call refutes is never judged, and refusing it would refuse a correct program.
/// Measured both ways — `touch(mk(), false)` under a refuted guard loads, `touch(mk(), true)`
/// is refused. An absence (`-Modify[c]`) is no effect the call incurs: it says the callee does
/// NOT modify `c`. Read through its wrapper, `readOnly(mk())` over `effects -Modify[c]` was
/// refused naming a `Modify[c]` nothing declared (MEASURED).
///
/// ASKED OF THE CALLEE'S OWN ATOM, BEFORE THE RE-KEY. After it the atom names the caller's
/// vocabulary, which a self-recursive call shares with the callee's parameters: in
/// `swap(b, mk(), false)` the callee's `Modify[a]` is re-keyed onto the caller's `b`, and read
/// there it was the callee's own `Modify[b]` — whose guard the call refutes — so the call was
/// refused naming it (MEASURED).
///
/// WHY A REFUSAL AND NOT A COARSENING. There is no place to coarsen ONTO: `Env` maps
/// resource NAMES to terms (kernel-language.md §5.6), and `mk()`'s result is a fresh
/// value per call, so no name denotes it. The repair is to give it one — `let x = mk()`
/// then `Cell.set(x, 1)`, which re-keys through the ordinary variable arm — and the
/// message prescribes exactly that. (Driven, not assumed: the `let` form loads.)
///
/// REPORTS ONLY WHERE IT CAN POINT. `placeless` carries the argument occurrence per
/// parameter, recorded where the two re-key maps DECLINE, so it is the complement of what
/// they hold rather than a second opinion about which shapes count. A parameter with no
/// entry there was given no argument at all — an arity fault another pass reports — and
/// this one stays quiet rather than adding a second message about a call the author has
/// not finished writing.
pub(super) fn placeless_modify<P: Labelled>(
    kb: &mut KnowledgeBase,
    keys: &ModifyKeys,
    params: &[P],
    atom: &Value,
    placeless: &HashMap<Symbol, Rc<NodeOccurrence>>,
) -> Option<PlacelessModify> {
    let (label, denied) = peel_effect_atom_noting_absence(kb, atom, keys.label);
    if denied || !effect_is_modify(kb, &label, Some(keys.modify)) {
        return None;
    }
    let target = label
        .named_arg(kb, keys.t)
        .or_else(|| label.pos_arg(kb, 0))?
        .to_value();
    // `None`: not a place at all — `check_modify_targets` owns that refusal.
    let param = denoted_place_head_sym(kb, &target)?;
    if !params.iter().any(|p| p.label() == param) {
        return None;
    }
    let arg = Rc::clone(placeless.get(&param)?);
    Some(PlacelessModify { param, target, arg })
}

/// The symbols [`placeless_modify`] reads an atom by, resolved once per call — `None` from
/// [`ModifyKeys::new`] on a KB with no `Modify` at all, where no atom is one.
pub(super) struct ModifyKeys {
    modify: Symbol,
    t: Symbol,
    label: Symbol,
}

impl ModifyKeys {
    pub(super) fn new(kb: &mut KnowledgeBase) -> Option<Self> {
        Some(ModifyKeys {
            modify: kb.try_resolve_symbol("anthill.prelude.Modify")?,
            t: kb.intern("T"),
            label: kb.intern("label"),
        })
    }
}

/// A `Modify` the callee declares over a parameter whose argument names no place
/// ([`placeless_modify`]).
pub(super) struct PlacelessModify {
    param: Symbol,
    /// The target as the callee wrote it — `c`, or a field path off it (`d.contents`).
    target: Value,
    /// The caller's own expression for `param`.
    arg: Rc<NodeOccurrence>,
}

/// The refusal of a call that incurs `leak`, against the caller's own argument.
pub(super) fn placeless_modify_refusal(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    leak: &PlacelessModify,
    span: Option<Span>,
) -> TypeError {
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationArgument {
            op_name: fn_sym,
            param: leak.param,
        },
        // The target as written: a field path's declaration named its head alone, quoting
        // `Modify[d]` for `Modify[d.contents]`.
        expected: format!(
            "an argument naming a PLACE, because `{}` declares `Modify[{}]` over this \
             parameter",
            kb.qualified_name_of(fn_sym),
            type_display_name_value(kb, &leak.target),
        ),
        actual: placeless_arg_reason(kb, fn_sym, &leak.arg),
    }
}

/// WI-20260823-4GBQV — how to NAME the caller's own argument in [`placeless_modify_refusal`],
/// and WHY it names no resource: the shape, the name the author wrote at its head, and one of
/// three reasons, each with its own repair.
///
/// * A CONSTANT — a nullary constructor, bare or applied (§4.4: `Foo` is `Foo()`), a `const`,
///   a type: the same value at every evaluation, which no resource is. A resource is threaded
///   as a parameter.
/// * A VALUE NO NAME DENOTES — a call (a nullary operation named bare among them, §5.4), a
///   construction (a constructor taking fields, bare or applied, is its application), a
///   literal, a field path off one of these: bind it (`let x = …`) and pass the name.
/// * A CHOICE — an `if`, a `match` — whose value may be a place: the call written in each
///   branch names that branch's own place. Bound by a `let` instead, the binder aliases the
///   place, and the effect check does not follow the alias yet (WI-20261015-809JN): the advice
///   loaded with nothing declared. A `let` expression, which has no branches, is told to pass
///   the place it evaluates to.
///
/// The name is the qualified one, through [`KnowledgeBase::qualified_name_of`]; the three
/// collection-literal forms are named by the literal, which is what the author wrote.
fn placeless_arg_reason(kb: &KnowledgeBase, callee: Symbol, occ: &Rc<NodeOccurrence>) -> String {
    use crate::intern::SymbolKind;
    const PLACES: &str = "kernel-language.md §5.6 admits a parameter, `result`, or a field path \
                          off one, and a resource is threaded as a parameter";
    const BIND: &str = "Bind it first (`let x = …`) and pass `x`, or pass a parameter or a \
                        field path off one";
    let constant = |what: String| format!("{what} — a constant, so it names no resource: {PLACES}");
    let unnamed =
        |what: String| format!("{what}, a value no name denotes, so it names no resource. {BIND}");
    let choice = |what: &str| {
        format!(
            "{what}, which names no resource itself. Call `{}` in each branch instead, so that \
             each call names its own place",
            kb.local_name_of(callee)
        )
    };
    let qn = |sym: Symbol| kb.qualified_name_of(sym).to_owned();
    let field_path = |field: &str| {
        format!(
            "the field path `.{field}`, whose receiver is a value no name denotes, so it names \
             no resource. Bind the receiver first (`let x = …`) and pass `x.{field}`"
        )
    };
    // A constructor applied to nothing, or named bare: one term (§6). A constant where it takes
    // no field, a construction with every field left out where it takes some — and the three
    // literal forms, whose nullary application is the empty literal and not their name.
    let constructed = |head: Symbol| match collection_literal(kb, head) {
        Some(lit) => unnamed(format!("the empty {} `{}`", lit.noun, lit.empty)),
        None if kb.entity_field_names(head).is_some_and(|f| !f.is_empty()) => {
            unnamed(format!("the constructor `{}(…)`", qn(head)))
        }
        None => constant(format!("the name `{}`, a nullary constructor", qn(head))),
    };
    let named = |sym: Symbol| {
        if kb.has_kind(sym, SymbolKind::Entity) {
            constructed(sym)
        } else if crate::kb::op_info::is_nullary_operation(kb, sym) {
            unnamed(format!("the call `{}` (a zero-argument operation named bare)", qn(sym)))
        } else if kb.has_kind(sym, SymbolKind::Const) {
            constant(format!("the name `{}`, a `const`", qn(sym)))
        } else {
            format!("the name `{}`, which is no place, so it names no resource: {PLACES}", qn(sym))
        }
    };
    if let Some(sym) = leaf_var_ref(occ) {
        return named(sym);
    }
    match occ.as_expr() {
        // The applied spelling of a bare constructor. An operation body builds it as a
        // `Constructor`; an `Apply` arrives from what no loader converts — a macro's
        // `make_apply` splice, and the sort-receiver dot rewrite of a name that is both an
        // entity and an operation of one sort (`t.mk()`, `t = Box[V = Int64]`). Placed
        // before the arms for a call and a construction, which would take it.
        Some(
            Expr::Constructor {
                name: head,
                pos_args,
                named_args,
                ..
            }
            | Expr::Apply {
                functor: head,
                pos_args,
                named_args,
                ..
            },
        ) if pos_args.is_empty()
            && named_args.is_empty()
            && kb.has_kind(*head, SymbolKind::Entity) =>
        {
            constructed(*head)
        }
        // A field read off a value no name denotes, as the typer leaves it —
        // `field_access(receiver, "field")`; the `DotApply` arms below are the written form,
        // met where the argument did not type. [`stable_receiver_path`] takes every path whose
        // head is a name, so this receiver is the unstable half. Read as a call, it was "the
        // call `anthill.reflect.field_access(…)`" (MEASURED).
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) if named_args.is_empty()
            && pos_args.len() == 2
            && kb.try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS)) == Some(*functor) =>
        {
            match pos_args[1].as_expr() {
                Some(Expr::Const(Literal::String(field))) => field_path(field),
                _ => unnamed("a field read off a value no name denotes".to_owned()),
            }
        }
        // A construction with arguments: by the literal for the three collection forms.
        Some(Expr::Constructor { name: head, .. } | Expr::Apply { functor: head, .. })
            if kb.has_kind(*head, SymbolKind::Entity) =>
        {
            match collection_literal(kb, *head) {
                Some(lit) => unnamed(format!("the {} `{}`", lit.noun, lit.written)),
                None => unnamed(format!("the constructor `{}(…)`", qn(*head))),
            }
        }
        Some(Expr::Apply { functor, .. }) => unnamed(format!("the call `{}(…)`", qn(*functor))),
        Some(Expr::Constructor { name, .. }) => {
            unnamed(format!("the constructor `{}(…)`", qn(*name)))
        }
        // A constructor's type is written with its bracket, `counter[]` (§4.4): its name bare
        // is the instance.
        Some(Expr::TypeValue {
            head,
            pos_args,
            named_args,
        }) => constant(format!(
            "the type `{}{}`",
            qn(*head),
            if !(pos_args.is_empty() && named_args.is_empty()) {
                "[…]"
            } else if head.is_type_face() {
                "[]"
            } else {
                ""
            }
        )),
        // Empty argument lists make it a FIELD ACCESS, not a call — and reaching here at
        // all means its receiver is the unstable half: [`stable_receiver_path`] takes
        // every `.field` chain whose head is a name, so what is left is a projection off
        // a call or a constructor (`wrap(rep: k).rep`).
        Some(Expr::DotApply {
            name,
            pos_args,
            named_args,
            type_args,
            ..
        }) if pos_args.is_empty() && named_args.is_empty() && type_args.is_empty() => {
            field_path(kb.local_name_of(*name))
        }
        Some(Expr::DotApply { name, .. }) => {
            unnamed(format!("the call `.{}(…)`", kb.local_name_of(*name)))
        }
        Some(Expr::HoApply { .. }) => unnamed("an applied function value".to_owned()),
        Some(Expr::Const(_)) => unnamed("a literal".to_owned()),
        Some(Expr::Match { .. }) => choice("a `match` expression"),
        Some(Expr::If { .. }) => choice("an `if` expression"),
        Some(Expr::Let { .. }) => "a `let` expression, which names no resource itself. Pass the \
                                   place it evaluates to, a parameter or a field path off one"
            .to_owned(),
        // Loud rather than silent: an unnamed shape still reports, and says so.
        _ => unnamed("this argument expression".to_owned()),
    }
}

/// One of the three collection-literal forms a term encodes a literal in, as the author wrote
/// it ([`collection_literal`]).
struct CollectionLiteral {
    noun: &'static str,
    empty: &'static str,
    written: &'static str,
}

/// `head` as a collection literal — `[…]`, `{…}`, `(…)` — when it is one of the three reflect
/// forms, by the qualified name the canon reads ([`KnowledgeBase::nullary_name_canons_to_ref`]);
/// a user's own `entity ListLiteral` is an ordinary entity.
fn collection_literal(kb: &KnowledgeBase, head: Symbol) -> Option<CollectionLiteral> {
    if kb.nullary_name_canons_to_ref(head) {
        return None;
    }
    let qn = kb.qualified_name_of(head);
    [
        (dt::LIST_LITERAL, "list", "[]", "[…]"),
        (dt::SET_LITERAL, "set", "{}", "{…}"),
        (dt::TUPLE_LITERAL, "tuple", "()", "(…)"),
    ]
    .into_iter()
    .find(|(form, ..)| qn == dt::qualified(form))
    .map(|(_, noun, empty, written)| CollectionLiteral {
        noun,
        empty,
        written,
    })
}

/// WI-20260823-4GBQV — the SYMBOL at the HEAD of a `denoted` place (`denoted(Ref(c))` ⟹
/// `c`, `denoted(c.contents)` ⟹ `c`), on either carrier. `None` for a denoted carrying
/// something with no name at its head (a literal) and for a non-denoted type. The symbol
/// twin of [`denoted_name`], which reads the STRING a denoted carries.
///
/// THE HEAD AND NOT THE WHOLE PATH, because that is the resource: `Modify[c]` covers
/// `Modify[c.rep]` (WI-506 / proposal 037 §6.3), so the parameter a
/// field path is rooted at is the one an argument re-keys. Reading only the bare `Ref`
/// left `poke(d: Box) effects Modify[d.contents]` leaking `Modify[T = d.contents]` — the
/// callee's own parameter, through a spelling one segment longer than the check looked.
/// Found by `/code-review`.
fn denoted_place_head_sym<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    let TypeExtractor::Denoted(inner) = extract_type(kb, v) else {
        return None;
    };
    place_head_sym(kb, &inner)
}

/// The head symbol of the place a `denoted` carries (`inner`), on either carrier. See
/// [`denoted_place_head_sym`].
pub(super) fn place_head_sym(kb: &KnowledgeBase, inner: &Value) -> Option<Symbol> {
    match inner {
        Value::Term { id } => term_place_head_sym(kb, *id),
        Value::Node(occ) => occ_place_head_sym(occ),
        _ => None,
    }
}

/// The head symbol of a term-carried place path — `Ref(c)` / `Ident(c)`, the binder
/// reference `var_ref(name: Ref(c))`, or a `field_access` chain rooted at one. See
/// [`denoted_place_head_sym`].
///
/// NAMES THE FUNCTOR rather than descending into any application's first argument, which
/// is the same gate [`stable_receiver_path`] puts on its own `.field` descent. Ungated,
/// a `denoted` carrying an unrelated application would hand back that application's arg-0
/// head AS THE PLACE — reporting a resource nobody named, or swallowing a real leak behind
/// an arg-0 head that is not a parameter. No fixture reaches it (a `denoted` target should
/// only ever be a place path), so this is the loud-over-silent direction rather than a
/// live bug; `/code-review` raised it.
///
/// WI-20260923-N3W68 (#15) — THE SAME HEADS AS ITS OCCURRENCE TWIN [`occ_place_head_sym`],
/// which reads `Ident` and `VarRef` too; this read a `Ref` alone. The `var_ref` arm is that
/// twin's `Expr::VarRef` in its term spelling ([`KnowledgeBase::make_var_ref_term`], the
/// shape WI-552 emits for a binder). A head this declines is SKIPPED by
/// [`placeless_modify`] — "not a place at all" — so a gap here is a silent pass,
/// not a refusal. MEASURED unreachable before the arms: a probe on the declined shapes and
/// on the consumer's skip fired zero times across the workspace suite.
pub(super) fn term_place_head_sym(kb: &KnowledgeBase, id: TermId) -> Option<Symbol> {
    match kb.get_term(id) {
        Term::Ref(s) | Term::Ident(s) => Some(*s),
        Term::Fn {
            functor, pos_args, ..
        } if !pos_args.is_empty()
            && kb.try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS)) == Some(*functor) =>
        {
            term_place_head_sym(kb, pos_args[0])
        }
        Term::Fn {
            functor,
            named_args,
            ..
        } if kb.try_resolve_symbol("anthill.reflect.Expr.var_ref") == Some(*functor) => {
            var_ref_name_symbol(kb, named_args)
        }
        _ => None,
    }
}

/// The head symbol of an occurrence-carried place path. See [`denoted_place_head_sym`].
fn occ_place_head_sym(occ: &Rc<NodeOccurrence>) -> Option<Symbol> {
    leaf_var_ref(occ).or_else(|| match occ.as_expr()? {
        Expr::DotApply { receiver, .. } => occ_place_head_sym(receiver),
        _ => None,
    })
}


/// WI-400 increment C: build a projection type [`Value`] from a receiver path's segments
/// plus the projected `member`, mirroring the loader's two carriers
/// (`try_expr_carried_projection`): a single-segment receiver rides the ground
/// `Fn{ExprCarried, value: Ref(s), member: Ref(M)}` term; a compound receiver rides the
/// `TypeNode::ExprCarried` Node over a `DotApply` chain. `span` is the originating
/// annotation's span (the canonical receiver has no source span of its own); `owner` is
/// `None`.
pub(super) fn build_projection_from_segs(
    kb: &mut KnowledgeBase,
    segs: &[Symbol],
    member: Symbol,
    span: crate::span::SourceSpan,
) -> Value {
    let path = ValuePath::of(segs).expect("a projection receiver path is non-empty");
    build_projection_off(kb, path, member, span)
}

/// WI-20261003-P1PVT — a stable value PATH: a head and the fields read off it (`h`, `h.s`), the
/// receiver an unwritten slot's projection is taken off. It has a head, so it is never empty.
#[derive(Clone, Copy)]
pub(super) struct ValuePath<'a> {
    pub(super) head: Symbol,
    pub(super) fields: &'a [Symbol],
}

impl<'a> ValuePath<'a> {
    /// The path of one variable — a parameter, a binder.
    pub(super) fn var(head: Symbol) -> Self {
        ValuePath { head, fields: &[] }
    }

    /// The path a receiver's segments spell, head first; `None` for no segments.
    pub(super) fn of(segs: &'a [Symbol]) -> Option<Self> {
        let (head, fields) = segs.split_first()?;
        Some(ValuePath {
            head: *head,
            fields,
        })
    }
}

/// [`build_projection_from_segs`] over a [`ValuePath`].
pub(super) fn build_projection_off(
    kb: &mut KnowledgeBase,
    path: ValuePath<'_>,
    member: Symbol,
    span: crate::span::SourceSpan,
) -> Value {
    if path.fields.is_empty() {
        let receiver_term = kb.alloc(Term::Ref(path.head));
        return Value::term(kb.make_expr_carried(receiver_term, member));
    }
    let mut receiver = NodeOccurrence::new_expr(Expr::Ref(path.head), span, None);
    for &field in path.fields {
        receiver = NodeOccurrence::new_expr(
            Expr::DotApply {
                receiver,
                name: field,
                pos_args: Vec::new(),
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            span,
            None,
        );
    }
    Value::Node(kb.make_expr_carried_occ(receiver, member, span, None))
}

/// Every expression-carried projection in `ty`, as its receiver and member (`s.K` is `(s, K)`),
/// at any depth [`type_any_part`] walks.
pub(super) fn projections_in(kb: &KnowledgeBase, ty: &Value) -> Vec<(Value, Symbol)> {
    let found = std::cell::RefCell::new(Vec::new());
    type_any_part(kb, ty, &|te| match te {
        TypeExtractor::ExprCarried { value, member } => {
            found.borrow_mut().push((value.clone(), *member));
            None
        }
        _ => None,
    });
    found.into_inner()
}

/// WI-398: collect the receiver-head symbols of every expression-carried projection
/// (`ExprCarried`) in a type [`Value`] — the parameters this type PROJECTS. A single-ref
/// `s.M` contributes `s`; a compound `s.f.M` contributes the chain's bottom head `s`.
/// Carrier-agnostic (walks via [`extract_type`], so a `Value::Node` parameterized type
/// is descended too). Builds the cross-parameter dependency graph in
/// [`param_projection_cycle`].
pub(super) fn collect_projection_receivers(kb: &KnowledgeBase, ty: &Value, out: &mut Vec<Symbol>) {
    match extract_type(kb, ty) {
        TypeExtractor::ExprCarried { value, .. } => {
            if let Some(head) = receiver_path_head_sym(kb, &value) {
                out.push(head);
            }
        }
        TypeExtractor::Parameterized { bindings, .. } => {
            for (_, v) in &bindings {
                collect_projection_receivers(kb, v, out);
            }
        }
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders: _,
        } => {
            collect_projection_receivers(kb, &param, out);
            collect_projection_receivers(kb, &result, out);
            collect_projection_receivers(kb, &effects, out);
        }
        TypeExtractor::NamedTuple(fields) => {
            for (_, v) in &fields {
                collect_projection_receivers(kb, v, out);
            }
        }
        TypeExtractor::EffectsRows(e) => collect_projection_receivers(kb, &e, out),
        // WI-428: a rigid type-receiver projection has a TYPE subject, not a value
        // parameter — it contributes no cross-parameter dependency edge.
        TypeExtractor::RigidTypeProjection { .. }
        // A logical variable is a leaf and carries no receiver.
        | TypeExtractor::FlexVar { .. }
        | TypeExtractor::Skolem { .. }
        | TypeExtractor::Denoted(_)
        | TypeExtractor::SortRef(_)
        | TypeExtractor::TypeVar(_)
        | TypeExtractor::Nothing
        | TypeExtractor::Error => {}
        // WI-1083: the receivers a ∀ projects are its body's — quantifying a type
        // hides no projection, and `value_contains_projection` above descends the same
        // child, so the gate and the collector agree on what they can see.
        // WI-20260904-50B2K part (c): the CONTEXT's receivers are collected with the
        // body's — the sibling of the two predicates above, and one owner of the answer.
        TypeExtractor::PolyType { context, body, .. } => {
            collect_projection_receivers(kb, &body, out);
            for c in &context {
                collect_projection_receivers(kb, c, out);
            }
        }
    }
}

/// WI-398: detect a cyclic CROSS-PARAMETER projection in an operation signature. Param
/// `q` depends on param `p` when `q`'s declared type projects `p` via an `ExprCarried`
/// receiver (`q: p.M`, `q: p.f.M`). The synthesis order is a topological order of those
/// edges; a cycle (`f(a: b.T, b: a.T)`, or the length-1 self-projection `f(a: a.T)`) has
/// NO synthesis order, so the signature is ill-formed — a loud error at LOAD per the
/// projection's definitional content (design path-dependent-types.md §6, WI-398).
/// Returns the cyclic parameter symbols (in cycle order) when the dependencies form a
/// cycle, else `None`.
pub(crate) fn param_projection_cycle(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
) -> Option<Vec<Symbol>> {
    // Fast path: no parameter type carries a projection ⇒ no edges ⇒ no cycle.
    if !params.iter().any(|(_, t)| value_contains_projection(kb, t)) {
        return None;
    }
    let sym_to_idx: HashMap<Symbol, usize> = params
        .iter()
        .enumerate()
        .map(|(i, (s, _))| (*s, i))
        .collect();
    // prereqs[q] = the param indices q's type projects (its receivers that are params).
    let mut prereqs: Vec<Vec<usize>> = vec![Vec::new(); params.len()];
    for (q, (_, ty)) in params.iter().enumerate() {
        let mut recv: Vec<Symbol> = Vec::new();
        collect_projection_receivers(kb, ty, &mut recv);
        for r in recv {
            if let Some(&p) = sym_to_idx.get(&r) {
                if !prereqs[q].contains(&p) {
                    prereqs[q].push(p);
                }
            }
        }
    }
    // DFS cycle detection (0 = unvisited, 1 = on the current path, 2 = done).
    let mut color = vec![0u8; params.len()];
    let mut stack: Vec<usize> = Vec::new();
    for start in 0..params.len() {
        if color[start] == 0 {
            if let Some(cycle) = dfs_projection_cycle(start, &prereqs, &mut color, &mut stack) {
                return Some(cycle.into_iter().map(|i| params[i].0).collect());
            }
        }
    }
    None
}

/// DFS helper for [`param_projection_cycle`]: returns the cycle (param indices in path
/// order) when a back-edge to a node already on the current path is found.
fn dfs_projection_cycle(
    u: usize,
    prereqs: &[Vec<usize>],
    color: &mut [u8],
    stack: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    color[u] = 1;
    stack.push(u);
    for &v in &prereqs[u] {
        if color[v] == 1 {
            // Back-edge to a node on the current path: the cycle is the stack suffix
            // from v's first occurrence onward.
            let pos = stack
                .iter()
                .position(|&x| x == v)
                .expect("on-path node is on the stack");
            return Some(stack[pos..].to_vec());
        }
        if color[v] == 0 {
            if let Some(cycle) = dfs_projection_cycle(v, prereqs, color, stack) {
                return Some(cycle);
            }
        }
    }
    stack.pop();
    color[u] = 2;
    None
}

/// WI-376: replace every expression-carried projection (`s.T` / `s.Self`) in a type
/// [`Value`] by projecting the RECEIVER param's argument type. `arg_types` maps each
/// operation parameter symbol to the inferred type of the argument bound to it (built
/// in [`check_apply_iter`]'s argument loops). This is the synthesis-time discharge of
/// the projection constraint — the arguments are already synthesized, so the receiver's
/// static type is known. A projection whose receiver is not an argument-bound
/// parameter, names a member the receiver's concrete sort does not declare, or whose
/// member is not concretely known (a bare / abstract receiver), is a loud
/// [`TypeError`] — never a silent fresh var, which would unsoundly absorb any demand
/// downstream. Non-projection types pass through unchanged.
///
/// ONE WALK, ON ANY CARRIER (WI-20260929-0RP29) — see [`eliminate_in`]. The gate is
/// load-bearing, not only the >99% fast path: the walk re-keys a `denoted` BESIDE a
/// projection (WI-481), and a type the gate turns away is re-keyed by the caller instead —
/// `check_apply_iter`'s return re-key and the WI-606 fallback's each ask this same predicate
/// of the DECLARED type, so one of the two re-keys it. Walking a projection-free type here as
/// well would re-key it twice, which a permuted self-call turns back into the callee's names.
pub(super) fn eliminate_type_projections(
    kb: &mut KnowledgeBase,
    ty: &Value,
    arg_types: &HashMap<Symbol, Value>,
    receivers: Receivers<'_>,
    arg_syms: Option<&HashMap<Symbol, Symbol>>,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<Value, TypeError> {
    Discharge {
        arg_syms,
        denoted_syms: arg_syms,
        ..Discharge::new(arg_types, receivers, ctx, span)
    }
    .eliminate(kb, ty)
}

/// `ty` with each projection off a name a `let` bound to a written type read as the member of
/// the sort it denotes — `dd.T` under `let dd = D` is `D.T` ([`denoted_member_type`]) — and every
/// other projection as it is written. A body site reads a binder's annotation through it before
/// anything reads the annotation's projections off the receivers' types: the type of `dd` is
/// `Type`, which has no member `T`. `scope` is where the annotation is written
/// ([`written_scope`]).
pub(super) fn read_denoted_projections(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    scope: ScopeId,
    ty: &Value,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<Value, TypeError> {
    if !env.has_type_denotations() {
        return Ok(ty.clone());
    }
    Discharge {
        denotations: Some((env, scope)),
        ..Discharge::new(&env.var_bindings, Receivers::Own(Some(env)), ctx, span)
    }
    .eliminate(kb, ty)
}

/// `ty`, an annotation written in a body, with each projection read where it is written: off a
/// name that denotes a sort as that sort's member ([`read_denoted_projections`], in the scope
/// `at`'s text is written in — [`written_scope`]), a let-aliased receiver as the path it names,
/// at any depth of the annotation ([`project_expr_carried`], WI-20261103-FV92R), and every
/// other one off its receiver's type in scope. A projection that does not read is the refusal,
/// reported at `at`. `at` is the expression that writes the annotation where there is one — a
/// `let`, a lambda: a pattern's annotation carries no rewrite's origin of its own
/// ([`NodeOccurrence::rewritten_by`]).
///
/// THE BODY'S ONE READING of a written annotation: a `let`'s, a lambda's parameter and a pattern
/// binder's go through it, so the type a lambda threads into its parameter's pattern is the type
/// the binder check reads off the same annotation. WI-20261103-SG16K: the lambda's read the
/// denoted names alone, and under `x: Leaf[E = Int64]` compared its `List[T = x.E]` with the
/// binder's `List[T = Int64]` and refused. A projection off a value typed by a type-var of the spec
/// the body is written in reads as this instance's member here as at a sibling call
/// (`this_instance_member`, in [`project_off_receiver`]; WI-20261103-95S43).
pub(super) fn read_written_annotation(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    ty: &Value,
    ctx: &TypeErrorContext,
    at: &NodeOccurrence,
) -> Result<Value, TypeError> {
    read_written_annotation_with(kb, env, ty, ctx, at, None)
}

/// How [`read_written_annotation_with`] reads a projection off a binder of a lambda's list whose
/// binders project one another ([`read_list_in_order`], WI-20261121-XS9YD).
#[derive(Clone, Copy)]
pub(super) enum SiblingReading<'r> {
    /// The body's: off the binder's type in `env`, a member this reading answers tried first
    /// ([`ProjectionReading`]) — the member read off a sibling's type as written.
    Body(ProjectionReading<'r>),
    /// The lambda's own type's: left as it is, the lambda's arrow's own projection, read where
    /// the lambda is applied at that application's arguments ([`ArrowBinders`]), as an
    /// operation's parameter `b: a.L` is read where the operation is called.
    Own(&'r ArrowBinders<'r>),
}

/// [`read_written_annotation`], with a lambda list's projections off its own binders read as
/// `siblings` says.
pub(super) fn read_written_annotation_with(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    ty: &Value,
    ctx: &TypeErrorContext,
    at: &NodeOccurrence,
    siblings: Option<SiblingReading<'_>>,
) -> Result<Value, TypeError> {
    let span = Some(at.span.span);
    let scope = written_scope(kb, env, at);
    let ty = read_denoted_projections(kb, env, scope, ty, ctx, span)?;
    let (reading, bound) = match siblings {
        None => (None, None),
        Some(SiblingReading::Body(reading)) => (Some(reading), None),
        Some(SiblingReading::Own(binders)) => (None, Some(binders)),
    };
    Discharge {
        reading,
        bound,
        ..Discharge::new(&env.var_bindings, Receivers::Own(Some(env)), ctx, span)
    }
    .eliminate(kb, &ty)
}

/// WI-20261003-P1PVT — WHOSE NAMES a projection's receivers are, which decides what names the
/// open slots of a field path ([`field_type_at_path`]). Each discharge says, because the two
/// differ exactly where a path's head is re-keyed to nothing: in a body that head is the body's
/// own variable, at a call it is the callee's, which names nothing the caller holds.
///
/// Where the discharge has the body (or the call), a path's field read is KEPT in its record
/// ([`PathOpenings`]), so this reading and every other of the path agree; without one, it opens
/// afresh — a declaration has no body, and two compared by the member rule share the
/// comparison's.
#[derive(Clone, Copy)]
pub(super) enum Receivers<'a> {
    /// A body's or a declaration's own variables: a path is named as written, read through the
    /// body's `let` aliases (`let t = h` makes `t.s.E` `h.s.E`) and kept in the body's record.
    Own(Option<&'a TypingEnv>),
    /// A call's: the callee's parameters. A path is the argument's, re-keyed as a neutral is
    /// ([`rekeyed_neutral`]), and kept in the calling body's record; off an argument that is no
    /// path the slot opens to a rigid of the call's own, as a read off a call's result does —
    /// one for every reading of the call. Kept callee-keyed, a self-recursive `run2(mk_int(),
    /// v, n - 1)` passed the caller's `v: h.s.T` for `mk_int()`'s, the callee's `h` being the
    /// caller's own, and ran `inc` on a `String` (MEASURED).
    Call(Option<CallRecords<'a>>),
    /// The member rule's: a spec operation's parameters and its member's, compared position by
    /// position. A path is named as written — the member's in the spec's names — and kept in the
    /// comparison's record ([`ComparedOpenings`]), so a slot nested in a field path is one
    /// unknown on both sides.
    Compared(&'a ComparedOpenings),
}

/// The records a call's readings keep a field path's opening in ([`Receivers::Call`]).
#[derive(Clone, Copy)]
pub(super) struct CallRecords<'a> {
    /// The calling body: a path re-keyed to an argument's is the caller's.
    pub(super) caller: &'a TypingEnv,
    /// The call's own, for a path off an argument that is no path, keyed by the callee's.
    pub(super) call: &'a PathOpenings,
}

/// WI-20260929-0RP29 — a caller's own reading of a projection — given its receiver, the
/// receiver's type and the member — tried before the walk's own ([`project_type_member`]): `Some`
/// is the member's type, `None` defers to the walk's. Its readers:
///  * the declaration rule and a call's parameters, off a receiver whose type the caller knows to
///    stand for EVERY type its slots admit — a carrier instance whose parameters are rigids, any
///    type — where the call's reading takes a member resting on one for unknown and keeps it
///    neutral;
///  * a lambda's list, a member off a sibling read off the sibling's type as written where the
///    body holds it closed, by a lookup of readings made before ([`SiblingReading::Body`],
///    WI-20261121-XS9YD).
pub(super) type ProjectionReading<'r> =
    &'r dyn Fn(&mut KnowledgeBase, &Value, &Value, Symbol) -> Option<Value>;

/// The call a projection is discharged against, and where a refusal is reported — the options of
/// [`eliminate_type_projections`]' one walk. [`Discharge::new`] sets the receivers' types and
/// where to report; a caller sets what else it re-keys or reads by struct update and calls
/// [`Discharge::eliminate`].
pub(super) struct Discharge<'a> {
    pub(super) arg_types: &'a HashMap<Symbol, Value>,
    /// Whose names the receivers are ([`Receivers`]).
    pub(super) receivers: Receivers<'a>,
    /// A single-ref projection receiver's re-key (WI-459): caller variables.
    pub(super) arg_syms: Option<&'a HashMap<Symbol, Symbol>>,
    /// A `denoted`'s re-key (WI-481) — for a PARAMETER type the call's EFFECT re-key, a field
    /// path's head included (`Modify[p]` over `h.cell` is `Modify[h]`, WI-506). One
    /// simultaneous substitution with the receivers': re-keying an eliminated type a second
    /// time renamed a self-recursive call's labels twice, its caller variables being the
    /// callee's own parameters (`Modify[q]` → `Modify[p]` → `Modify[h]`, MEASURED).
    pub(super) denoted_syms: Option<&'a HashMap<Symbol, Symbol>>,
    /// A `denoted` in an ARROW'S ROW, where it differs from `denoted_syms`: a returned
    /// callback's row is an effect position and takes the field paths' heads, where the rest of
    /// a return keeps its paths ([`ArgPlaces::heads`]). In this same pass, for the same reason.
    pub(super) row_syms: Option<&'a HashMap<Symbol, Symbol>>,
    /// A neutral receiver's re-key to a whole VALUE PATH (`w.st`, or a `let` alias read as what
    /// it names), before `arg_syms`'s single variable ([`rekeyed_neutral`]).
    pub(super) arg_paths: Option<&'a HashMap<Symbol, Vec<Symbol>>>,
    /// The parameters the call hands `some(arg)`, with the field the argument is at in each
    /// ([`wrapped_arg_params`]): both re-keys above reach one only through that field.
    pub(super) wrapped: Option<&'a HashMap<Symbol, Symbol>>,
    /// The witnesses the call NAMES in a bracket (`Holder.get[Holder = BoxHolderA](…)`): a
    /// projection a witness lends is read from the one the call names, not by the agreement of
    /// every witness covering the receiver ([`witnesses_lend_member`]).
    pub(super) selections: &'a [InstanceSelection],
    /// A caller's reading of a projection, tried before the call's ([`ProjectionReading`]).
    pub(super) reading: Option<ProjectionReading<'a>>,
    /// The body whose `let`s bound names to written types, and the scope its text is written
    /// in: this discharge reads a projection off such a name as the denoted sort's member
    /// ([`denoted_member_type`]) and leaves every other projection as it is
    /// ([`read_denoted_projections`]).
    pub(super) denotations: Option<(&'a TypingEnv, ScopeId)>,
    /// The parameters of the arrows the walk is inside ([`ArrowBinders`]).
    pub(super) bound: Option<&'a ArrowBinders<'a>>,
    /// Is a projection off a receiver `arg_types` does not hold left as it is? An application
    /// of a function value reads its own parameters only ([`ApplicationPlaces::read_at_arguments`]);
    /// a projection off a name of the caller's is the caller's.
    pub(super) others_kept: bool,
    /// How a provision's effect-row binding reads at a receiver ([`RowReading`]).
    pub(super) rows: RowReading,
    pub(super) ctx: &'a TypeErrorContext,
    pub(super) span: Option<Span>,
}

/// The parameters of the arrows an elimination walk is inside, innermost first. A projection
/// off one (`x.E` in `(x: Box, y: x.E) -> x.E`) is the arrow's own: it is read where the arrow
/// is applied, at that application's arguments, and crosses this walk as it is.
#[derive(Clone, Copy)]
pub(super) struct ArrowBinders<'a> {
    syms: &'a [Symbol],
    outer: Option<&'a ArrowBinders<'a>>,
}

impl<'a> ArrowBinders<'a> {
    /// The binders of one arrow, inside none: a lambda's list, read as its own arrow's
    /// ([`SiblingReading::Own`]).
    pub(super) fn of(syms: &'a [Symbol]) -> Self {
        ArrowBinders { syms, outer: None }
    }

    fn binds(&self, sym: Symbol) -> bool {
        self.syms.contains(&sym) || self.outer.is_some_and(|o| o.binds(sym))
    }
}

impl<'a> Discharge<'a> {
    /// Projections read off `arg_types`, whose names are `receivers`', nothing re-keyed,
    /// refusals reported at `ctx`/`span`.
    pub(super) fn new(
        arg_types: &'a HashMap<Symbol, Value>,
        receivers: Receivers<'a>,
        ctx: &'a TypeErrorContext,
        span: Option<Span>,
    ) -> Self {
        Discharge {
            arg_types,
            receivers,
            arg_syms: None,
            denoted_syms: None,
            row_syms: None,
            arg_paths: None,
            wrapped: None,
            selections: &[],
            reading: None,
            denotations: None,
            bound: None,
            others_kept: false,
            rows: RowReading::Ground,
            ctx,
            span,
        }
    }

    /// `ty` with its projections eliminated — `ty` itself when it holds none (the gate, see
    /// [`eliminate_type_projections`]).
    pub(super) fn eliminate(&self, kb: &mut KnowledgeBase, ty: &Value) -> Result<Value, TypeError> {
        if !value_contains_projection(kb, ty) {
            return Ok(ty.clone());
        }
        Ok(eliminate_in(kb, ty, self)?.unwrap_or_else(|| ty.clone()))
    }

    fn refuse(&self, msg: &str) -> TypeError {
        projection_type_error(self.ctx, self.span, msg)
    }
}

/// WI-20260929-0RP29 — THE elimination walk. Each form is read through [`extract_type`], so
/// a term, an occurrence and an entity spine are walked by the same code; its children are
/// eliminated; and it is rebuilt only when one changed — `None` when `ty` comes back as it
/// was, so an unchanged subtree keeps its term or its occurrence as it is.
///
/// A REBUILT FORM TAKES THE CARRIER ITS KIND HAS, and nothing is converted to get there. An
/// application or a named tuple goes through its carrier-choosing builder
/// (`parameterized_value`, `named_tuple_value`): hash-consed while closed, since a closed
/// application is an index key (WI-470's scope), an occurrence the moment a child is one. An
/// arrow, an effect row, an effect-expression node and a ∀ are rebuilt as OCCURRENCES — the
/// representation note: hash-consing is for persistent shared structure, not binders; WI-470
/// already mints every inferred arrow as one. The loader still mints a declared ground arrow
/// or row as a term, so a rebuilt form and its written twin can sit on different carriers,
/// and that is the READERS' concern, not this walk's: every consumer reads through `TermView`
/// (the type join combines an occurrence binding like a term one; the printer renders both
/// alike in type context), and one that did not was a defect of its own (MEASURED: the join
/// refused two branches carrying the same rebuilt arrow).
///
/// It replaces a walk per carrier, and the split was the bug. The term half walked
/// `Term::Fn` and answered a `TermId`, so a projection nested in a term-carried type that
/// grounded to a type the term store does not hold — `xs.T` over `xs: List[T = Buf[T =
/// Int64, N = 3]]` is the occurrence-carried `Buf[…, N = 3]` (a type holding a VALUE,
/// WI-477) — was refused "resolved to a non-term carrier": `List.splitFirst(xs)`'s
/// `Option[Pair[A = xs.T, …]]` failed where the top-level `-> xs.T` ran, and the `N = Bool`
/// twin ran everywhere. The occurrence half (WI-460/714/1083) rebuilt every form by hand
/// beside it, and an entity-carried type took neither and passed through un-eliminated.
///
/// Carried over from those halves, each at the form that owns it:
/// * a single-ref projection's receiver is RE-KEYED to the caller's argument (WI-459) —
///   [`project_expr_carried`];
/// * a `denoted` beside a projection is re-keyed through `arg_syms` (WI-481);
/// * a projection in a `PolyType` CONTEXT is refused, not rewritten (WI-20260904-50B2K (c)).
///
/// Every child is walked, not only projection-bearing ones: the gate
/// ([`eliminate_type_projections`]) asks once, and a `denoted` SIBLING of a projection must
/// still be reached for its re-key.
fn eliminate_in(
    kb: &mut KnowledgeBase,
    ty: &Value,
    cx: &Discharge,
) -> Result<Option<Value>, TypeError> {
    let (sp, owner) = site_of(ty);
    match extract_type(kb, ty) {
        TypeExtractor::ExprCarried { value, .. }
            if receiver_path_head_sym(kb, &value).is_some_and(|head| {
                cx.bound.is_some_and(|b| b.binds(head))
                    || (cx.others_kept && !cx.arg_types.contains_key(&head))
            }) =>
        {
            Ok(None)
        }
        TypeExtractor::ExprCarried { value, member } => match cx.denotations {
            Some((env, scope)) => {
                denoted_member_type(kb, env, scope, &value, member, cx.ctx, cx.span).transpose()
            }
            None => project_expr_carried(kb, &value, member, cx),
        },
        TypeExtractor::RigidTypeProjection { .. } if cx.denotations.is_some() => Ok(None),
        // WI-428: a rigid type-receiver projection (`P.Key` / `MemStore.Key`) — validated
        // and δ-grounded (or kept as the rigid neutral) against the declaring sort's
        // `requires` chain / the subject's own manifest bindings; no `arg_types` receiver
        // lookup (the subject is a TYPE, not a value parameter).
        TypeExtractor::RigidTypeProjection {
            sort,
            subject,
            member,
        } => Ok(
            match resolve_rigid_projection(kb, sort, &subject, member, cx.ctx, cx.span)? {
                ProjResult::Grounded(v) => Some(v),
                ProjResult::Neutral => None,
            },
        ),
        // `extract_type` reads ANY head with named arguments as an application: a spec view
        // and an effect-expression node are told apart here.
        TypeExtractor::Parameterized { base, bindings } if is_sort_view_functor(kb, base) => {
            eliminate_spec_view(kb, ty, bindings, cx)
        }
        TypeExtractor::Parameterized { base, bindings } => match kb.effect_ctor(base) {
            Some(form) => eliminate_effect_expr(kb, ty, form, sp, owner, cx),
            None => {
                let Some(bindings) = eliminate_named(kb, bindings, cx)? else {
                    return Ok(None);
                };
                sort_application(kb, base, &bindings, sp, owner, cx).map(Some)
            }
        },
        // WI-714: the named tuple's fields — the two-row `join` lambda's `(c: r1.T, q: r2.T)`.
        TypeExtractor::NamedTuple(fields) => {
            let Some(fields) = eliminate_named(kb, fields, cx)? else {
                return Ok(None);
            };
            Ok(Some(named_tuple_value(kb, &fields, sp, owner)))
        }
        // WI-460: a callback arrow's parameter — `(x: s.T) -> Bool @ {EffP, -Modify[x]}`.
        // The arrow keeps its own binders — the re-keys here are the callee's parameters,
        // never the arrow's own places, and a projection off one is left as it is
        // ([`ArrowBinders`]). Its ROW takes `row_syms` where the caller hands one.
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let own: Vec<Symbol> = binders
                .as_ref()
                .map(|b| binder_list_places(kb, b).into_iter().flatten().collect())
                .unwrap_or_default();
            let scope = ArrowBinders { syms: &own, outer: cx.bound };
            let cx = &Discharge {
                bound: if own.is_empty() { cx.bound } else { Some(&scope) },
                ..*cx
            };
            let Some(rows) = cx.row_syms else {
                let Some([p, r, e]) =
                    eliminate_to_children(kb, [param, result, effects], sp, owner, cx)?
                else {
                    return Ok(None);
                };
                return Ok(Some(Value::Node(
                    kb.make_arrow_occ(p, r, e, binders, sp, owner),
                )));
            };
            let row_cx = Discharge {
                denoted_syms: Some(rows),
                ..*cx
            };
            let pr = eliminate_children(kb, &[param.clone(), result.clone()], cx)?;
            let e = eliminate_in(kb, &effects, &row_cx)?;
            if pr.is_none() && e.is_none() {
                return Ok(None);
            }
            let (p, r) = match pr {
                Some(pr) => (pr[0].clone(), pr[1].clone()),
                None => (param, result),
            };
            let e = e.unwrap_or(effects);
            Ok(Some(arrow_value(kb, &p, &r, &e, binders, sp, owner)))
        }
        TypeExtractor::EffectsRows(expr) => {
            let Some([e]) = eliminate_to_children(kb, [expr], sp, owner, cx)? else {
                return Ok(None);
            };
            Ok(Some(Value::Node(kb.make_effects_rows_occ(e, sp, owner))))
        }
        // WI-1083: eliminate inside the quantified body and REBUILD the ∀ — the eta arrow of
        // a member whose signature projects its receiver (`mapElems(xs: List, f: (x: xs.T) ->
        // Dst)`) carries projections under the binders. Elimination rewrites TYPES, never
        // binders, so the binder list crosses unchanged.
        TypeExtractor::PolyType { context, body, .. } => {
            // WI-20260904-50B2K part (c): the CONTEXT crosses unchanged, which is correct
            // only while it holds no projection — a constraint is a type, and one inside it
            // would need eliminating exactly as the body's does. The question is whether the
            // context HOLDS a projection, not whether it is non-empty: the body alone can
            // route a ∀ here, and a projection-free context beside it is fine.
            if context.iter().any(|c| value_contains_projection(kb, c)) {
                return Err(cx.refuse(
                    "a type projection sits in a `PolyType` context, which the elimination \
                     does not yet rewrite (WI-20260904-50B2K part (c))",
                ));
            }
            let Some([b]) = eliminate_to_children(kb, [body], sp, owner, cx)? else {
                return Ok(None);
            };
            let binders = required_child(kb, ty, "binders", cx)?;
            // A ∀ without a `context` reads as the empty one (`extract_type`), and is rebuilt
            // with the empty one every producer writes.
            let context = view_child_value(kb, ty, "context")
                .unwrap_or_else(|| crate::kb::load::build_value_list(kb, Vec::new()));
            Ok(Some(Value::Node(
                kb.make_poly_type_occ(binders, context, b, sp, owner),
            )))
        }
        // A `denoted` value-in-type (`Modify[c]`) carries no type projection, but it DOES
        // carry a callee-parameter reference by VALUE. WI-481: re-key it to the caller's
        // argument via `arg_syms` — the very rewrite the projection-free return path applies
        // at the call site (`substitute_ref_syms_value`, on either carrier) — so a `Modify[p]`
        // beside a projection in a MIXED return (`Strm[T = s.T, E = {Modify[p]}]`) is re-keyed
        // here too, not left bearing the callee's `p`. No projection inside ⇒ no neutral
        // receiver to corrupt. A re-key that renamed nothing is no change.
        TypeExtractor::Denoted(_) => {
            let Some(map) = cx.denoted_syms else {
                return Ok(None);
            };
            let v = substitute_ref_syms_value(kb, ty, map);
            Ok((!views_structurally_equal(kb, &v, ty)).then_some(v))
        }
        // A projection head whose receiver or member does not read. The gate reads such a
        // head as no projection at all, so it is reached only as a CHILD of a type that holds
        // a well-formed one — and refused there rather than passed through un-eliminated.
        TypeExtractor::Error
            if matches!(
                type_head(kb, ty),
                TypeHead::ExprCarried | TypeHead::RigidProjection
            ) =>
        {
            Err(cx.refuse(
                "a type projection whose receiver or member does not read (malformed carrier)",
            ))
        }
        TypeExtractor::SortRef(_)
        | TypeExtractor::TypeVar(_)
        | TypeExtractor::FlexVar { .. }
        | TypeExtractor::Skolem { .. }
        | TypeExtractor::Nothing
        | TypeExtractor::Error => Ok(None),
    }
}

/// WI-20260929-0RP29 — a SPEC VIEW (`SortView(Desc)[T = x.E]`, a `requires` entry's spec)
/// with its projections eliminated. It is no type: [`extract_type`] reads it as an
/// application of `SortView` and drops its positional `sort` slot, and rebuilding it as one
/// left `SortView[T = Red]`, a requirement naming no spec — no dictionary was built for it and
/// eval died `__req_desc not bound` (the four WI-20260909-S8CBV rows, MEASURED). The slot is
/// read and kept here.
///
/// IT IS REBUILT ON ITS CHILDREN'S CARRIERS, as every other form is: the term it was while
/// each child is one, and an entity the moment a child rides an occurrence (`fn_value`). Every
/// reader of a spec takes its bindings through the view ([`unwrap_spec_view_value`]), and the
/// dispatch goal the spec becomes holds each binding on its carrier, so a binding that holds a
/// value reaches the goal as it is. A requirement that lost such a binding demanded nothing,
/// and a caller's `requires` at ANY binding covered it — a wrong dictionary (MEASURED,
/// `wi_0rp29_nested_projection_value_in_type_test`). `fn_value` keeps the bindings in the
/// order they were read: a binding named `sort` (the view's one declared field) is not moved
/// to the front, the canonicalization SortView bindings deliberately skip (WI-498).
///
/// Lowered to a term again where every child has one, it answers every reader the same
/// (MEASURED: no row moves either way). What the carrier changes is what is refused: a
/// child with no term form rides the view, where lowering had nowhere to put it.
fn eliminate_spec_view(
    kb: &mut KnowledgeBase,
    ty: &Value,
    bindings: Vec<(Symbol, Value)>,
    cx: &Discharge,
) -> Result<Option<Value>, TypeError> {
    let ViewHead::Functor {
        functor,
        pos_arity,
        ..
    } = ty.head(kb)
    else {
        return Err(cx.refuse("a spec view has no head (malformed carrier)"));
    };
    let mut children: Vec<Value> = (0..pos_arity)
        .map(|i| ty.pos_arg(kb, i).map(|item| view_item_value(&item)))
        .collect::<Option<_>>()
        .ok_or_else(|| {
            cx.refuse("a spec view's positional slot does not read (malformed carrier)")
        })?;
    let (labels, values): (Vec<Symbol>, Vec<Value>) = bindings.into_iter().unzip();
    children.extend(values);
    let Some(mut children) = eliminate_children(kb, &children, cx)? else {
        return Ok(None);
    };
    let named: Vec<(Symbol, Value)> = labels
        .into_iter()
        .zip(children.split_off(pos_arity))
        .collect();
    Ok(Some(kb.fn_value(functor, children, named)))
}

/// WI-20260929-0RP29 — an `EffectExpression` node (`{s.E, Error[EmptyStream]}` nested in a
/// type, `s.E` grounding to `{Modify[p]}`), its children eliminated and the node rebuilt as an
/// occurrence. A `merge`'s halves, a label and a tail all go back through [`eliminate_in`]. A
/// `guarded` node's guard holds goals, not types: it crosses as it is, on whichever carrier it
/// rides — every reader of the node's guard takes it as a `Value` — and a projection in it is
/// refused whether or not the label changes.
///
/// A PRESENT LABEL OR AN OPEN TAIL THAT GROUNDS TO A WHOLE ROW IS SPLICED: the loader folds a
/// projection written as a row atom (`{s.E, L}`, an arrow's `@ s.E`) as `present(label:
/// s.E)`, and `s.E` grounds to a row (`{Error[Foo]}`), whose expression then stands where the
/// atom stood so the enclosing row stays flat. Kept as the label, it nested a row in a row,
/// which unification does not flatten — passing `relay(foo_stream(p))` to a parameter written
/// `Strm[E = {Error[Foo], Error[EmptyStream]}]` was refused (MEASURED). A GUARDED or ABSENT
/// atom that grounds to a row DISTRIBUTES over it ([`distribute_atom_over_row`]): `{s.E :- g}`
/// is each atom of the row under `g`, `-s.E` the absence of each. Nested, the guarded row was
/// counted undeclared (`{Error[T = Foo]}` against a caller declaring `Error[Foo]`), and the
/// absence of a row was no absence at all — a callback typed `@ {EffP, -s.E}` accepted a lambda
/// raising `s.E`'s error (MEASURED, both).
fn eliminate_effect_expr(
    kb: &mut KnowledgeBase,
    ty: &Value,
    form: EffectCtor,
    sp: crate::span::SourceSpan,
    owner: Option<Symbol>,
    cx: &Discharge,
) -> Result<Option<Value>, TypeError> {
    // The one child a label- or tail-holding node has, eliminated — `None` when unchanged.
    let only = |kb: &mut KnowledgeBase, key: &str| -> Result<Option<Value>, TypeError> {
        let child = required_child(kb, ty, key, cx)?;
        Ok(eliminate_children(kb, &[child], cx)?
            .map(|mut vs| vs.pop().expect("one child in, one out")))
    };
    let node = match form {
        EffectCtor::Merge => {
            let halves = [
                required_child(kb, ty, "left", cx)?,
                required_child(kb, ty, "right", cx)?,
            ];
            let Some([left, right]) = eliminate_to_children(kb, halves, sp, owner, cx)? else {
                return Ok(None);
            };
            EffectExprNode::Merge { left, right }
        }
        EffectCtor::Open | EffectCtor::Present => {
            let key = if matches!(form, EffectCtor::Open) {
                "tail"
            } else {
                "label"
            };
            let Some(v) = only(kb, key)? else {
                return Ok(None);
            };
            // A child that grounded to a whole row is that row's expression (see the doc).
            if let Some(expr) = effects_rows_inner(kb, &v) {
                return child_type_value(kb, expr, cx).map(Some);
            }
            let c = value_to_type_child_at(kb, &v, sp, owner);
            if matches!(form, EffectCtor::Open) {
                EffectExprNode::Open { tail: c }
            } else {
                EffectExprNode::Present { label: c }
            }
        }
        // Nullary: no child to eliminate.
        EffectCtor::EmptyRow => return Ok(None),
        // An absent or guarded atom is placed over its label, or over each atom of the row the
        // label grounded to ([`distribute_atom_over_row`]).
        EffectCtor::Absent => {
            let Some(label) = only(kb, "label")? else {
                return Ok(None);
            };
            let row = effects_rows_inner(kb, &label).unwrap_or(label);
            let absent = |c: TypeChild| EffectExprNode::Absent { label: c };
            return distribute_atom_over_row(kb, &row, &absent, sp, owner, cx).map(Some);
        }
        EffectCtor::Guarded => {
            let guard = required_child(kb, ty, "guard", cx)?;
            if value_contains_projection(kb, &guard) {
                return Err(cx.refuse(
                    "a type projection sits in an effect guard, which holds goals and is not \
                     rewritten",
                ));
            }
            let Some(label) = only(kb, "label")? else {
                return Ok(None);
            };
            let row = effects_rows_inner(kb, &label).unwrap_or(label);
            let guarded = |c: TypeChild| EffectExprNode::Guarded {
                label: c,
                guard: guard.clone(),
            };
            return distribute_atom_over_row(kb, &row, &guarded, sp, owner, cx).map(Some);
        }
    };
    Ok(Some(Value::Node(NodeOccurrence::new_effect_expr(
        node, sp, owner,
    ))))
}

/// WI-20260929-0RP29 — a row expression with each of its atoms placed under `atom` (a guard
/// over it, or its absence): how a guarded or absent atom distributes over the row its label
/// grounded to ([`eliminate_effect_expr`]). The row's `merge` spine is kept and the empty row
/// stays empty. An OPEN tail is followed: one bound to a row is that row (the loader writes a
/// row parameter inside braces as `open(EC)`, so `E = {EC}` at `EC = {}` grounds `s.E` to `{
/// {} }`), and a row VARIABLE is placed as an atom (`R :- g`, `-R` — what `E = R` builds). An
/// atom already guarded or absent has no reading under another guard or absence here, and is
/// refused rather than left nested, which read as something else.
fn distribute_atom_over_row(
    kb: &mut KnowledgeBase,
    expr: &Value,
    atom: &dyn Fn(TypeChild) -> EffectExprNode,
    sp: crate::span::SourceSpan,
    owner: Option<Symbol>,
    cx: &Discharge,
) -> Result<Value, TypeError> {
    let node = |node: EffectExprNode| Value::Node(NodeOccurrence::new_effect_expr(node, sp, owner));
    match kb.effect_ctor_of(expr) {
        Some(EffectCtor::EmptyRow) => Ok(expr.clone()),
        Some(EffectCtor::Merge) => {
            let left = required_child(kb, expr, "left", cx)?;
            let right = required_child(kb, expr, "right", cx)?;
            let left = distribute_atom_over_row(kb, &left, atom, sp, owner, cx)?;
            let right = distribute_atom_over_row(kb, &right, atom, sp, owner, cx)?;
            Ok(node(EffectExprNode::Merge {
                left: value_to_type_child_at(kb, &left, sp, owner),
                right: value_to_type_child_at(kb, &right, sp, owner),
            }))
        }
        Some(EffectCtor::Present) => {
            let label = required_child(kb, expr, "label", cx)?;
            let label = value_to_type_child_at(kb, &label, sp, owner);
            Ok(node(atom(label)))
        }
        Some(EffectCtor::Open) => {
            let tail = required_child(kb, expr, "tail", cx)?;
            let row = effects_rows_inner(kb, &tail).unwrap_or(tail);
            distribute_atom_over_row(kb, &row, atom, sp, owner, cx)
        }
        Some(EffectCtor::Guarded | EffectCtor::Absent) => Err(cx.refuse(
            "a guarded or absent effect grounded to a row holding an atom already guarded or \
             absent, which does not distribute over it",
        )),
        // A bare label — or a row variable — standing as the row (`E = Error[Foo]`, `E = R`).
        None => {
            let label = value_to_type_child_at(kb, expr, sp, owner);
            Ok(node(atom(label)))
        }
    }
}

/// A form's child by key, which the form's builder always writes.
fn required_child(
    kb: &KnowledgeBase,
    ty: &Value,
    key: &str,
    cx: &Discharge,
) -> Result<Value, TypeError> {
    view_child_value(kb, ty, key)
        .ok_or_else(|| cx.refuse(&format!("a type has no `{key}` child (malformed carrier)")))
}

/// The children of a form rebuilt as an occurrence ([`eliminate_children`]), each placed as
/// the occurrence child its carrier makes it — `None` when every one came back as it was.
fn eliminate_to_children<const N: usize>(
    kb: &mut KnowledgeBase,
    children: [Value; N],
    sp: crate::span::SourceSpan,
    owner: Option<Symbol>,
    cx: &Discharge,
) -> Result<Option<[TypeChild; N]>, TypeError> {
    let Some(values) = eliminate_children(kb, &children, cx)? else {
        return Ok(None);
    };
    let placed: Vec<TypeChild> = values
        .iter()
        .map(|v| value_to_type_child_at(kb, v, sp, owner))
        .collect();
    match placed.try_into() {
        Ok(placed) => Ok(Some(placed)),
        Err(_) => unreachable!("eliminate_children keeps the child count"),
    }
}

/// [`eliminate_children`] over labelled children (bindings, fields), keeping the labels.
fn eliminate_named(
    kb: &mut KnowledgeBase,
    children: Vec<(Symbol, Value)>,
    cx: &Discharge,
) -> Result<Option<Vec<(Symbol, Value)>>, TypeError> {
    let (labels, values): (Vec<Symbol>, Vec<Value>) = children.into_iter().unzip();
    Ok(eliminate_children(kb, &values, cx)?.map(|vs| labels.into_iter().zip(vs).collect()))
}

/// Eliminate each child. `None` when every one came back as it was — a projection that
/// grounds or re-keys to the very term it stood for changed nothing either — otherwise all of
/// them, each on a carrier a builder takes ([`child_type_value`]).
fn eliminate_children(
    kb: &mut KnowledgeBase,
    children: &[Value],
    cx: &Discharge,
) -> Result<Option<Vec<Value>>, TypeError> {
    let mut out: Option<Vec<Value>> = None;
    for (i, c) in children.iter().enumerate() {
        let changed = match eliminate_in(kb, c, cx)? {
            Some(Value::Term { id, .. }) if matches!(c, Value::Term { id: was, .. } if *was == id) => {
                None
            }
            changed => changed,
        };
        match changed {
            Some(v) => out.get_or_insert_with(|| children[..i].to_vec()).push(v),
            None => {
                if let Some(o) = out.as_mut() {
                    o.push(c.clone());
                }
            }
        }
    }
    let Some(out) = out else {
        return Ok(None);
    };
    out.into_iter()
        .map(|v| child_type_value(kb, v, cx))
        .collect::<Result<Vec<_>, _>>()
        .map(Some)
}

/// Where a rebuilt node is stamped: an occurrence keeps the one it was rebuilt from; a node
/// rebuilt from a term has no recorded location.
pub(super) fn site_of(ty: &Value) -> (crate::span::SourceSpan, Option<Symbol>) {
    match ty {
        Value::Node(occ) => (occ.span, occ.owner),
        _ => (crate::kb::node_occurrence::empty_span(), None),
    }
}

/// `base` applied to `bindings` through the carrier-choosing builder ([`sort_application_value`]),
/// a head that is not a sort refused — a changed child under it cannot be dropped.
fn sort_application(
    kb: &mut KnowledgeBase,
    base: Symbol,
    bindings: &[(Symbol, Value)],
    sp: crate::span::SourceSpan,
    owner: Option<Symbol>,
    cx: &Discharge,
) -> Result<Value, TypeError> {
    sort_application_value(kb, base, bindings, sp, owner)
        .map_err(|why| cx.refuse(&format!("a type projection sits in {why}")))
}

/// WI-20260929-0RP29 — a child on a carrier the type builders take. A term, an occurrence and
/// a variable are children as they are. A raw LEAF a σ walk left (`Value::SymbolRef`, the
/// `Term::Ref` not yet interned) is held as its term, as `splice_non_term_bindings` holds
/// one. An ENTITY spine is REBUILT ([`entity_type_on_builders`]). Anything else is not a
/// type, and is refused.
fn child_type_value(kb: &mut KnowledgeBase, v: Value, cx: &Discharge) -> Result<Value, TypeError> {
    type_child_value(kb, v)
        .map_err(|why| cx.refuse(&format!("a type projection grounded to {why}")))
}

/// Resolve the static TYPE of a field-access receiver path occurrence (WI-397). A
/// single value reference `Ref(s)` is the type of the argument bound to param `s`;
/// a field access `base.field` is the type of `field` in the (recursively resolved)
/// `base` type. Any other shape is a loud error (never a silent fresh var).
///
/// WI-400: also returns the **declaring sort** of an ABSTRACT result — the sort whose
/// `requires` chain lends an abstract type-parameter result its interface (`s.provider :
/// P` resolves to `(P-var, Some(State))`, since `State` declares the field `provider : P`
/// and `State requires DataProvider[P]`). `None` for a concrete result.
fn resolve_receiver_path_type(
    kb: &mut KnowledgeBase,
    receiver: &Value,
    cx: &Discharge,
) -> Result<(Value, Option<Symbol>), TypeError> {
    // Innermost head: a value reference `Ref(s)` (the DotApply chain bottoms out in
    // it). The receiver is the argument bound to param `s` — a top-level reference, not a
    // field projection, so no declaring sort is attached here.
    if let Some(head) = extract_sort_ref_sym(kb, receiver) {
        let ty = cx.arg_types.get(&head).cloned().ok_or_else(|| {
            projection_type_error(
                cx.ctx,
                cx.span,
                &format!(
                    "type projection receiver '{}' is not an argument-bound parameter of this call",
                    kb.local_name_of(head),
                ),
            )
        })?;
        return Ok((ty, None));
    }
    // A field access `base.field` — a `DotApply` with no call args. Resolve `base`,
    // then project `field`'s type off it.
    //
    // WI-819: read through `TermView`, so the SAME code serves both carriers. This
    // arm used to match `Value::Node(occ)` + `Expr::DotApply` structurally, which
    // meant a compound receiver was resolvable only when the annotation happened
    // to ride the Node carrier — and once a `let`'s annotation moved onto its
    // pattern TERM, the identical type arrived here as a `Value::Term` and was
    // refused. WI-814 gave `Expr::DotApply` and its `dot_apply` term twin ONE view
    // head with the same three keys, which is exactly what makes the neutral read
    // possible: `head` / `named_arg` see through either carrier, so the verdict no
    // longer depends on which one the type is written on (WI-425).
    if let Some((base, field)) = bare_field_access(kb, receiver) {
        let (base_ty, _) = resolve_receiver_path_type(kb, &base, cx)?;
        let (field_ty, decl_sort) = resolve_field_type(kb, &base_ty, field, cx.ctx, cx.span)?;
        return Ok((
            field_type_at_path(kb, &base_ty, field_ty, receiver, cx),
            decl_sort,
        ));
    }
    Err(projection_type_error(
        cx.ctx,
        cx.span,
        "type projection receiver is not a value-reference field path (`s.field…`)",
    ))
}

/// WI-20261003-P1PVT — the type of the field path `receiver`, given its declared field type at
/// the base's type: the field's own existentials named by the path, as its expression read
/// names them ([`open_existentials`]) — so a written `h.s.E` IS the neutral the read `h.s`
/// carries. Read as declared, it was the declaration's own flexible `?`, which any use bound:
/// `u1(h: Hold, x: h.s.T) = takes_int(x)` loaded over `s: Strm[T = ?]` and ran `x + 1` on the
/// `String` a caller passed (MEASURED).
///
/// WHICH PATH is [`Receivers`]': re-keyed where the maps name the head (at `use(k, …)` the
/// parameter's `h.s.E` is `k.s.E`), else as written in a body, through its `let` aliases; at a
/// call whose argument is no path there is none, and the slots open fresh. What the base's type
/// put into the field type (`held`) is the receiver's and stays.
///
/// WHERE IT IS KEPT is [`Receivers`]' too: a body's path in the body's record, a re-keyed one in
/// the caller's, a callee's path off an argument that is no path in the call's own.
fn field_type_at_path(
    kb: &mut KnowledgeBase,
    base_ty: &Value,
    field_ty: Value,
    receiver: &Value,
    cx: &Discharge,
) -> Value {
    let segs = receiver_path_segs(kb, receiver)
        .expect("a receiver `resolve_receiver_path_type` resolved is a value-reference path");
    // A parameter re-keyed to a bare NULLARY OPERATION by its symbol (`get(mk3)`) is no path
    // either: the name is a call (`stable_receiver_path`'s rule), and kept as the caller's
    // `mk3.s`, `same_list(get(mk3), get(mk3))` took two calls' results for one (MEASURED).
    //
    // The payload a wrapped parameter is read through (`o.value` over `some(arg)`) IS the
    // argument: named by the argument's path, but no field of a holder of the caller's, so it is
    // kept in no record. Kept as the field `k` of `ww` for `f(ww.k, …)`, the holder `ww` was read
    // at the option's type (MEASURED: the record's assertion).
    let reads_the_argument = segs.len() == 2 && cx.wrapped.is_some_and(|w| w.contains_key(&segs[0]));
    let rekeyed = match rekeyed_segs(segs.clone(), cx.arg_syms, cx.arg_paths, cx.wrapped) {
        Ok(rekeyed) if crate::kb::op_info::is_nullary_operation(kb, rekeyed[0]) => Err(segs),
        other => other,
    };
    // The path the slots are named by, and the record and key the reading is kept under.
    let (path, kept): (Option<Vec<Symbol>>, Option<(&PathOpenings, Vec<Symbol>)>) =
        match (rekeyed, cx.receivers) {
            (Ok(rekeyed), Receivers::Own(env)) => {
                (Some(rekeyed.clone()), env.map(|e| (e.path_openings(), rekeyed)))
            }
            (Ok(rekeyed), Receivers::Call(records)) => (
                Some(rekeyed.clone()),
                records
                    .filter(|_| !reads_the_argument)
                    .map(|r| (r.caller.path_openings(), rekeyed)),
            ),
            (Err(written), Receivers::Own(env)) => {
                let path = match env {
                    Some(env) => canonical_receiver_path(env.receiver_aliases(), written),
                    None => written,
                };
                (Some(path.clone()), env.map(|e| (e.path_openings(), path)))
            }
            (Err(written), Receivers::Call(records)) => (None, records.map(|r| (r.call, written))),
            (Ok(path) | Err(path), Receivers::Compared(record)) => {
                (Some(path.clone()), Some((record.record(), path)))
            }
        };
    let (span, owner) = site_of(receiver);
    let record = kept.as_ref().and_then(|(openings, key)| {
        Some(Recorded {
            openings,
            path: ValuePath::of(key)?,
            holder: base_ty,
        })
    });
    open_field_at_path(
        kb,
        field_ty,
        base_ty,
        path.as_deref().and_then(ValuePath::of),
        record,
        span,
        owner,
    )
}

/// `field_ty`, a field's declared type at its holder's type `holder_ty`, with what the field
/// leaves open opened ([`open_existentials`]) — named by `path` where the holder is one, kept in
/// `record` where there is one. What the holder's type put into the field type (`held`) is the
/// holder's and stays; what the field brings beyond it, named, is the holder's existentials.
/// The one opening of a field path a written projection's receiver ([`field_type_at_path`]) and
/// a pattern binder over a path scrutinee take.
pub(super) fn open_field_at_path(
    kb: &mut KnowledgeBase,
    field_ty: Value,
    holder_ty: &Value,
    path: Option<ValuePath<'_>>,
    record: Option<Recorded<'_>>,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    let mut seen = HashSet::new();
    let mut vars: Vec<VarId> = Vec::new();
    crate::kb::node_occurrence::collect_value_type(kb, holder_ty, &mut vars, &mut seen);
    let held: HashSet<u32> = vars.iter().map(|v| v.raw()).collect();
    // What the field type holds beyond the holder's, named: the reduction's `brought`
    // ([`vars_a_reduction_brought`]) with the holder's variables as both `before` and `held`.
    let mut field_vars: Vec<VarId> = Vec::new();
    crate::kb::node_occurrence::collect_value_type(kb, &field_ty, &mut field_vars, &mut seen);
    let brought: Vec<VarId> = field_vars
        .into_iter()
        .filter(|v| !anonymous_var_name(kb, v.name()))
        .collect();
    open_existentials(
        kb,
        HashMap::new(),
        &field_ty,
        &held,
        &brought,
        path,
        record,
        span,
        owner,
    )
    .unwrap_or(field_ty)
}

/// Resolve field `field_sym`'s type given a receiver's sort type (WI-397): find the
/// receiver sort's constructor declaring the field, take its declared field type,
/// and substitute the receiver's type-args — the same subst pattern field types use
/// (design path-dependent-types.md §1 step 2). A receiver with no concrete sort, or
/// a field no constructor declares, is a loud error.
///
/// WI-400: returns `(field-type, declaring-sort)`. The declaring sort is `Some(sort_sym)`
/// when the field's resolved type is ABSTRACT (no concrete sort functor — an unbound
/// type-parameter of `sort_sym`), so `project_type_member` can read its declared
/// interface off `sort_sym`'s `requires` chain; `None` for a concrete field type.
pub(super) fn resolve_field_type(
    kb: &mut KnowledgeBase,
    recv_ty: &Value,
    field_sym: Symbol,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<(Value, Option<Symbol>), TypeError> {
    let sort_sym = sort_functor_of_view(kb, recv_ty).ok_or_else(|| {
        projection_type_error(
            ctx,
            span,
            &format!(
                "cannot access field '{}' on a receiver with no concrete sort",
                kb.local_name_of(field_sym),
            ),
        )
    })?;
    // The receiver's type-arg substitution is the same for every constructor.
    let subst = build_pattern_subst(kb, recv_ty, sort_sym);
    // Collect the field's resolved type from EVERY constructor that declares it, so the
    // result is INDEPENDENT of `constructors_of_sort`'s (HashMap) iteration order. Field
    // access on a multi-variant sort is well-defined only when all variants agree on the
    // field's type; a divergence is a LOUD error, never an order-dependent pick.
    let mut resolved: Option<Value> = None;
    // WI-490: `field_constructors_of_sort` adds a free-standing entity's own
    // symbol, whose `entity_field_types` carries the fields that
    // `constructors_of_sort` (parent-keyed, empty for such an entity) misses.
    for ctor in kb.field_constructors_of_sort(sort_sym) {
        // Scope the `entity_field_types` borrow so the `&mut kb` subst call below is
        // free; `continue` to the next constructor if this one lacks the field.
        let declared = {
            let Some(fields) = kb.entity_field_types(ctor) else {
                continue;
            };
            match fields.iter().find(|(f, _)| *f == field_sym) {
                Some((_, d)) => d.clone(),
                None => continue,
            }
        };
        let this = match &subst {
            Some(s) => walk_pattern_field_type_deep(kb, s, &declared),
            None => declared,
        };
        match &resolved {
            None => resolved = Some(this),
            Some(prev) if views_structurally_equal(kb, prev, &this) => {}
            Some(_) => {
                return Err(projection_type_error(
                    ctx,
                    span,
                    &format!(
                        "field '{}' is declared with differing types across the constructors of \
                     '{}'; a compound projection off it is ambiguous",
                        kb.local_name_of(field_sym),
                        kb.qualified_name_of(sort_sym).to_owned(),
                    ),
                ));
            }
        }
    }
    let resolved = resolved.ok_or_else(|| {
        projection_type_error(
            ctx,
            span,
            &format!(
                "type '{}' has no field '{}'",
                kb.qualified_name_of(sort_sym).to_owned(),
                kb.local_name_of(field_sym),
            ),
        )
    })?;
    // The field's resolved type is an ABSTRACT type-parameter of `sort_sym` (an unbound
    // `sort P = ?` left as a logic var, not a concrete sort / arrow / tuple) iff it is a
    // bare type-param value. Then `sort_sym`'s `requires` chain is what lends it an
    // interface for a downstream projection (`s.provider : P`, `State requires
    // DataProvider[P]`). A concrete field type carries no declaring sort.
    let decl_sort = match &resolved {
        Value::Term { id: t, .. } if is_type_param_value(kb, *t) => Some(sort_sym),
        // WI-1059: the SAME abstract parameter, wearing its receiver path. Once an
        // unwritten slot is materialized ([`rigidify_unwritten_sort_params`]) the receiver
        // is `State[P = s.P]`, so `build_pattern_subst` resolves the field `provider : P`
        // through that binding and `resolved` arrives as the projection `s.P` rather than
        // the bare param `Ref(P)`. It denotes exactly what it did before — THIS instance's
        // `P` — so `sort_sym` is still the sort whose `requires` chain lends it an
        // interface. Without this the receiver reads as "abstract with no concrete sort"
        // and `s.provider.K` stops forming its neutral (measured: wi376, wi399, wi400,
        // wi430). Gated on the member NAMING one of `sort_sym`'s declared parameters, so an
        // ordinary field projection is untouched.
        _ if projected_param_of_sort(kb, &resolved, Some(sort_sym)).is_some() => Some(sort_sym),
        _ => None,
    };
    Ok((resolved, decl_sort))
}

/// WI-20261001-80ZV8 — `c.Element` WHERE `c` IS TYPED BY A TYPE-VAR OF THE SPEC THE BODY IS
/// WRITTEN IN: this instance's `Element`.
///
/// `sort Iterable { sort C = ?  sort Element = ?  effects E = ?  operation iterator(c: C) ->
/// Stream[c.Element, c.E] … }` writes its result in the carrier's own terms (user,
/// 2026-10-03), and a member of the same spec calls it on its own `c: C`. That `C` is not
/// some carrier: it is the carrier of the instance the member belongs to, whose `Element`
/// and `E` are the spec's own parameters — so the projection is read as the member's
/// parameter of THIS instance, the body's rigid for it. [`project_type_member`] has no
/// such reading: off a type variable it asks the `requires` bounds of the sort that
/// declares it, and a spec is not a bound on its own carrier — it refused, "cannot project
/// 'Element' off an abstract receiver with no concrete sort" (MEASURED at each of
/// `Iterable`'s six sibling calls).
///
/// THE RECEIVER'S TYPE MUST BE THIS INSTANCE'S RIGID FOR ONE OF `spec`'S TYPE-VARS, and `spec`
/// the sort the body is written in. At a sibling call the caller asks only for a callee declared
/// by that same sort, so `member` is read in the vocabulary it was written in; in a body
/// ([`project_off_receiver`], WI-20261103-95S43) it is the body's own text. Which projections
/// the reading answers is [`own_carrier_member`]'s to say, for both. `op` is the operation
/// whose `requires` clauses that asks besides the spec's: the callee at a call, the body's
/// own operation in a body.
///
/// AT A CALL, THE RECEIVER IS THE CALLEE'S PARAMETER, and `declared` the type it is declared at:
/// it must be the type-var the argument's type is this instance's rigid for. `pick(c: C) -> c.Elem`
/// called as `pick(k)` over `k: K` is at `Coll[C = K]`, another instance, whose `Elem` is its own;
/// while one carrier was read, the argument at this instance's `C` said both at once. In a body
/// (`None`) the receiver's type IS where it is declared.
pub(super) fn this_instance_member(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec: Symbol,
    op: Option<Symbol>,
    recv_ty: &Value,
    member: Symbol,
    declared: Option<&Value>,
) -> Option<Value> {
    let Value::Term { id: recv, .. } = recv_ty else {
        return None;
    };
    let rigids = env.enclosing_instance_param_rigids();
    // Which of this instance's type-vars the receiver is typed by — the cheap question first: a
    // body reads every projection through here, and nearly all of them are off something else.
    // By name in `spec` as the body names it, which [`own_carrier_member`]'s canonical answer
    // need not be: the rigids are the body's own sort's.
    let (vid, _) = *rigids.iter().find(|(_, r)| r == recv)?;
    let params = sort_type_params_as_pairs(kb, spec);
    let receiver = params
        .iter()
        .map(|(p, _)| *p)
        .find(|p| type_param_vid_in_sort(kb, spec, *p) == Some(vid))?;
    if let Some(declared) = declared {
        let slot = sym_subject_key(kb, receiver);
        if !subject_key_of(kb, declared).is_some_and(|key| subject_keys_equal(kb, key, slot)) {
            return None;
        }
    }
    let own = own_carrier_member(kb, spec, op, receiver, member)?;
    let own = type_param_vid_in_sort(kb, spec, own)?;
    rigids
        .iter()
        .find(|(v, _)| *v == own)
        .map(|(_, r)| Value::term(*r))
}

/// WI-20261103-95S43 — [`this_instance_member`] for a reader with no body: off a receiver whose
/// DECLARED type is one of `spec`'s type-vars, the spec's parameter `member` names, as declared —
/// an abstract part of whatever it stands in, as the receiver's type is. The `Eq` key check reads
/// a key written in a body so ([`read_projection_key`]): off the operation's declared signature,
/// where `c: C` is `C` and not the body's rigid for it.
pub(super) fn declared_own_carrier_member(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    op: Option<Symbol>,
    recv_ty: &Value,
    member: Symbol,
) -> Option<Value> {
    let key = subject_key_of(kb, recv_ty)?;
    let params = sort_type_params_as_pairs(kb, spec);
    let receiver = params
        .iter()
        .map(|(p, _)| *p)
        .find(|p| subject_keys_equal(kb, key, sym_subject_key(kb, *p)))?;
    let own = own_carrier_member(kb, spec, op, receiver, member)?;
    kb.canonical_type_param_var(own).map(Value::term)
}

/// WI-20261103-95S43 — DOES `member` OFF A VALUE OF `spec`'S TYPE-VAR `receiver` NAME THE SPEC'S
/// OWN PARAMETER: `Some(own)`, the parameter `member` names, where every reading of the projection
/// inside `spec` takes it as this instance's member ([`this_instance_member`],
/// [`declared_own_carrier_member`]); `None` where the projection is not this reading's, and is
/// read as it was — refused, where nothing else reads it.
///
/// `sort Coll { sort C = ?  sort Elem = ?  operation first(c: C) -> Elem }` writes `c.Elem` for
/// the element of the collection `c` is, and inside `Coll` that is `Elem`: a body runs at one
/// instance, `Coll` at its rigids for `C` and `Elem`, and a value typed by one of them is that
/// instance's, whose `Elem` is its `Elem`. ANY TYPE-VAR OF THE SPEC types such a receiver — the
/// spec's sort carrier is all of them (decision 4 of `docs/design/spec-carrier-set.md`) — so
/// `e.C` off `e: Elem` reads as `c.Elem` off `c: C` does. Read off the ONE parameter
/// [`spec_carrier_param`] answers, the first declared that an operation takes, the verdict
/// turned on the order: beside `wrap(e: Elem) -> C`, `let e: c.Elem = first(c)` loaded with `C`
/// declared first and was refused with `Elem` first, and `let c: e.C = wrap(e)` the other way
/// round (MEASURED; the user chose every type-var, 2026-11-28).
///
/// SG16K read a body's annotations so with no gate, and backed it out: it loaded `let y: x.T =
/// x` in a data sort. Three gates, each with a row that loads without it
/// (`wi_95s43_own_carrier_projection_test`):
///
///  * `spec` IS A SORT WITH A DICTIONARY ([`SortClass::Dictionary`]). In a sort with values of its
///    own, the carrier is the sort itself and a type-var is the type of a PART: in `Mk`, whose
///    `make(a: A, b: B) -> Self` returns one, `a.B` off `a: A` read as `Mk`'s `B` at a sibling
///    call. A data sort is one too (`put(x: T)` beside `entity box(v: T)` takes the element `T`);
///    it receives on itself as well, so [`spec_is_self_representing`], the gate this replaces,
///    kept the data sorts out, and not `Mk`.
///  * `member` IS NOT THE RECEIVER'S OWN TYPE-VAR. `x.T` off `x: T` asks the `T` OF `x`'s type,
///    and a call reads the receiver's own binding of it first (a `List[T = Int64]` answers
///    `Int64`) — not the instance's `T`, which is the list.
///  * NO `requires` CLAUSE ABOUT THE RECEIVER'S TYPE-VAR BINDS `member` TO ANOTHER TYPE. Under
///    `requires Storage[C = S, Key = Int64]` beside the sort's own `sort Key = ?`, `s.Key` names
///    two types, and read as the sort's own `let j: s.Key = k` over `k: Key` loaded. It is the
///    clause's `Int64`, read as the written `S.Key` is ([`bounded_param_member`],
///    WI-20261103-G5FK3). A clause that binds the member TO the spec's own
///    parameter (`FiniteCollection requires Iterable[C = C, Element = Element, …]`) names one
///    type, and leaves the reading as it is. A clause is about the type-var as
///    [`requires_entry_lends_member`] reads it; the spec's chain and `op`'s own clauses are asked.
pub(super) fn own_carrier_member(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    op: Option<Symbol>,
    receiver: Symbol,
    member: Symbol,
) -> Option<Symbol> {
    let spec = kb.canonical_sort_sym(spec);
    if sort_class(kb, spec) != SortClass::Dictionary {
        return None;
    }
    let name = kb.local_name_of(member).to_owned();
    let own = kb.type_param_sym_of(spec, &name)?;
    if kb.local_name_of(receiver) == name {
        return None;
    }
    let receiver_key = sym_subject_key(kb, receiver);
    let own_key = sym_subject_key(kb, own);
    let mut bounds = requires_chain(kb, spec);
    bounds.extend(op.map(|op| op_requires_entries(kb, op)).unwrap_or_default());
    let rebound = bounds.iter().any(|entry| {
        requires_entry_lends_member(kb, entry, receiver_key, &name)
            && !spec_binding_value(kb, &entry.spec, &name)
                .and_then(|bound| subject_key_of(kb, &bound))
                .is_some_and(|key| subject_keys_equal(kb, key, own_key))
    });
    (!rebound).then_some(own)
}

/// `s.K` WHERE `s` IS DECLARED AT THE CALLEE'S SPEC WITH `K` WRITTEN — `s: Self`, which is
/// `Sp[…, K = K]` — AND THE ARGUMENT'S PROVISION LEAVES `K` TO THE CALL: bound to one variable
/// of its own (a written `?`) or left out, which reads as one. That is the call's one slot for
/// `K`, the binding the declaration writes, so every reading of it in one call — `k: K` and
/// `s.K` alike — is one type. Read off the argument's provision instead, each read opened a
/// `?` of its own, and `Sp.put(c, 40, "x")` behind `put(s: Self, k: s.K, j: s.K)` ran (MEASURED);
/// left out, the call refused "type 'Car' has no member 'K'" where the written `K = ?` ran.
///
/// The spec's carrier parameter is not left to the call — it names the provider — and a
/// binding with more than one variable in it (`T = Car[V = ?]`) is read as before.
pub(super) fn call_slot_member(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    declared: &[(Symbol, Value)],
    receiver: &Value,
    recv_ty: &Value,
    member: Symbol,
) -> Option<Value> {
    let param = extract_sort_ref_sym(kb, receiver)?;
    let (_, decl_ty) = declared.iter().find(|(p, _)| *p == param)?;
    let (base, written) = sort_application_parts(kb, decl_ty)?;
    if kb.canonical_sort_sym(base) != kb.canonical_sort_sym(spec) {
        return None;
    }
    let name = kb.local_name_of(member).to_owned();
    let (_, slot) = written
        .iter()
        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == name)?;
    let recv_sort = kb.canonical_sort_sym(sort_functor_of_view(kb, recv_ty)?);
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    let provision = transitive_provider_spec_view_bindings(kb, recv_sort, spec, &mut visited)?;
    let left_to_the_call = match member_binding(kb, &provision, &name) {
        Some(b) => matches!(type_head(kb, &b), TypeHead::FlexVar(_)),
        None => spec_carrier_param(kb, spec).is_none_or(|c| kb.local_name_of(c) != name),
    };
    left_to_the_call.then(|| slot.clone())
}

/// WI-20261001-80ZV8 — `src.Element` WHERE `src` IS TYPED BY A PARAMETER THE ENCLOSING SORT
/// BOUNDS: what its `requires` clause binds the member to.
///
/// `sort Wrapper { sort Source = ?  sort T = ?  effects ES = ?  requires Iterable[C =
/// Source, Element = T, E = ES] … }` says what a `Source` is as an `Iterable`, and a member
/// calling `Iterable.iterator(src)` — declared `-> Stream[c.Element, c.E]` — asks exactly
/// that of `src: Source`. The clause that LICENSES the call ([`LicensingClause`]) is the one
/// that answers: its binding of the member, already at the body's rigids. While `iterator`
/// returned the spec's own parameters the same clause was read to bind those
/// (`bind_spec_params_from_enclosing_requires`); a projection has no such variable, and
/// without this reading it was refused as off "an abstract receiver with no concrete sort"
/// (MEASURED: `wi590_enclosing_requires_test`).
///
/// THE RECEIVER'S TYPE MUST BE THE CLAUSE'S OWN CARRIER — the parameter the clause is about.
/// `spec` is the sort that declares the callee, whose vocabulary `member` is written in.
pub(super) fn required_instance_member(
    kb: &KnowledgeBase,
    spec: Symbol,
    clause: &LicensingClause,
    recv_ty: &Value,
    member: Symbol,
) -> Option<Value> {
    if !matches!(recv_ty, Value::Term { id, .. } if *id == clause.carrier) {
        return None;
    }
    let vid = type_param_vid_in_sort(kb, spec, member)?;
    clause
        .bindings
        .iter()
        .find(|(v, _)| *v == vid)
        .map(|(_, bound)| bound.clone())
}

/// WI-475: project an expression-carried projection (`s.M`: the receiver `value`, the member
/// `member`) against the receiver's argument type. `None` when it stays the neutral it was;
/// otherwise the projected type, on whatever carrier the receiver's type binds the member on
/// — an occurrence included (`s.E` projecting to a Modify-bearing effect row `{Modify[p]}`,
/// or `xs.T` to a type holding a value); the enclosing form rebuilds around it
/// ([`eliminate_in`]).
///
/// The receiver is a single value reference `Ref(s)` — the argument bound to `s` — or a
/// field-access path (`s.cell.T`, WI-397), and [`resolve_receiver_path_type`] resolves both,
/// whichever carrier the projection rides. WI-819: the compound path rode the occurrence
/// alone until a `let`'s annotation came to ride its pattern term, and refusing the term
/// spelling then made the answer depend on WHICH CARRIER the annotation happened to have (the
/// carrier-dependent verdict WI-425 exists to prevent).
///
/// IN A BODY ([`Receivers::Own`]) A RECEIVER A `let` ALIASES IS THE PATH IT NAMES, read before
/// its type is (WI-400 increment C): `t.provider.K` under `let t = st` is `st.provider.K`, and
/// `pr.K` under `let pr = st.provider` is too — only that path finds the `requires` of `State`
/// that declares `K` on an abstract `provider`. The projection comes back on the path, neutral or
/// not, so the ζ arm equates it with the one the aliased value carries. ONE HOP: an alias is
/// stored with its head already read through the map ([`TypingEnv::bind_receiver_alias`]).
///
/// AT ANY DEPTH OF THE TYPE, as the walk that reaches it is (WI-20261103-FV92R). The alias was
/// read by a step before this walk that rewrote a TOP-LEVEL projection only, so `let p: (k:
/// t.provider.K, n: Int64) = (k: j, n: 1)` kept a `t`-keyed neutral and was refused "expected (k:
/// t.provider.K, n: Int64), got (k: st.provider.K, n: Int64)" (MEASURED), as were `Option[T =
/// t.provider.K]` and a lambda binder so written.
fn project_expr_carried(
    kb: &mut KnowledgeBase,
    value: &Value,
    member: Symbol,
    cx: &Discharge,
) -> Result<Option<Value>, TypeError> {
    let Some(on_path) = aliased_receiver_projection(kb, value, member, cx) else {
        return project_off_receiver(kb, value, member, cx);
    };
    let TypeExtractor::ExprCarried { value, member } = extract_type(kb, &on_path) else {
        panic!("build_projection_from_segs builds an expression-carried projection")
    };
    Ok(Some(
        project_off_receiver(kb, &value, member, cx)?.unwrap_or(on_path),
    ))
}

/// `value.member` built off the path a body's `let` alias names for `value`'s head, or `None`
/// where the discharge is no body's, the receiver is no value-reference path, or its head is no
/// alias. See [`project_expr_carried`].
fn aliased_receiver_projection(
    kb: &mut KnowledgeBase,
    value: &Value,
    member: Symbol,
    cx: &Discharge,
) -> Option<Value> {
    let Receivers::Own(Some(env)) = cx.receivers else {
        return None;
    };
    let aliases = env.receiver_aliases();
    if aliases.is_empty() {
        return None;
    }
    let segs = receiver_path_segs(kb, value)?;
    if !aliases.contains_key(&segs[0]) {
        return None;
    }
    let path = canonical_receiver_path(aliases, segs);
    Some(build_projection_from_segs(kb, &path, member, site_of(value).0))
}

/// [`project_expr_carried`] off the receiver as it is.
fn project_off_receiver(
    kb: &mut KnowledgeBase,
    value: &Value,
    member: Symbol,
    cx: &Discharge,
) -> Result<Option<Value>, TypeError> {
    let (recv_ty, recv_decl_sort) = resolve_receiver_path_type(kb, value, cx)?;
    if let Some(v) = cx
        .reading
        .and_then(|read| read(kb, value, &recv_ty, member))
    {
        return Ok(Some(v));
    }
    // WI-20261103-95S43 — in a body, a projection off a value typed by a type-var of the spec the
    // body is written in is this instance's member, as its sibling calls read it: every body
    // reader comes through here — a `let`'s, a lambda's and a pattern's annotation
    // ([`read_written_annotation`]) and the body's own signature (`check_operation_bodies`).
    if let Receivers::Own(Some(env)) = cx.receivers {
        if let Some(v) = env.enclosing_sort().and_then(|spec| {
            this_instance_member(kb, env, spec, env.enclosing_op(), &recv_ty, member, None)
        }) {
            return Ok(Some(v));
        }
    }
    // WI-20261103-G5FK3 — off a value typed by a type parameter a `requires` bounds, the rigid
    // projection off the parameter, read as a written `P.Key` is: in a body off the receiver's
    // type, the body's rigid for one of its parameters ([`bounded_param_member`]); off an
    // operation's declared signature, and a callee's at a call, off the type the operation
    // declares for the receiver ([`declared_param_member`]). A field path whose field is typed by
    // one (`b.v` over `b: Box[T = P]`) too: its type is the parameter, whichever sort declares the
    // field.
    //
    // `x.Self` is no member a bound lends: it is the receiver's whole type, read below off any
    // value (§5.2). Asked through the bound, it was refused "no `requires` bound … declares a
    // member 'Self'" wherever the receiver's type was a bounded parameter (MEASURED, found by
    // WI-20261104-G36KK's review: `k[P](x: P, y: x.Self) requires Storage[C = P]`).
    let bounded = if kb.local_name_of(member) == crate::intern::SELF_TYPE_NAME {
        None
    } else {
        match cx.receivers {
            Receivers::Own(Some(env)) => {
                bounded_param_member(kb, env, &recv_ty, member, cx.ctx, cx.span)
            }
            Receivers::Own(None) => declared_param_member(kb, value, Some(&recv_ty), member, cx),
            Receivers::Call(_) => declared_param_member(kb, value, None, member, cx),
            Receivers::Compared(_) => None,
        }
    };
    if let Some(read) = bounded {
        return read.map(Some);
    }
    let member_str = kb.local_name_of(member).to_owned();
    let owner = projection_owner(kb, value, &member_str).or_else(|| {
        field_path_owner_spec(kb, value, &member_str, cx.arg_types, cx.ctx, cx.span)
            .map(|spec| ProjectionOwner { spec, column: None })
    });
    Ok(
        match project_type_member(
            kb,
            &recv_ty,
            &member_str,
            recv_decl_sort,
            owner,
            cx.selections,
            cx.rows,
            cx.ctx,
            cx.span,
        )? {
            ProjResult::Grounded(v) => Some(v),
            // WI-400: the receiver is abstract but the member is declared — the rigid
            // NEUTRAL (path-identity). WI-459: RE-KEY a single-ref receiver from the callee's
            // formal parameter to the CALLER's argument value-reference when this is a
            // call-site elimination (`arg_syms` present) and the argument is a simple value
            // reference. The projection stayed abstract precisely because the argument's TYPE
            // did not bind the member (`sfd(xs)` with the bare `xs : List`), so the receiver
            // VALUE is exactly that argument — `sfd.xs.T` is definitionally `collectd.xs.T`.
            // The grounded arm above never reaches here, so a member the argument's type DID
            // bind (the recursive `collectd(rest)`, where `rest : List[T = xs.T]` δ-reduces
            // `T` to `xs.T`) keeps its δ-reduced value un-re-keyed. A non-value-ref argument
            // has no `arg_syms` entry → left as the callee-keyed neutral (deferred-receiver
            // follow-on). Re-forming `ExprCarried{Ref(arg_sym), member}` here is what makes
            // the SAME definitional projection compare EQUAL under the non-decomposing ζ arm
            // (WI-400) instead of two identically-printed-yet-distinct neutrals.
            //
            // A COMPOUND receiver's neutral is re-keyed at its HEAD (WI-20260929-0RP29):
            // `sfd.h.items.T` is `caller.b.items.T` by the same definition, the path below the
            // head naming fields of one value. Left callee-keyed it failed the ζ identity
            // check — and the declaration rule, which re-keys the member's parameters to the
            // spec's names through this arm, refused a member restating `-> h.items.T`
            // verbatim, printing one type twice (MEASURED).
            ProjResult::Neutral => rekeyed_neutral(kb, value, member, cx),
        },
    )
}

/// WI-20261103-G5FK3 — `x.Key` WHERE `x`'S TYPE IS A TYPE PARAMETER A `requires` BOUNDS: the
/// rigid `P.Key`, read as the written one is ([`resolve_rigid_projection`]).
///
/// `operation k[P](x: P, s: x.Key) requires Storage[C = P]` says that `P` is a `Storage` carrier,
/// and `Storage` declares `Key`, so `x.Key` is `P.Key`. Where the bound leaves the member open it
/// is the rigid neutral `P.Key` itself, the term a written `P.Key` is: the two spellings are one
/// type, and both are the member the instance at `P` leaves open
/// ([`projection_is_instance_member`]). Where the bound fixes it (`Storage[C = P, Key = Int64]`),
/// it is the binding. [`project_type_member`] has no such reading: off a receiver with no sort it
/// asks the `requires` of the sort declaring a FIELD the receiver path reads (`s.provider.K`,
/// WI-430), and a value typed by a parameter reads none — it refused "cannot project 'Key' off an
/// abstract receiver with no concrete sort" where `P.Key` loaded (MEASURED: in a signature, a
/// `let`'s annotation and a lambda's binder, off an operation's parameter and a sort's).
///
/// THE RECEIVER'S TYPE IS THE BODY'S RIGID FOR ONE OF ITS TYPE PARAMETERS
/// ([`TypingEnv::param_rigids`]) — the sort's or the operation's own — and the bounds asked are
/// the ones the written `P.Key` asks ([`rigid_projection_chain`]): the operation's own `requires`
/// for its parameter, the sort's chain for the sort's. ONLY A BOUND WHOSE CARRIER IS THAT
/// PARAMETER LENDS A MEMBER, as WI-430 reads a field path's. `None` where no bound names the
/// parameter: the projection is not this reading's, and an unbounded parameter's stays refused (the
/// written `T.Key`'s self-carrier licence, WI-383, is the type spelling's alone). A member no bound
/// declares is refused, naming it.
fn bounded_param_member(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    recv_ty: &Value,
    member: Symbol,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Result<Value, TypeError>> {
    let Value::Term { id: recv, .. } = recv_ty else {
        return None;
    };
    let rigids = env.param_rigids();
    let at = rigids.iter().position(|(_, r)| r == recv)?;
    let vid = rigids[at].0;
    let short = kb.local_name_of(kb.type_param_of_canonical_var(vid)?).to_owned();
    let decl = if at < env.enclosing_instance_param_rigids().len() {
        ParamDecl::Sort(env.enclosing_sort()?)
    } else {
        ParamDecl::Operation(env.enclosing_op()?)
    };
    bounded_param_projection(kb, decl, &short, SubjectKey::Var(vid.raw()), member, ctx, span)
}

/// [`bounded_param_member`] off the type an operation DECLARES for a receiver path — its head a
/// parameter of the operation, its fields read at that type ([`resolve_field_type`]). `declared` is
/// the path's type where the discharge reads the operation's own declared signature
/// (`Receivers::Own(None)`: the `Eq` check of a key written in the body, [`read_projection_key`],
/// so `Set[T = x.Key]` is judged as `Set[T = P.Key]` is). At a call the receivers' types are the
/// ARGUMENTS', and the path is read off the callee's declaration instead: the projection is the
/// callee's `P.Key`, which the call reads at what it binds `P` to, as it reads a written one —
/// through the callee's bound. Read off the argument's type by name, `k(mem(n: 40), 41)` over
/// `k[P](x: P, s: x.Key) requires Storage[C = P]` was refused where `Mem` provides another spec
/// declaring a `Key` at another type, and ran with `s: P.Key` (MEASURED).
fn declared_param_member(
    kb: &mut KnowledgeBase,
    value: &Value,
    declared: Option<&Value>,
    member: Symbol,
    cx: &Discharge,
) -> Option<Result<Value, TypeError>> {
    let segs = receiver_path_segs(kb, value)?;
    let op = impl_parent_of_op(kb, segs[0])?;
    // The path's type as the operation declares it: the head's declared type, each field read off
    // it at that type. A field read off ANOTHER instance of the sort the operation is declared
    // in — that sort with a parameter left out, a bare `t: State` — is typed by that value's own
    // instance, whose `P` the argument says and the declaration does not: it is not this reading's
    // (WI-430's reads it). Read here, `t.provider.Key` off a bare `t: State` was the sort's own `P`'s
    // member, which a call read at what `s: Self` bound `P` to, taking a key of `s`'s provider for
    // `t`'s (MEASURED, found by WI-20261104-G36KK's review).
    let mut path_ty = crate::kb::op_info::lookup_operation_info(kb, op)
        .and_then(|info| info.params.into_iter().find(|(p, _)| *p == segs[0]))
        .map(|(_, ty)| ty);
    if segs.len() > 1 {
        let decl_sort = impl_parent_sort_of_op(kb, op);
        for &field in &segs[1..] {
            let Some(ty) = path_ty.take() else {
                break;
            };
            if decl_sort.is_some_and(|sort| leaves_a_parameter_of(kb, &ty, sort)) {
                return None;
            }
            path_ty = resolve_field_type(kb, &ty, field, cx.ctx, cx.span).ok().map(|read| read.0);
        }
    }
    let ty = match declared {
        Some(ty) => ty.clone(),
        None => path_ty?,
    };
    declared_bounded_param_member(kb, op, &ty, member, cx.ctx, cx.span)
}

/// Is `ty` the sort `sort` with one of its parameters left out — bare (`State`, any instance), or
/// written at some of them only? Its own parameters (`Self`, `State[P = P]`), or every one at a
/// type, leave none out.
fn leaves_a_parameter_of(kb: &mut KnowledgeBase, ty: &Value, sort: Symbol) -> bool {
    let Some((base, bindings)) = sort_application_parts(kb, ty) else {
        return false;
    };
    if kb.canonical_sort_sym(base) != kb.canonical_sort_sym(sort) {
        return false;
    }
    kb.type_param_syms_of(sort).iter().any(|param| {
        let short = short_name_of(kb.local_name_of(*param));
        !bindings
            .iter()
            .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
    })
}

/// [`bounded_param_member`] for a declared type: off a receiver whose type is a type parameter of
/// `op` — its bracket's, or the sort's it is declared in — as `op`'s signature records it: a
/// bracket's parameter as its canonical variable, a sort's by its name (`p: P` in `H` is `H.P`).
fn declared_bounded_param_member(
    kb: &mut KnowledgeBase,
    op: Symbol,
    recv_ty: &Value,
    member: Symbol,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Result<Value, TypeError>> {
    let (short, key) = match recv_ty.head(kb) {
        ViewHead::Var(Var::Global(vid)) => (
            kb.local_name_of(kb.type_param_of_canonical_var(vid)?).to_owned(),
            SubjectKey::Var(vid.raw()),
        ),
        _ => {
            let param = view_ref_symbol(kb, recv_ty).filter(|s| is_sort_param_symbol(kb, *s))?;
            (kb.local_name_of(param).to_owned(), sym_subject_key(kb, param))
        }
    };
    let decl = if op_bracket_declares(kb, op, key) {
        ParamDecl::Operation(op)
    } else {
        ParamDecl::Sort(impl_parent_sort_of_op(kb, op)?)
    };
    bounded_param_projection(kb, decl, &short, key, member, ctx, span)
}

/// The declaration a type parameter is declared by: an operation's bracket, or a sort's `sort P =
/// ?` — the two whose `requires` a written `P.Key` reads ([`rigid_projection_chain`]).
#[derive(Clone, Copy)]
enum ParamDecl {
    Operation(Symbol),
    Sort(Symbol),
}

/// `P.member`, `P` the type parameter of `decl` named `short` whose spellings share `key`, read
/// as the written one is — `None` where `decl` declares no such parameter or no bound of it names
/// `P`. The core of [`bounded_param_member`] and [`declared_bounded_param_member`].
fn bounded_param_projection(
    kb: &mut KnowledgeBase,
    decl: ParamDecl,
    short: &str,
    key: SubjectKey,
    member: Symbol,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Result<Value, TypeError>> {
    // The parameter as a written `P.Key` names it: the operation's own bracket symbol, the sort's
    // declared one — so the projection built here IS the written one's term. The sort's of that
    // name must be the one the receiver is typed by: a field path's type may be another sort's
    // parameter of that name (`s.provider` over `s: State` in `H`, each declaring a `P`).
    let (decl, param) = match decl {
        ParamDecl::Operation(op) => (op, kb.operation_type_param_sym(op, short)?),
        ParamDecl::Sort(sort) => {
            let param = kb.type_param_sym_of(sort, short)?;
            if !subject_keys_equal(kb, sym_subject_key(kb, param), key) {
                return None;
            }
            (sort, param)
        }
    };
    let key = sym_subject_key(kb, param);
    let (chain, _) = rigid_projection_chain(kb, decl, key);
    if !chain.iter().any(|e| spec_mentions_key(kb, &e.spec, key)) {
        return None;
    }
    let subject = kb.alloc(Term::Ref(param));
    // The member as a written `P.Key` holds it: by its short name.
    let member = kb.intern(&kb.local_name_of(member).to_owned());
    let read = resolve_rigid_projection(kb, decl, &Value::term(subject), member, ctx, span);
    Some(read.map(|read| match read {
        ProjResult::Grounded(v) => v,
        ProjResult::Neutral => Value::term(kb.make_rigid_projection(decl, subject, member)),
    }))
}

/// The neutral projection `value.member` with its receiver's HEAD re-keyed — to the argument's
/// whole VALUE PATH where `arg_paths` has one (`check(s, …)` given `w.st`: `s.provider.K` is
/// `w.st.provider.K`), else through `arg_syms` — a single reference (`s.T`) or the root of a
/// field path (`h.items.T`) — or `None` where nothing re-keys it: no map, a head the maps do not
/// name, a receiver that is no value-reference path. Keyed to a variable only, a parameter typed
/// `k: s.provider.K` refused the very argument its receiver's path projects (`check(w.st, j)`
/// over `j: w.st.provider.K`: "expected s.provider.K, got w.st.provider.K", MEASURED: review 9).
fn rekeyed_neutral(
    kb: &mut KnowledgeBase,
    value: &Value,
    member: Symbol,
    cx: &Discharge,
) -> Option<Value> {
    let segs = rekeyed_segs(receiver_path_segs(kb, value)?, cx.arg_syms, cx.arg_paths, cx.wrapped)
        .ok()?;
    Some(build_projection_from_segs(
        kb,
        &segs,
        member,
        site_of(value).0,
    ))
}

/// A receiver path's segments with the HEAD re-keyed as [`rekeyed_neutral`] re-keys it, or the
/// segments back, untouched, where nothing re-keys it. A head the call hands `some(arg)`
/// (`wrapped`) re-keys with the payload field after it — `o.value.s` is `k.s` — and not at all
/// without it: the option is the call's.
fn rekeyed_segs(
    mut segs: Vec<Symbol>,
    arg_syms: Option<&HashMap<Symbol, Symbol>>,
    arg_paths: Option<&HashMap<Symbol, Vec<Symbol>>>,
    wrapped: Option<&HashMap<Symbol, Symbol>>,
) -> Result<Vec<Symbol>, Vec<Symbol>> {
    let head = match wrapped.and_then(|w| w.get(&segs[0])) {
        None => 1,
        Some(payload) if segs.get(1) == Some(payload) => 2,
        Some(_) => return Err(segs),
    };
    if let Some(path) = arg_paths.and_then(|paths| paths.get(&segs[0])) {
        segs.splice(0..head, path.iter().copied());
        return Ok(segs);
    }
    match arg_syms.and_then(|syms| syms.get(&segs[0])) {
        Some(sym) => {
            let sym = *sym;
            segs.splice(0..head, [sym]);
            Ok(segs)
        }
        None => Err(segs),
    }
}

/// WI-400: outcome of projecting a member off a receiver's type. A projection either
/// **grounds** (δ — the receiver's type makes the member manifest, `List[Int64].T =
/// Int64`) or **stays neutral** (the receiver's type is abstract — a bare type-parameter
/// the receiver leaves unbound, or an abstract type-variable receiver — but the member
/// *is* declared on the receiver's interface, so the projection is a well-formed RIGID
/// type keyed by `receiver` + `member`). A neutral is NOT an error: it is the
/// abstract-stays-poly form (WI-376), usable by path-identity (the ζ arm of
/// [`unify_types`]). The caller keeps the ORIGINAL `ExprCarried` for a neutral — already
/// the canonical form — rather than reconstructing it.
pub(super) enum ProjResult {
    /// The member is manifest: the projected type.
    Grounded(Value),
    /// The receiver is abstract but the member is declared on its interface: keep the
    /// projection as a rigid neutral.
    Neutral,
}

/// Project a single type member (`T`, `E`, `Sort`, …) off the receiver's argument
/// type for [`project_expr_carried`].
///
/// `recv_decl_sort` is the sort whose `requires` chain lends an ABSTRACT type-variable
/// receiver its declared interface — supplied by [`resolve_field_type`] when the
/// receiver's type resolved to an (abstract) type-parameter of that sort (`s.provider : P`
/// ⟹ `State`, since `State requires DataProvider[P]`). `None` for a concrete receiver or
/// where no declaring sort is in hand; then an abstract member that is not a declared
/// type-parameter cannot be confirmed and is a loud error.
///
/// `owner` is the spec the projection's receiver is DECLARED by, where its declaration names
/// one ([`projection_owner_spec`], [`field_path_owner_spec`]): a member the receiver's sort only
/// PROVIDES is read from that spec's provision.
#[allow(clippy::too_many_arguments)]
pub(super) fn project_type_member(
    kb: &mut KnowledgeBase,
    arg_ty: &Value,
    member: &str,
    recv_decl_sort: Option<Symbol>,
    owner: Option<ProjectionOwner>,
    selections: &[InstanceSelection],
    rows: RowReading,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<ProjResult, TypeError> {
    // WI-381: resolve a defined-type / alias receiver to its underlying shape first, so
    // every projection reads off the resolved structure (`sort IntStream =
    // Stream[T = Int]` ⟹ project off `Stream[T = Int]`), never the opaque alias — which
    // declares no members, so `s.T` would spuriously fail. A non-alias / opaque /
    // parametric receiver is left unchanged.
    let resolved_recv: Value = match extract_type(kb, arg_ty) {
        TypeExtractor::SortRef(s) => match resolve_alias_shape(kb, s) {
            Some(shape) => Value::term(shape),
            None => arg_ty.clone(),
        },
        _ => arg_ty.clone(),
    };
    let arg_ty = &resolved_recv;
    // `s.Self` — the whole parameterized sort of the receiver (captures every
    // parameter, wide-sort safe). Proposal 070 §1.5: it was `s.Sort` (WI-376), and
    // there is no second spelling — `Sort` is now an ordinary member name.
    if member == crate::intern::SELF_TYPE_NAME {
        return Ok(ProjResult::Grounded(arg_ty.clone()));
    }
    // Concrete: the receiver's type binds the member directly (`List[Int].T = Int`).
    if let Some(p) = extract_type_param(kb, arg_ty, member) {
        return Ok(ProjResult::Grounded(p));
    }
    // The member is not concretely bound. WI-400 (abstract-stays-poly, co-delivering
    // WI-376): a projection off an abstract receiver no longer errors — it STAYS NEUTRAL
    // (a rigid type keyed by receiver + member, compared by the ζ arm of `unify_types`),
    // PROVIDED the member is DECLARED on the receiver's interface. Distinguish:
    //
    //   - a CONCRETE-sort receiver with the member as a declared-but-UNBOUND type
    //     parameter (`peek(l: List) -> l.T`, bare `List` — `T` is `List`'s param, just
    //     not pinned) ⟹ neutral;
    //   - an abstract TYPE-VARIABLE receiver whose declared interface (the enclosing
    //     sort's `requires Spec[recv]`) provides the member (`s.provider.K` where
    //     `s.provider : P` and `State requires DataProvider[P]`, `K` a member of
    //     DataProvider) ⟹ neutral, via [`abstract_var_declares_member`];
    //   - a member NO interface declares (a typo, `l.Nonesuch`) ⟹ a LOUD error.
    //
    // Minting an unconstrained var here (instead of a neutral) would be unsound — it
    // would absorb any demand downstream (`peek(l)` usable as both `Int64` and `String`);
    // the neutral cannot, since the ζ arm only equates it with an IDENTICAL neutral.
    if let Some(s) = sort_functor_of_view(kb, arg_ty) {
        if kb
            .type_params_of_sort(s)
            .iter()
            .any(|d| d.as_str() == member)
        {
            return Ok(ProjResult::Neutral);
        }
        // WI-376 (cross-sort provider DIVERGENT member name): the receiver's sort does not
        // declare `member` ITSELF, but may PROVIDE a spec that declares it under a
        // different carrier-side name (`List provides Iterable[List[T], T]` ⟹ Iterable's
        // `Element` maps to `List`'s `T`). Map `member` through the provides binding to the
        // carrier-side type and ground/neutralize THAT against the receiver — so one
        // signature written in the spec's vocabulary (`c.Element`) grounds on a concrete
        // carrier (`List[T = Int64].Element = Int64`) and stays neutral on a bare one.
        if let Some(r) =
            project_via_provided_spec(kb, arg_ty, s, member, owner, selections, rows, ctx, span)
        {
            return r;
        }
        // A type member that is no parameter — `sort T = Int64`, `sort L = List[T = A]` — is
        // what the written `Sort.Member` is, read at the parameters the receiver's type binds.
        //
        // An `internal` one is refused: a projection carries no scope to ask its visibility
        // from, and an internal member is hidden from outside its sort.
        if let Some(found) = declared_type_member(kb, s, member) {
            if kb.symbols.is_internal(found) {
                return Err(projection_type_error(
                    ctx,
                    span,
                    &format!(
                        "'{member}' is internal to '{}', and a projection off a value does not read an internal member",
                        kb.qualified_name_of(s).to_owned(),
                    ),
                ));
            }
            return match member_at(kb, s, found, Some(arg_ty)) {
                MemberAt::Name => Ok(ProjResult::Grounded(written_member_type(
                    kb,
                    found,
                    false,
                    site_of(arg_ty),
                ))),
                MemberAt::Definition(ty) => Ok(ProjResult::Grounded(ty)),
                MemberAt::Open => {
                    let (expected, actual) = open_member_refusal(kb, s, found);
                    Err(TypeError::Other {
                        site: TypeError::here(),
                        span,
                        context: ctx.clone(),
                        expected,
                        actual,
                    })
                }
            };
        }
        return Err(projection_type_error(
            ctx,
            span,
            &format!(
                "type '{}' has no member '{member}'",
                kb.qualified_name_of(s).to_owned(),
            ),
        ));
    }
    // No concrete sort: an abstract type-variable receiver (a sort type-parameter, e.g.
    // `s.provider : P` — opened to a logic var whose source identity is erased). Neutral
    // iff the param's DECLARED INTERFACE provides the member — the `requires Spec[param]`
    // bounds on the sort that DECLARES the param (`recv_decl_sort`, supplied by
    // `resolve_field_type`). Each such `Spec` lends the param its members
    // (`State requires DataProvider[P]` ⟹ `P` has DataProvider's `K`). A member no bound
    // declares (or no declaring sort in hand) is a loud error, never a silent neutral.
    if let Some(decl_sort) = recv_decl_sort {
        // WI-430: carrier-precise neutral formation. The abstract receiver IS one of
        // `decl_sort`'s type-parameters (`s.provider : P`); only a `requires` bound whose
        // CARRIER is THIS param lends it the member. Consulting the whole `requires` chain
        // (the pre-WI-430 behavior) over-accepts a member projection off the WRONG param
        // when a sort has several params each carrying their own `requires` (`State[P, Q]
        // requires DataProvider[P], OtherProvider[Q]` would wrongly accept `s.provider.M`,
        // `M` being `Q`'s member, off the `P`-typed `s.provider`). Match the receiver's
        // carrier key — the var-id all the param's spellings share (WI-428 `SubjectKey`) —
        // against each bound, the `ExprCarried`-side counterpart of `resolve_rigid_-
        // projection`'s candidate filter (`spec_mentions_key`).
        let carrier_key = match arg_ty {
            Value::Term { id: t, .. } => subject_key_of_term(kb, *t),
            _ => None,
        }
        // WI-1059: a materialized slot spells the parameter as the projection `s.P`, whose
        // head is `ExprCarried` and so has no subject key of its own. Key it by the
        // PARAMETER it names — `<decl_sort>.P`'s alias var, the identity every other
        // spelling of that parameter already resolves to (see [`sym_subject_key`]). This
        // keeps WI-430's carrier precision: `s.P` and `s.Q` key to different params, so a
        // `requires` bound carrying `Q` still does not lend its member to a `P`-typed
        // receiver. It deliberately does NOT distinguish `s.P` from `t.P` — both ARE
        // `State.P`, and which RECEIVER a neutral projects off is the ζ arm's question,
        // decided by comparing receivers structurally, not this bound lookup's.
        .or_else(|| {
            projected_param_of_sort(kb, arg_ty, Some(decl_sort)).map(|p| sym_subject_key(kb, p))
        });
        if let Some(key) = carrier_key {
            if abstract_member_declared_by_requires(kb, decl_sort, key, member) {
                return Ok(ProjResult::Neutral);
            }
        }
        return Err(projection_type_error(
            ctx,
            span,
            &format!(
                "no `requires` bound on '{}' whose carrier is this abstract type parameter \
             declares a member '{member}'; cannot project '{member}'",
                kb.qualified_name_of(decl_sort).to_owned(),
            ),
        ));
    }
    Err(projection_type_error(
        ctx,
        span,
        &format!("cannot project '{member}' off an abstract receiver with no concrete sort",),
    ))
}

/// WI-400/430: does ANY `requires Spec[…]` bound on `decl_sort` lend the abstract type
/// parameter identified by `carrier_key` the member `member`? Consults `decl_sort`'s whole
/// (transitive) `requires` chain, accepting iff some entry [`requires_entry_lends_member`]
/// — i.e. declares `member` AND carries `carrier_key`. The `ExprCarried` neutral-formation
/// gate for an abstract-receiver projection (`s.provider.K`, `s.provider : P` an abstract
/// type-parameter of `decl_sort`); design path-dependent-types.md §1, §4.1.
fn abstract_member_declared_by_requires(
    kb: &mut KnowledgeBase,
    decl_sort: Symbol,
    carrier_key: SubjectKey,
    member: &str,
) -> bool {
    requires_chain(kb, decl_sort)
        .iter()
        .any(|entry| requires_entry_lends_member(kb, entry, carrier_key, member))
}

/// WI-400/428/430 — THE carrier-precise candidate predicate: does a single `requires`
/// entry lend `member` to the type parameter identified by `carrier_key`? Both halves must
/// hold: (a) the required spec DECLARES `member` as one of its type-parameters
/// (`DataProvider` declares `K`), and (b) the spec application MENTIONS `carrier_key` among
/// its binding values — so the bound's carrier IS this param. `requires DataProvider[P]`
/// auto-completes (WI-359 loader normalization) to a named binding carrying `P`, which
/// [`spec_mentions_key`] reads; a positional carrier never survives to here.
///
/// Shared by the two pure-filter sites — the `ExprCarried` neutral gate
/// ([`abstract_member_declared_by_requires`], WI-430) and [`resolve_rigid_projection`]'s
/// rigid-projection candidate collection (WI-428) — so the carrier-precision rule has ONE
/// source of truth: both decide the same soundness question (which bound's carrier is this
/// subject), and a refinement to either half must move both at once.
/// (`ground_rigid_projection_if_concrete` calls the two component checks SEPARATELY — it
/// needs the carrier-mention outcome on its own to drive a self-carrier fallback — so it is
/// deliberately not routed through this helper.)
///
/// NB `spec_mentions_key` matches `carrier_key` in ANY top-level binding value, not strictly
/// the spec's carrier slot — the documented WI-428 conservative reading (a param mentioned
/// as a non-carrier binding still licenses); exact carrier-slot precision is the §5.3
/// normalization end-state, shared with the rigid path.
pub(super) fn requires_entry_lends_member(
    kb: &KnowledgeBase,
    entry: &RequiresEntry,
    carrier_key: SubjectKey,
    member: &str,
) -> bool {
    kb.type_params_of_sort(entry.required_sort)
        .iter()
        .any(|d| d.as_str() == member)
        && spec_mentions_key(kb, &entry.spec, carrier_key)
}

/// WI-376 (cross-sort provider divergent member name): project `member` off a CONCRETE
/// receiver `recv_ty` (sort `recv_sort`) that does not declare `member` itself but PROVIDES
/// a spec that does — under a possibly-different carrier-side name. Reads the carrier's
/// `provides Spec[…]` binding for the spec's `member` parameter (`List provides
/// Iterable[List[T], T]` ⟹ Iterable's `Element` ↦ `List`'s `T`), then grounds that
/// carrier-side type against the receiver's own type-args (`build_pattern_subst`, the same
/// substitution field-type resolution uses). A binding that grounds to a concrete type is
/// `Grounded`; one still resting on an unbound carrier parameter (a BARE receiver) stays
/// `Neutral` — abstract-stays-poly, exactly as a direct unbound type-param would. Returns
/// `None` when no provided spec lends `member` (the caller then surfaces the loud no-member
/// error).
///
/// WHICH SPEC (WI-20260929-0RP29). A member name is a spec PARAMETER's, and two specs a sort
/// provides may each declare one of that name — every entity sort provides the derived `Eq[T =
/// <itself>]` beside whatever it writes. The first provided spec declaring the name used to
/// win, so the reading turned on the order of the `provides` clauses, and over a WITNESS's
/// carrier — whose provision is not among the carrier's own rows — on a derived spec:
///
///   * `Car provides Other[E = String]` then `Sp[E = Int64]`: `Sp.put(s: Sp, k: s.E)` took a
///     `String`, and the member the declaration rule had admitted against this provision's
///     `Int64` added 1 to it (MEASURED, run time);
///   * `BoxHolder provides Holder[C = Box, T = Int64]`: `Holder.get(c: C) -> c.T` over a `Box`
///     was typed `Box` — `Eq`'s `T` — and the `Int64` it returns was read as an entity
///     (MEASURED, run time).
///
/// `owner` is the spec the receiver's declaration names ([`projection_owner_spec`]; for a
/// field path, the `requires` entry that lends the member, [`field_path_owner_spec`]): the
/// member is read from the receiver sort's provision of THAT spec — its own, else the witnesses
/// covering the receiver, which must all agree ([`witnesses_lend_member`]) — and from no other;
/// a provision that leaves the member unbound lends nothing (`None`: the loud no-member error,
/// not another spec's binding of the name). Where the declaration names none, or the sort has
/// no provision of the owner in hand, every provided spec that lends the member must AGREE —
/// on the type, however each spells it ([`proj_results_agree`]) — and two that bind it
/// differently are refused; a provision binding the name, as its spec's carrier parameter, to
/// the provider itself is left out ([`unowned_member_bindings`]): that is the provider, and no
/// member of it.
#[allow(clippy::too_many_arguments)]
fn project_via_provided_spec(
    kb: &mut KnowledgeBase,
    recv_ty: &Value,
    recv_sort: Symbol,
    member: &str,
    owner: Option<ProjectionOwner>,
    selections: &[InstanceSelection],
    rows: RowReading,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Result<ProjResult, TypeError>> {
    // A receiver declared at the sort itself (`c: Foo`) fixes the receiver and nothing else. One
    // declared by a spec's parameter (`c: C` in `Sp`) is the call's reading, and a member the
    // provider's view leaves out is the `?` the call then ties (below), as decision 1 reads it.
    if owner.is_none() {
        if let Some((spec, values)) = member_written_apart(kb, recv_sort, None, member) {
            // Sorted: the refusal reads the same whichever provision is written first.
            let mut types: Vec<String> = values.iter().map(|v| declared_type_display(kb, v)).collect();
            types.sort();
            let msg = format!(
                "type '{recv}' provides '{spec}' more than once, binding its member '{member}' \
                 apart — to {types} — so '{member}' off a '{recv}' names none of them; write the \
                 type meant",
                recv = kb.qualified_name_of(recv_sort).to_owned(),
                spec = kb.qualified_name_of(spec).to_owned(),
                types = types.join(" and to "),
            );
            return Some(Err(projection_type_error(ctx, span, &msg)));
        }
    }
    if let Some(ProjectionOwner { spec, column }) = owner {
        // WI-20261001-80ZV8: DIRECT, ELSE COMPOSED THROUGH THE PROVISION CHAIN. A carrier
        // that reaches the owner only through an intermediate — `MappedStream provides
        // Stream`, `Stream provides Iterable[…, Element = T, E = E]` — has no provision of
        // it to read, and was refused "type 'MappedStream' has no member 'Element'"
        // (MEASURED: three rows of `wi_bh1jz_carrier_arg_projection_test`, once
        // `Iterable.iterator` wrote `c.Element`). The composed view is the one the
        // carrier's dispatch and its constructor fields already read
        // ([`transitive_provider_spec_view_bindings`]).
        let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
        if let Some(bindings) =
            transitive_provider_spec_view_bindings(kb, recv_sort, spec, &mut visited)
        {
            // A spec parameter the provision leaves out is the `?` written there, the spec's
            // carrier parameter excepted, and lends one of its own as a written `?` does — read
            // as no member, a lambda hinted through `f: (u: s.K) -> Int64` met the neutral
            // `s.K` where the written `K = ?` gave it a variable the call then ties (MEASURED).
            let written = match member_binding(kb, &bindings, member) {
                Some(written) => written,
                None if spec_carrier_param(kb, spec)
                    .is_none_or(|c| kb.local_name_of(c) != member)
                    && kb.type_params_of_sort(spec).iter().any(|d| d.as_str() == member) =>
                {
                    let name = kb.intern(member);
                    let vid = kb.fresh_var(name);
                    Value::term(kb.alloc(Term::Var(Var::Global(vid))))
                }
                None => return None,
            };
            // The receiver is the choice of the carrier's type-vars the binding of the column it
            // is declared at says (WI-20261215-AEZR4): `c: C` under `C = Car[V = Int64, W = V]`
            // reads `c.Val = V` at a `Car[V = Int64, W = String]` as `String`. One declared at
            // the spec itself (`s: Self`) is the provider at its own parameters: its slots.
            let carrier_binding = column
                .and_then(|pvid| carrier_binding_of_own(kb, spec, pvid, recv_sort, &bindings));
            let choice = match carrier_binding {
                Some(binding) => ProviderChoice::matched(kb, recv_sort, &binding, recv_ty),
                None => Some(ProviderChoice::at_slots(recv_ty)),
            };
            // A receiver no instance of the sort's own provision is not lent the member by it;
            // a witness covering it may lend it, below (found by /code-review, MEASURED: `c.Val`
            // off a `Car` only `W2 provides Storage[C = Car[V = String, W = Int64], Val = Bool]`
            // covers was "no member").
            if let Some(choice) = choice {
                return provision_lends_binding(kb, recv_sort, &written, &choice, rows).map(Ok);
            }
        }
        match witnesses_lend_member(
            kb, recv_ty, recv_sort, spec, member, selections, rows, ctx, span,
        ) {
            Ok(Some(lent)) => return lent.map(Ok),
            Ok(None) => {}
            Err(e) => return Some(Err(e)),
        }
    }
    let mut lent: Option<(Symbol, ProjResult)> = None;
    for lender in unowned_member_bindings(kb, recv_sort, member) {
        let Some(choice) = lender.choice_at(kb, recv_sort, recv_ty) else {
            continue;
        };
        let spec = lender.spec;
        let Some(this) = provision_lends_binding(kb, recv_sort, &lender.written, &choice, rows)
        else {
            continue;
        };
        let agree = match &lent {
            None => {
                lent = Some((spec, this));
                continue;
            }
            Some((_, prior)) => proj_results_agree(kb, prior, &this),
        };
        if !agree {
            let (first, prior) = lent.expect("a prior lender");
            let msg = format!(
                "type '{}' has a member '{member}' by two specs it provides, which bind it \
                 differently — '{}' to {} and '{}' to {}; project it off a receiver typed \
                 by the spec whose member is meant",
                kb.qualified_name_of(recv_sort).to_owned(),
                kb.qualified_name_of(first).to_owned(),
                show_lent(kb, &prior),
                kb.qualified_name_of(spec).to_owned(),
                show_lent(kb, &this),
            );
            return Some(Err(projection_type_error(ctx, span, &msg)));
        }
    }
    lent.map(|(_, r)| Ok(r))
}

/// A lent member, for a refusal that names two lenders.
fn show_lent(kb: &KnowledgeBase, r: &ProjResult) -> String {
    match r {
        ProjResult::Grounded(v) => format!("`{}`", type_display_name_value(kb, v)),
        ProjResult::Neutral => "a type its receiver leaves open".to_string(),
    }
}

/// A provision's binding of the spec parameter `member`, by its name.
fn member_binding(kb: &KnowledgeBase, bindings: &[(Symbol, Value)], member: &str) -> Option<Value> {
    bindings
        .iter()
        .find(|(p, _)| kb.local_name_of(*p) == member)
        .map(|(_, b)| b.clone())
}

/// WHERE A RECEIVER'S DECLARATION NAMES NO SPEC: the bindings of `member` its sort's own
/// provisions write, each with its spec — every provided spec that declares the name and binds
/// it, EXCEPT one that binds it to THE PROVIDER ITSELF as the spec's carrier parameter (the
/// derived `Eq[T = Car]`: `c.T` is not `Car`, write `c.Self`). The exception is a fact of the
/// PROVISION, not of the parameter's name: [`spec_carrier_param_or_sole`] answers "a parameter
/// some operation takes", which for a spec receiving on itself is its ELEMENT (`push(s: Stack,
/// x: T)`), and asked of the name alone it dropped `IntStack provides Stack[T = Int64]`'s `T` —
/// "type 'IntStack' has no member 'T'" for a program that ran, and, beside a second spec
/// declaring the name, the other spec's binding read in silence (MEASURED). So the binding must
/// name the provider too — the second gate that predicate's own doc asks of a new consumer.
/// Shared by the call ([`project_via_provided_spec`]) and the declaration rule's reader, so the
/// two read one selection.
///
/// A spec parameter the provision leaves out is the `?` written there, the spec's carrier
/// parameter excepted, and lends one of its own here as a written `?` does: read as no member,
/// `k: c.K` over a `Car` that leaves `K` out was refused "type 'Car' has no member 'K'" where the
/// written `K = ?` lent it (MEASURED).
/// A member the provider's own provisions at two applications bind apart ([`member_written_apart`])
/// lends nothing here: the provider's view of the spec leaves it out, and read as a left-out
/// member it lent a fresh `?`, so `-> c.Elem = 5` loaded and handed its `5` to a `String` reader.
/// The call refuses it, naming both ([`project_via_provided_spec`]).
pub(super) fn unowned_member_bindings(
    kb: &mut KnowledgeBase,
    recv_sort: Symbol,
    member: &str,
) -> Vec<UnownedLender> {
    // `directly_provided_specs` dedups CANONICALLY — and drops nothing this loop could reach:
    // every step below reads `spec` canonically, so a second, raw-different copy of a spec
    // already tried answers exactly as the first did.
    let mut out = Vec::new();
    for spec in directly_provided_specs(kb, recv_sort) {
        if !kb
            .type_params_of_sort(spec)
            .iter()
            .any(|d| d.as_str() == member)
        {
            continue;
        }
        if member_written_apart(kb, recv_sort, Some(spec), member).is_some() {
            continue;
        }
        let Some(bindings) = provider_spec_view_bindings(kb, recv_sort, spec) else {
            continue;
        };
        let names_carrier = spec_carrier_param_or_sole(kb, spec)
            .is_some_and(|p| kb.local_name_of(p) == member);
        let written = match member_binding(kb, &bindings, member) {
            Some(written) => written,
            None if spec_carrier_param(kb, spec).is_some_and(|p| kb.local_name_of(p) == member) => {
                continue
            }
            None => {
                let name = kb.intern(member);
                let vid = kb.fresh_var(name);
                Value::term(kb.alloc(Term::Var(Var::Global(vid))))
            }
        };
        let is_the_provider = names_carrier && composed_self_reference(kb, recv_sort, &written);
        if !is_the_provider {
            let carrier_binding = own_carrier_binding(kb, spec, recv_sort, &bindings);
            out.push(UnownedLender {
                spec,
                written,
                carrier_binding,
            });
        }
    }
    out
}

/// A provision of the receiver's own sort lending a member ([`unowned_member_bindings`]): its
/// spec, its binding of the member, and its carrier binding where it writes the sort itself.
pub(super) struct UnownedLender {
    pub(super) spec: Symbol,
    pub(super) written: Value,
    carrier_binding: Option<Value>,
}

impl UnownedLender {
    /// The choice of the sort's type-vars a receiver of type `recv_ty` is under this provision
    /// ([`ProviderChoice`]): its carrier binding matched against the receiver, or the receiver's
    /// slots where the provision writes the sort at no column. `None` where the receiver is no
    /// instance of the carrier binding: the provision lends it nothing.
    pub(super) fn choice_at(
        &self,
        kb: &mut KnowledgeBase,
        recv_sort: Symbol,
        recv_ty: &Value,
    ) -> Option<ProviderChoice> {
        match &self.carrier_binding {
            Some(binding) => ProviderChoice::matched(kb, recv_sort, binding, recv_ty),
            None => Some(ProviderChoice::at_slots(recv_ty)),
        }
    }
}

/// WI-20261215-AEZR4 — the carrier binding of `carrier`'s provision view `view` of `spec`, for a
/// receiver declared at the carrier sort itself (`c: Car`): the provision's binding of the spec's
/// carrier column ([`clause_carrier_param`]) where that is an application of the carrier
/// ([`carrier_binding_of_own`]). `None` for a spec receiving on itself
/// ([`spec_is_self_representing`]), whose provider IS such a receiver, at its own parameters —
/// another column binding the carrier (`Sp[T = Car[V = ?]]` beside `pick(x: T, s: Self)`) is an
/// instance apart — and for a provision writing the carrier at no column.
pub(super) fn own_carrier_binding(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    carrier: Symbol,
    view: &[(Symbol, Value)],
) -> Option<Value> {
    if spec_is_self_representing(kb, spec) {
        return None;
    }
    let param = clause_carrier_param(kb, spec)?;
    let pvid = type_param_vid_in_sort(kb, spec, param)?;
    carrier_binding_of_own(kb, spec, pvid, carrier, view)
}

/// WI-20261122-CXR5B — `member` off a `recv_sort`, where the sort's OWN provisions of a spec
/// declaring it are at two applications that bind it apart ([`own_bindings_apart`]: `P provides
/// Sp[C = Self, Elem = Int64]` beside `[C = Self, Elem = String]`): that spec (`owner`, or each
/// the sort provides directly) and the types written for the member. A projection fixes the
/// receiver and nothing else, so `c.Elem` off a `c: P` is either type, and it is refused as a call
/// that leaves a type-var open between two provisions is (decision 1 of
/// `docs/design/spec-carrier-set.md`). It read the first written provision. Asked only where the
/// receiver's declaration names no spec: one declared by the spec's parameter is the call's
/// reading, where the member left out of the view is a `?` the call ties.
fn member_written_apart(
    kb: &KnowledgeBase,
    recv_sort: Symbol,
    owner: Option<Symbol>,
    member: &str,
) -> Option<(Symbol, SmallVec<[Value; 2]>)> {
    let specs: SmallVec<[Symbol; 4]> = match owner {
        Some(spec) => SmallVec::from_elem(spec, 1),
        None => directly_provided_specs(kb, recv_sort),
    };
    specs.into_iter().find_map(|spec| {
        if !kb.type_params_of_sort(spec).iter().any(|d| d.as_str() == member) {
            return None;
        }
        own_bindings_apart(kb, recv_sort, spec)
            .into_iter()
            .find(|(p, _)| short_name_of(kb.local_name_of(*p)) == member)
            .map(|(_, values)| (spec, values))
    })
}

/// Do two provisions lend one member the same type? The same type however it is SPELLED
/// ([`types_agree`]): compared by structural identity, a row parameter
/// in its two spellings (`E = EC` beside `E = {EC}`), a row beside the row it splices to, and an
/// alias beside what it names were each "bound differently" (MEASURED: programs that ran).
fn proj_results_agree(kb: &mut KnowledgeBase, a: &ProjResult, b: &ProjResult) -> bool {
    match (a, b) {
        (ProjResult::Grounded(x), ProjResult::Grounded(y)) => types_agree(kb, x, y),
        (ProjResult::Neutral, ProjResult::Neutral) => true,
        _ => false,
    }
}

/// Are `x` and `y` one type — the same once each alias in them reads as what it names (`MyInt`
/// as `Int64`), and for a ROW the same labels, tails and absences in whatever order, a label
/// standing where a row does read as the row holding it?
///
/// NOT "EACH A SUBTYPE OF THE OTHER": the relation reads an unwritten slot as any type and a
/// named tuple by its labels, so `List` agreed with `List[T = Int64]`, `{Error}` with `{Error[T =
/// String]}` and `(a: Int64, b: Int64)` with `(b: Int64, a: Int64)` — two types, and the
/// first-written provision then lent the member, so the verdict, and for the tuples the value
/// computed, turned on the order of the `provides` clauses (MEASURED: review 9).
pub(super) fn types_agree(kb: &mut KnowledgeBase, x: &Value, y: &Value) -> bool {
    if views_structurally_equal(kb, x, y) {
        return true;
    }
    let (x, y) = (dealiased(kb, x), dealiased(kb, y));
    if views_structurally_equal(kb, &x, &y) {
        return true;
    }
    // Beside a row, what stands for one — a label, a row projection (`c.EC`) — is the row
    // holding it: `E = EC` and `E = {EC}` bind one row.
    let is_row = |kb: &KnowledgeBase, v: &Value| matches!(type_head(kb, v), TypeHead::EffectsRows);
    match (is_row(kb, &x), is_row(kb, &y)) {
        (true, false) => row_agrees(kb, &x, &y),
        (false, true) => row_agrees(kb, &y, &x),
        (true, true) => rows_equal(kb, &x, &y),
        (false, false) => false,
    }
}

/// [`types_agree`] of a row and what stands for one beside it: a row that is nothing but a tail
/// (`{X}`) is that tail; otherwise `other` is the row holding it. Both readings are symmetric,
/// so either side may be the row.
fn row_agrees(kb: &mut KnowledgeBase, row: &Value, other: &Value) -> bool {
    match sole_row_tail(kb, row) {
        Some(tail) => types_agree(kb, &tail, other),
        None => {
            let other = row_holding(kb, other);
            rows_equal(kb, row, &other)
        }
    }
}

/// Are `x` and `y` one ROW: the same labels present and absent, each read through its aliases
/// and compared as written, and the same tails?
fn rows_equal(kb: &mut KnowledgeBase, x: &Value, y: &Value) -> bool {
    let mut same = |kb: &mut KnowledgeBase, l: &Value, m: &Value| {
        let (l, m) = (dealiased(kb, l), dealiased(kb, m));
        views_structurally_equal(kb, &l, &m)
    };
    rows_correspond(kb, x, y, &mut same) && rows_correspond(kb, y, x, &mut same)
}

/// The tail of a row that is nothing but a tail (`{X}`): that row IS `X`.
fn sole_row_tail(kb: &mut KnowledgeBase, row: &Value) -> Option<Value> {
    let inner = effects_rows_inner(kb, row)?;
    if kb.effect_ctor_of(&inner) != Some(EffectCtor::Open) {
        return None;
    }
    let key = kb.intern("tail");
    named_child_value(kb, &inner, key)
}

/// What ONE provision of the receiver's own sort lends through its binding `written` of a
/// member — written in that sort's parameters — at the choice of them a receiver is, or `None`
/// when it lends nothing there ([`lent_member`]).
fn provision_lends_binding(
    kb: &mut KnowledgeBase,
    recv_sort: Symbol,
    written: &Value,
    choice: &ProviderChoice,
    rows: RowReading,
) -> Option<ProjResult> {
    // Ground the carrier-side type (`List`'s `T`) at the choice of the carrier's type-vars the
    // receiver is (WI-20261215-AEZR4), so a concrete `List[T = Int64]` grounds `Element` to
    // `Int64`; a bare `List` leaves it an unbound `T` ⟹ neutral. Under `C = Car[V = Int64, W =
    // V], Val = V` a `Car[V = Int64, W = String]` lends `Val` as its `W`'s `String`: read at its
    // `V` slot by name, `f(c: Car[V = Int64, W = String], k: c.Val)` took an `Int64` (MEASURED).
    let grounded = match choice.pattern_subst(kb, recv_sort) {
        Some(s) => walk_pattern_field_type_deep(kb, &s, written),
        None => written.clone(),
    };
    if let Some(opened) = provision_variables_opened(kb, recv_sort, written, &grounded) {
        return Some(ProjResult::Grounded(opened));
    }
    lent_member(kb, written, grounded, rows)
}

/// WI-20261001-80ZV8 — `at_receiver`, the provision's binding `written` read at a receiver,
/// with the variables the PROVISION wrote opened ([`ProvisionOpening`]): `Car provides Sp[T =
/// Car[V = ?]]` lends `s.T` as a `Car` at a fresh variable, any `Car` — as the bare `T =
/// Car` does, its slot left out (proposal 070 §1.3). Left as written, the `?` made
/// the binding not ground and the projection stayed a neutral `s.T`, which no argument is
/// (MEASURED: `pick.o (op-arg): expected s.T, got Car[V = String]`).
///
/// LENT EXACTLY WHERE THE BINDING WOULD BE WITH ITS `?`s FILLED, and `None` otherwise — the
/// question is [`lent_member`]'s, asked of the binding with a concrete type standing where
/// each of the provision's variables does. So a binding still resting on a parameter of the
/// carrier that the receiver does not write stays neutral, and so does one resting on a
/// variable of the RECEIVER's own type (`Car[V = List[T = ?e]]`): neither is the provision's,
/// and opening it would give each read of one projection a type of its own. An effect-row
/// member is left to [`lent_member`] whole: an unwritten row lends nothing (WI-396).
///
/// The result is the one non-ground type this reader answers `Grounded` with, and its
/// variables are fresh to this reading: the argument, or the expected type, that meets it
/// says which `Car` it is.
fn provision_variables_opened(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    written: &Value,
    at_receiver: &Value,
) -> Option<Value> {
    if matches!(type_head(kb, at_receiver), TypeHead::EffectsRows) {
        return None;
    }
    ProvisionOpening::instance_where_nothing_else_is_open(kb, carrier, written, at_receiver)
}

/// WI-20261020-NNQ1S — how a provision's binding of an EFFECT-ROW member reads at a receiver
/// ([`lent_member`]); a [`Discharge`] carries it to every projection it reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum RowReading {
    /// A row lends itself where it is ground, and an unwritten one lends nothing (WI-484 vs
    /// WI-396). Every reading but the one below.
    Ground,
    /// A row resting on a RIGID lends itself as well: `Car provides Sp[E = {EC}]` at a receiver
    /// `Car[V = Int64, EC = R]`, `R` the enclosing operation's own row parameter, lends `s.E`
    /// as `{R}` — the row the receiver's type writes, which a rigid fixes as a ground row does
    /// ([`type_is_determined`]) and which nothing downstream can bind. Read as [`Self::Ground`]
    /// it lends nothing, and `Sp.get(a)` beside no member was refused "type 'Car' has no member
    /// 'E'", where the same call at `EC = {}` ran (MEASURED, 2026-11-21, on main as well). A
    /// row resting on a FLEXIBLE variable is still unwritten, and lends nothing.
    ///
    /// THE RETRY OF A SPEC CALL WHOSE RECEIVER'S OVERRIDE THREADS NOTHING, and nothing else
    /// (`check_apply_iter`). Where the spec's projections do not read at a concrete receiver, a
    /// call is typed by its override's own signature (WI-606, [`concrete_override_threaded`]),
    /// which says more than the spec's — the override returns its carrier where the spec
    /// returns `Sp` — and what that reading gives its callers is what it was. A member that
    /// does not fit the spec is no override of it (WI-20260930-FB53M), so its call is typed by
    /// the spec's signature, which had no reading there.
    RigidsFixed,
}

/// A provision's binding of a member (`written`), as it reads at a receiver (`at_receiver`).
///
/// WI-484 (vs WI-396): an EFFECT-row member projects via `provides` ONLY when the provision
/// WROTE a GROUND row (`List provides Stream[T, {}]` ⟹ `l.E = {}`). Reading back a written,
/// ground effect is sound — it is NOT the "silent pure default" WI-396 excluded
/// (reconstructing `{}` for an UNwritten effect). A non-ground / unwritten effect binding
/// lends nothing → loud missing-member, preserving WI-396 for the case it actually guarded.
///
/// Grounded ONLY when the result is FULLY concrete (deep [`type_is_ground`], not a
/// head-only check): a structured binding still resting on an unbound carrier param (`Element
/// = Pair[A, B]` on a bare receiver) stays NEUTRAL, never a Grounded type that would absorb
/// demand downstream. A row that names a cell of the receiver's own (`{Modify[k]}`) is
/// concrete: it is what the member is there, and nothing a later pass could decide.
///
/// An effect row resting on a rigid lends itself under [`RowReading::RigidsFixed`] alone.
fn lent_member(
    kb: &KnowledgeBase,
    written: &Value,
    at_receiver: Value,
    rows: RowReading,
) -> Option<ProjResult> {
    let is_effect_member = matches!(type_head(kb, written), TypeHead::EffectsRows);
    let is_ground = type_is_ground(kb, &at_receiver);
    if is_effect_member && !is_ground {
        let fixed = rows == RowReading::RigidsFixed && type_is_determined(kb, &at_receiver);
        return fixed.then_some(ProjResult::Grounded(at_receiver));
    }
    Some(if is_ground {
        ProjResult::Grounded(at_receiver)
    } else {
        ProjResult::Neutral
    })
}

/// [`witnesses_covering`] narrowed to the witness the call NAMES for `spec` in a bracket, where it
/// names one (`named`, [`pinned_witness_for`]): which of the covering witnesses the call reaches
/// is said there — by the call's dispatch ([`goal_at_named_witness`]) and by the projections its
/// return reads ([`witnesses_lend_member`]) alike.
pub(super) fn covering_witnesses_named(
    kb: &mut KnowledgeBase,
    recv_ty: &Value,
    recv_sort: Symbol,
    spec: Symbol,
    named: Option<Symbol>,
) -> Vec<(ProvidesRow, Substitution)> {
    let mut covering = witnesses_covering(kb, recv_ty, recv_sort, spec);
    if let Some(named) = named {
        let named = kb.canonical_sort_sym(named);
        covering.retain(|(row, _)| kb.canonical_sort_sym(row.provider) == named);
    }
    covering
}

/// A goal that a call naming its witness (`Holder.size[Holder = OptIntBoxH](box(v: none))`) states
/// at a receiver no provision matches as it stands — a slot no type decides, `Box[V = Option]`
/// behind witnesses at `Box[V = Option[T = Int64]]` and `[… = String]` — read at the instance
/// `witness` provides the spec at: its carrier parameter's binding replaced by that witness's
/// carrier view instantiated at the receiver ([`covering_witnesses_named`]). The bracket says
/// which covering witness the call reaches, the reading its return's projection takes
/// ([`witnesses_lend_member`]).
///
/// `None` where the spec has no carrier parameter, the goal does not bind it, its binding has no
/// sort, or `witness` does not cover the receiver at exactly one provision: the call's selection
/// then names no instance at these bindings, which step 0 of the resolution refuses. (A witness
/// providing one spec twice is refused at load on its own account, "ambiguous instance".)
pub(super) fn goal_at_named_witness(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    witness: Symbol,
) -> Option<SortGoal> {
    let param = spec_carrier_param(kb, goal.spec_sort)?;
    let short = short_name_of(kb.local_name_of(param)).to_owned();
    let at = goal
        .bindings
        .iter()
        .position(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)?;
    let recv = goal.bindings[at].1.clone();
    let recv_sort = sort_functor_of_view(kb, &recv)?;
    let [(row, inst)] = &covering_witnesses_named(kb, &recv, recv_sort, goal.spec_sort, Some(witness))[..]
    else {
        return None;
    };
    let (view, _) = witness_dispatch_carrier_value(kb, goal.spec_sort, row.provider, &row.spec_view)?;
    let mut narrowed = goal.clone();
    narrowed.bindings[at].1 = resolve_type_deep_value(kb, inst, &view);
    Some(narrowed)
}

/// A WITNESS provision of `spec` whose carrier view covers a receiver: the witness, and the
/// witness's parameters as the receiver's type instantiates them (`ListOrd provides Ord[T =
/// List[T = E]]` at a `List[T = Int64]` is `E = Int64`). A witness's provision is filed under
/// the witness, not under its carrier (`BoxHolder provides Holder[C = Box, T = Int64]` is no
/// row of `Box`), and its bindings are written in the WITNESS's parameters.
pub(super) fn witnesses_covering(
    kb: &mut KnowledgeBase,
    recv_ty: &Value,
    recv_sort: Symbol,
    spec: Symbol,
) -> Vec<(ProvidesRow, Substitution)> {
    let recv_canon = kb.canonical_sort_sym(recv_sort);
    let rows: Vec<ProvidesRow> = provides_rows_of_spec(kb, spec).collect();
    let mut out = Vec::new();
    for row in rows {
        let Some((view, base)) =
            witness_dispatch_carrier_value(kb, spec, row.provider, &row.spec_view)
        else {
            continue;
        };
        if base != recv_canon {
            continue;
        }
        let mut at = Substitution::new();
        if unify_types(kb, &mut at, &view, recv_ty) {
            out.push((row, at));
        }
    }
    out
}

/// What the WITNESSES of `spec` covering the receiver lend a projection of `member`. `Ok(None)`:
/// no witness of `spec` covers this receiver. `Ok(Some(None))`: those that do lend nothing — the
/// member is unbound in each. EVERY covering witness is asked, and they must AGREE, one leaving
/// the member unbound included: a call reaches one of them, and which is the dispatch's to say,
/// not this reading's. Merged — the witness leaving it unbound passed over, two binding it
/// differently answered by a neutral — the call read one witness's binding off a value another
/// witness's member returned (MEASURED: `BoxHolderA provides Holder[C = Box]` returning a
/// `String` beside `BoxHolderB provides Holder[C = Box, T = Int64]`, at run time), and the
/// disagreement surfaced as a mismatch naming the callee's own parameter (`c.T`).
#[allow(clippy::too_many_arguments)]
fn witnesses_lend_member(
    kb: &mut KnowledgeBase,
    recv_ty: &Value,
    recv_sort: Symbol,
    spec: Symbol,
    member: &str,
    selections: &[InstanceSelection],
    rows: RowReading,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<Option<Option<ProjResult>>, TypeError> {
    // THE WITNESS THE CALL NAMES lends the member alone: which of the covering witnesses the call
    // reaches IS said there. Asked of every one, `Holder.get[Holder = BoxHolderA](…)` was refused
    // as "not this projection's to say" when a second witness bound the member otherwise
    // (MEASURED: review 9).
    let named = pinned_witness_for(kb, selections, spec);
    let covering = covering_witnesses_named(kb, recv_ty, recv_sort, spec, named);
    let mut lent: Option<(Symbol, Option<ProjResult>)> = None;
    for (row, at) in covering {
        let this = member_binding(kb, &row.bindings(kb), member).and_then(|written| {
            let at_receiver = resolve_type_deep_value(kb, &at, &written);
            lent_member(kb, &written, at_receiver, rows)
        });
        let agree = match &lent {
            None => {
                lent = Some((row.provider, this));
                continue;
            }
            Some((_, None)) => this.is_none(),
            Some((_, Some(prior))) => this
                .as_ref()
                .is_some_and(|this| proj_results_agree(kb, prior, this)),
        };
        if !agree {
            let (first, prior) = lent.expect("a prior witness");
            let show = |kb: &KnowledgeBase, r: &Option<ProjResult>| match r {
                Some(r) => format!("binds it to {}", show_lent(kb, r)),
                None => "leaves it unbound".to_string(),
            };
            let msg = format!(
                "type '{}' is covered by two witnesses of '{}' that do not agree on its member \
                 '{member}' — '{}' {} and '{}' {}; which of them a call reaches is not this \
                 projection's to say, so write the type meant instead of projecting it",
                kb.qualified_name_of(recv_sort).to_owned(),
                kb.qualified_name_of(spec).to_owned(),
                kb.qualified_name_of(first).to_owned(),
                show(kb, &prior),
                kb.qualified_name_of(row.provider).to_owned(),
                show(kb, &this),
            );
            return Err(projection_type_error(ctx, span, &msg));
        }
    }
    Ok(lent.map(|(_, r)| r))
}

/// The spec whose member a FIELD-PATH projection names (`s.provider.K`): where the path's last
/// field is declared at a type PARAMETER of the sort holding it (`entity state(provider: P)`),
/// the spec that sort REQUIRES of the parameter and that declares the member (`State requires
/// DataProvider[P = P]`) — the bound that makes the projection well-formed at all
/// ([`requires_entry_lends_member`]). `None` where the field is declared at a concrete sort, or
/// no single bound lends the member. Without it the instance's provider was asked what it lends
/// by AGREEMENT, and one that also provides another spec with a member of that name was refused
/// as ambiguous — advised to project "off a receiver typed by the spec", which a field cannot be
/// (MEASURED: a program that ran).
fn field_path_owner_spec(
    kb: &mut KnowledgeBase,
    receiver: &Value,
    member: &str,
    arg_types: &HashMap<Symbol, Value>,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Option<Symbol> {
    let segs = receiver_path_segs(kb, receiver)?;
    let (&field, base) = segs.split_last()?;
    let (&head, fields) = base.split_first()?;
    let mut holder_ty = arg_types.get(&head)?.clone();
    for &f in fields {
        holder_ty = resolve_field_type(kb, &holder_ty, f, ctx, span).ok()?.0;
    }
    let holder = sort_functor_of_view(kb, &holder_ty)?;
    // The field's DECLARED type, the same on every constructor that declares it.
    let mut declared: Option<TermId> = None;
    for ctor in kb.field_constructors_of_sort(holder) {
        let Some(fields) = kb.entity_field_types(ctor) else {
            continue;
        };
        let Some((_, d)) = fields.iter().find(|(f, _)| *f == field) else {
            continue;
        };
        let Value::Term { id, .. } = d else {
            return None;
        };
        if declared.is_some_and(|prior| prior != *id) {
            return None;
        }
        declared = Some(*id);
    }
    let declared = declared.filter(|t| is_type_param_value(kb, *t))?;
    let key = subject_key_of_term(kb, declared)?;
    let mut owners: Vec<Symbol> = Vec::new();
    for entry in requires_chain(kb, holder) {
        if requires_entry_lends_member(kb, &entry, key, member) {
            let spec = kb.canonical_sort_sym(entry.required_sort);
            if !owners.contains(&spec) {
                owners.push(spec);
            }
        }
    }
    match owners[..] {
        [spec] => Some(spec),
        _ => None,
    }
}

/// WI-20260929-0RP29 — the spec whose member a projection `r.member` names, read off the
/// DECLARATION of its receiver `r`, an operation's parameter:
///
///   * typed by a sort that declares `member` — `s: Sp` makes `s.E` `Sp`'s `E`, whatever
///     provider the argument is;
///   * typed by a parameter of the sort that declares the operation, which declares `member` —
///     `Holder.get(c: C) -> c.T` reads `Holder`'s `T` for the carrier that goes in `C`.
///
/// `None` for a field path, a receiver that is no operation parameter (a `let`), and a
/// receiver declared at a concrete sort that only provides the member.
pub(super) fn projection_owner_spec(
    kb: &KnowledgeBase,
    receiver: &Value,
    member: &str,
) -> Option<Symbol> {
    projection_owner(kb, receiver, member).map(|owner| owner.spec)
}

/// The spec a projection's receiver is declared by ([`projection_owner_spec`]), with the column
/// it is declared at.
#[derive(Clone, Copy)]
pub(super) struct ProjectionOwner {
    pub(super) spec: Symbol,
    /// WI-20261215-AEZR4 — the spec's own parameter the receiver is declared at (`c: C`), whose
    /// binding a provision's receiver is matched against for the choice of its provider's
    /// type-vars it is ([`ProviderChoice`]). `None` for a receiver declared at the spec itself
    /// (`s: Sp`, `s: Self`), which is the provider at its own parameters, and for a field path.
    pub(super) column: Option<VarId>,
}

/// [`projection_owner_spec`], with the column the receiver is declared at.
pub(super) fn projection_owner(
    kb: &KnowledgeBase,
    receiver: &Value,
    member: &str,
) -> Option<ProjectionOwner> {
    let param = extract_sort_ref_sym(kb, receiver)?;
    let op = impl_parent_of_op(kb, param)?;
    let info = crate::kb::op_info::lookup_operation_info(kb, op)?;
    let (_, declared) = info.params.iter().find(|(p, _)| *p == param)?;
    let declares = |kb: &KnowledgeBase, sort: Symbol| {
        kb.type_params_of_sort(sort)
            .iter()
            .any(|d| d.as_str() == member)
    };
    // A parameter first: its reference reads as a sort's.
    if let Some(vid) = declared_type_param_vid(kb, declared) {
        let parent = impl_parent_sort_of_op(kb, op)?;
        let own = sort_type_params_as_pairs(kb, parent)
            .iter()
            .any(|(_, t)| matches!(kb.get_term(*t), Term::Var(Var::Global(v)) if *v == vid));
        return (own && declares(kb, parent)).then_some(ProjectionOwner {
            spec: parent,
            column: Some(vid),
        });
    }
    let sort = sort_functor_of_view(kb, declared)?;
    declares(kb, sort).then_some(ProjectionOwner {
        spec: sort,
        column: None,
    })
}

/// WI-383: the `requires`-clause specs of an OPERATION, decoded to `RequiresEntry`s —
/// the op-type-param analogue of [`requires_chain`] (which reads a SORT's
/// `SortRequiresInfo`). An op type-param `getV.T` is lent its members by the operation's
/// OWN `requires Spec[C = T]` clause, stored on `OperationInfo.requires`. Each spec
/// application becomes one entry (`required_sort` = the spec base functor).
///
/// LIMITATION (vs the sort path): this reads the op's DIRECT requires only — it does NOT
/// transitively close (a member declared by a *transitively* required spec, e.g.
/// `requires Ord[T]` lending `Eq`'s members, is not reached). The candidate filter
/// then finds no bound, so the projection is conservatively rejected (sound — never a
/// wrong ground type). Transitive op-requires lending is deferred (no motivating driver).
/// WI-20260919-HXGXF — does ANY requirement in the loaded program name `spec`?
///
/// The demand gate for `type_value_derive`: deriving a `TypeValue` row for every sort
/// grows the provider relation by 77% and costs ~113ms per load, of which only 5ms is the
/// derivation itself — the rest is every downstream pass walking a bigger relation
/// (measured with `ANTHILL_LOAD_TIMING=1`, 3-run averages). Nothing requires `TypeValue`
/// yet, so without this gate the whole cost is paid for evidence no one asks for.
///
/// BOTH LEVELS, because a requirement can be written at either and the gate is only sound
/// if it sees both: a sort-level `requires` rides a `SortRequiresInfo` fact, an
/// operation-level one rides `OperationInfo.requires` and emits no such fact. Checking
/// only the relation would have missed exactly the spelling this feature's own tests use
/// (`operation tv[B](…) requires TypeValue[T = B]`).
///
/// SHORT-CIRCUITS on the first hit, so the cost falls on the case where the answer is NO
/// — which is the case the gate exists to make cheap, and is why the sort-level relation
/// scan (one pass, no per-sort lookups) is tried first.
///
/// MEASURED at ~23ms on a ~940ms stdlib load when the answer is NO, dominated by one
/// `lookup_operation_info` per operation. That is the price of not paying the ~113ms the
/// unconditional derivation costs, and the net against baseline is within run-to-run
/// noise. A pre-filter on the fact's own `requires` field would cut most of it and was
/// tried; it is left out because the emptiness test wants a carrier-agnostic list read
/// and the saving is below the measurement floor here.
///
/// This is a gate, not an analysis: it answers "does anyone ask?", not "which carriers do
/// they ask about". The precise question needs the concrete bindings at call sites, which
/// only exist after the typer — and this pass must run before it.
///
/// (`SortDomain` and `Fillable` had a gate of their own here until proposal 077 S3.1, which
/// derives their rows for every sort.)
pub(crate) fn any_requirement_names_spec(kb: &KnowledgeBase, spec: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(spec);
    let named = |s: Symbol| kb.canonical_sort_sym(s) == canon;
    if let Some(req_sym) = kb.try_resolve_symbol("anthill.reflect.SortRequiresInfo") {
        for rid in kb.rules_by_functor(req_sym) {
            if !kb.is_fact(rid) {
                continue;
            }
            let head = kb.rule_head_value(rid);
            if let Some(v) = crate::kb::op_info::head_field_value(kb, &head, "spec") {
                if spec_base_functor(kb, &v).is_some_and(named) {
                    return true;
                }
            }
        }
    }
    // The operation-level half, over the `OperationInfo` RELATION rather than over a list
    // of sorts. A first cut walked `eq_derive::composite_sorts`, which is the
    // ENTITY-BEARING sorts — and so missed every operation of a sort that declares no
    // entity, which is exactly the shape this feature's own tests use (`sort D` holding
    // only operations). Measured: three of five acceptance rows went red because the gate
    // never opened for them.
    //
    // Decoded through the SAME reader the dictionary layout uses
    // (`op_requires_entries`), so the gate and the consumer cannot disagree about what a
    // clause names — a conjunction `requires A, B` in particular, which lowers to one
    // `conjunction(..)` value and would hide both specs from a shape test.
    let Some(op_info_sym) = kb.try_resolve_symbol("anthill.reflect.OperationInfo") else {
        return false;
    };
    for rid in kb.rules_by_functor(op_info_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let Some(name_tid) = crate::kb::op_info::head_field_term(kb, &head, "name") else {
            continue;
        };
        let op = match kb.get_term(name_tid) {
            Term::Ref(s) | Term::Ident(s) => *s,
            Term::Fn { functor, .. } => *functor,
            _ => continue,
        };
        if op_requires_entries(kb, op)
            .iter()
            .any(|e| named(e.required_sort))
        {
            return true;
        }
    }
    // WI-20260921-28TAT — THE THIRD SPELLING: a PROVISION CONDITION,
    // `TypeValuePattern provides TypePattern[T = T] :- TypeValue[T = T]` (proposal 071; it
    // was `Error provides ErrorTag[T = T] :- TypeValue[T = T]` until WI-20261016-YM8HD
    // retired `ErrorTag`, and the measurement below is of that row). A condition is a
    // requirement in every sense that matters here — it is a goal the resolver must
    // discharge to select the instance — but it rides a `ProvidesConditionInfo` fact and so is named by
    // NEITHER relation above: not `SortRequiresInfo` (it is not the sort's own clause)
    // and not `OperationInfo.requires` (no operation declares it).
    //
    // MEASURED, and it is the failure this leg exists to stop. With `Error.reify
    // requires ErrorTag[T = T1]` and `Error provides ErrorTag[T = T] :- TypeValue[T = T]`
    // the ONLY demand for `TypeValue` in the whole program is that condition. The gate
    // answered NO, `type_value_derive` emitted no rows at all, and every `ErrorTag`
    // resolution in the program then failed on its own condition — including
    // `ErrorTag[T = Boom]` at a call that pins `Boom` outright. It failed SILENTLY: an
    // unresolved op-scoped dep is a `None` slot, so the boundary simply stopped narrowing
    // and 23 call sites went unevidenced with nothing printed.
    //
    // The gate's own doc says it answers "does anyone ask?"; a condition asks. Scanning
    // the relation directly rather than through `provision_conditions`, which is
    // CARRIER-keyed and would need a sort to ask about — the question here is
    // program-wide.
    if let Some(cond_sym) = kb.try_resolve_symbol("anthill.reflect.ProvidesConditionInfo") {
        for rid in kb.rules_by_functor(cond_sym) {
            let Some((_, _, condition)) = decoded_condition_row(kb, rid) else {
                continue;
            };
            // A slot condition (`O: Ord[T]`) asks for its spec as a plain one does.
            if condition_names_spec(kb, condition.spec(), canon) {
                return true;
            }
        }
    }
    false
}

/// WI-20260921-28TAT — does this provision condition name `canon`?
///
/// THROUGH [`spec_base_functor`], NOT [`push_op_requires_clause`]. The two clause
/// channels have DIFFERENT SHAPES and the first cut used the wrong one: an op-`requires`
/// clause is a bare `Fn{spec, bindings}`, so its head functor IS the spec, while a
/// provision condition arrives in `SortView` shape, whose head functor is
/// `anthill.reflect.SortView` and whose spec sits at positional 0. MEASURED: read with
/// the bare-application reader, all 21 stdlib condition facts answered
/// `anthill.reflect.SortView` — including the then `Error provides ErrorTag :- TypeValue`
/// — so the leg was present, ran, and matched nothing.
///
/// A CONJUNCTION (`:- Eq[T], TypeValue[T]`) lowers to one `conjunction(..)` value whose
/// own functor would hide both specs, so it is flattened rather than shape-tested.
fn condition_names_spec(kb: &KnowledgeBase, condition: &Value, canon: Symbol) -> bool {
    if let Some(base) = spec_base_functor(kb, condition) {
        if kb.canonical_sort_sym(base) == canon {
            return true;
        }
    }
    // The conjunction case: `conjunction(a, b)` carries its conjuncts as children, each
    // itself a `SortView`.
    let Value::Term { id, .. } = condition else {
        return false;
    };
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(*id)
    else {
        return false;
    };
    if kb.local_name_of(*functor) != "conjunction" {
        return false;
    }
    let kids: Vec<TermId> = pos_args
        .iter()
        .copied()
        .chain(named_args.iter().map(|(_, t)| *t))
        .collect();
    kids.iter()
        .any(|a| condition_names_spec(kb, &Value::term(*a), canon))
}

pub(super) fn op_requires_entries(kb: &KnowledgeBase, op_sym: Symbol) -> Vec<RequiresEntry> {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, op_sym) else {
        return Vec::new();
    };
    op_requires_entries_of(kb, op_sym, &rec.requires)
}

/// [`op_requires_entries`] of one `requires` clause list of `op_sym`, for a reader that
/// walks an `OperationInfo` fact of its own rather than the one the lookup answers with.
pub(super) fn op_requires_entries_of(
    kb: &KnowledgeBase,
    op_sym: Symbol,
    requires: &[Value],
) -> Vec<RequiresEntry> {
    let mut out = Vec::new();
    for v in requires {
        // WI-662: preserve a denoted op-`requires` clause too (was `if let
        // Value::Term` — dropping `Value::Node` clauses for want of a `TermId`).
        push_op_requires_clause(kb, v, &mut out);
    }
    // WI-20261013-50ZMN — each goal under the name its line gave it. An operation's
    // named slot is recorded by its goal's place in this list
    // (`KnowledgeBase::named_requirement_slots`), checked against the sort it names as
    // every reader of that place checks it.
    for slot in kb.named_requirement_slots(op_sym) {
        if let Some(entry) = out.get_mut(slot.slot).filter(|e| {
            slot.spec_base
                .is_some_and(|base| same_sort_canonical(kb, base, e.required_sort))
        }) {
            entry.binder = Some(slot.binder);
        }
    }
    out
}

/// Decode one operation `requires` clause into [`RequiresEntry`]s. A multi-goal
/// clause (`requires A, B`) lowers to `conjunction(A, B)` (load's `convert_written_clauses`),
/// so flatten it into its conjuncts — otherwise the conjunction functor would mask both
/// specs and silently drop them. A single spec application is itself one entry; a clause
/// with no resolvable spec functor carries no projectable members (skipped — it can never
/// satisfy the member-declared + mentions-subject candidate filter regardless).
///
/// WI-662: a ground clause takes the byte-identical `TermId` walk; a denoted
/// `Value::Node` clause (`requires Foo[E = Modify[c]]`) is decoded via `TermView`
/// — an op-`requires` clause is a bare `Fn{spec, bindings}`, so the base sort IS
/// the head functor (not `spec_base_functor`'s positional-0 SortView shape).
pub(super) fn push_op_requires_clause(
    kb: &KnowledgeBase,
    clause: &Value,
    out: &mut Vec<RequiresEntry>,
) {
    if let Value::Term { id, .. } = clause {
        push_op_requires_clause_term(kb, *id, out);
        return;
    }
    match clause.head(kb) {
        ViewHead::Functor {
            functor: f,
            pos_arity,
            ..
        } if kb.local_name_of(f) == "conjunction" => {
            for i in 0..pos_arity {
                if let Some(child) = clause.pos_arg(kb, i) {
                    push_op_requires_clause(kb, &child.to_value(), out);
                }
            }
        }
        // Match the ground `push_op_requires_clause_term` exactly: a FUNCTOR head at
        // any arity — the bare spelling included, since WI-20260902-CZJ2N — becomes an
        // entry; an `Ident` head is skipped (WI-662).
        ViewHead::Functor {
            functor: f, ..
        } => {
            out.push(RequiresEntry {
                // The sort the requirement names: its declaration, not the type face a
                // name shared with an operation is written as (`requires Positive[T = A]`
                // beside `operation Positive(x: Int64)`).
                required_sort: f.plain(),
                spec: clause.clone(),
                // An OP-scoped `requires` is always inbound: only a SORT can carry
                // the `provides` clause that self-supplies one.
                supply: SupplySource::Required,
                binder: None,
            });
        }
        _ => {}
    }
}

/// WI-662: the ground `TermId` walk under [`push_op_requires_clause`].
fn push_op_requires_clause_term(kb: &KnowledgeBase, tid: TermId, out: &mut Vec<RequiresEntry>) {
    match kb.get_term(tid) {
        Term::Fn {
            functor, pos_args, ..
        } if kb.local_name_of(*functor) == "conjunction" => {
            let conjuncts: Vec<TermId> = pos_args.iter().copied().collect();
            for c in conjuncts {
                push_op_requires_clause_term(kb, c, out);
            }
        }
        Term::Fn { functor, .. } | Term::Ref(functor) => {
            out.push(RequiresEntry {
                required_sort: functor.plain(),
                spec: Value::term(tid),
                supply: SupplySource::Required,
                binder: None,
            });
        }
        _ => {}
    }
}

/// WI-428: resolve a RIGID type-receiver projection (`P.Key` / `MemStore.Key`) at an
/// elimination site — the formation-validation rules of design §5.3, run in the typer
/// (where the `requires` chain is complete regardless of source order), not the loader
/// (which only classifies).
///
///   - **Concrete / bare sort subject** (`sort == subject`, e.g. `MemStore.Key`): must
///     δ-ground fully via [`project_type_member`] (a manifest binding, an alias shape,
///     or a provided spec's binding). A declared-but-unbound member (`Storage.Key` —
///     the spec sort itself) is the `T#K` carrier-conflation and is LOUDLY rejected:
///     a type-keyed neutral over a bare spec would equate the members of two distinct
///     carriers.
///   - **Rigid type-parameter subject** (`P.Key`): carrier-precise bound lookup — the
///     candidates are the `requires` entries of the declaring sort that DECLARE the
///     member AND MENTION the subject param among their binding values. No candidate →
///     loud error; several → loud ambiguity error (so `(var, member)` determines the
///     bound uniquely — the §5.3 deferred-equivalent identity); exactly one →
///     δ-THROUGH-THE-BOUND when the entry binds the member (`requires Storage[C = P,
///     Key = String]` ⟹ `P.Key = String`), else the projection stays the rigid NEUTRAL
///     (compared by the ζ arm of [`expr_carried_zeta`]).
pub(super) fn resolve_rigid_projection(
    kb: &mut KnowledgeBase,
    decl_sort: Symbol,
    subject: &Value,
    member: Symbol,
    ctx: &TypeErrorContext,
    span: Option<Span>,
) -> Result<ProjResult, TypeError> {
    let member_str = kb.local_name_of(member).to_owned();
    let Value::Term {
        id: subject_term, ..
    } = subject
    else {
        return Err(projection_type_error(
            ctx,
            span,
            "rigid type projection subject is not a sort / type-parameter reference",
        ));
    };
    let key = subject_key_of_term(kb, *subject_term).ok_or_else(|| {
        projection_type_error(
            ctx,
            span,
            "rigid type projection subject is not a sort / type-parameter reference",
        )
    })?;
    // Concrete / bare sort subject: keyed by the declaring-sort symbol itself (the
    // loader's `sort slot == var slot` discriminator).
    if let SubjectKey::Sym(subject_sym) = key {
        if same_sort_canonical(kb, subject_sym, decl_sort) {
            let recv = Value::term(kb.make_sort_ref(subject_sym));
            return match project_type_member(
                kb,
                &recv,
                &member_str,
                None,
                None,
                &[],
                RowReading::Ground,
                ctx,
                span,
            )? {
                // WI-391: a ground member projects to the canonical `Ref(s)` shape (the
                // producer no longer emits a nullary `Fn{s}` binding here).
                ProjResult::Grounded(v) => Ok(ProjResult::Grounded(v)),
                ProjResult::Neutral => {
                    let sort_name = kb.qualified_name_of(subject_sym).to_owned();
                    let short = kb.local_name_of(subject_sym).to_owned();
                    Err(projection_type_error(
                        ctx,
                        span,
                        &format!(
                            "'{short}.{member_str}' is not manifest: '{sort_name}' declares \
                         '{member_str}' but does not bind it — a projection off the spec sort \
                         itself would conflate distinct carriers; project off a value \
                         (`s.{member_str}`) or a `requires`-bounded type parameter \
                         (`P.{member_str}`)",
                        ),
                    ))
                }
            };
        }
    }
    // Rigid type-parameter subject: carrier-precise bound lookup, keyed by the
    // canonical SubjectKey (the param's alias-var id — stable across the param's
    // symbol registrations and the deep walk's alias resolution / rigidification).
    let (chain, op_param) = rigid_projection_chain(kb, decl_sort, key);
    let candidates = rigid_projection_candidates(kb, &chain, key, &member_str);
    match candidates.as_slice() {
        [] => {
            // WI-383 SELF-CARRIER (implicit licensing): an OPERATION type-param projection
            // `T.member` whose op has NO `requires` bound mentioning the subject is
            // SELF-LICENSED — the obligation "the carrier bound to T has member `member`"
            // is forwarded, discharged at a concrete call against the carrier's OWN
            // declared `sort <member>` (ground_rigid_projection_if_concrete's self-carrier
            // arm). It stays the rigid NEUTRAL here. A bound that DOES mention the subject
            // but fails to declare `member` is a typo (or a sort-type-param projection),
            // not self-carrier → keep the loud error.
            // An operation's own parameter only: any other of a same-named sort's scope is
            // the sort's, bound by the sort's chain, and a miss there is the loud error below
            // (WI-974).
            let is_op = op_param;
            let mentions_subject = chain.iter().any(|e| spec_mentions_key(kb, &e.spec, key));
            if is_op && !mentions_subject {
                Ok(ProjResult::Neutral)
            } else {
                Err(projection_type_error(
                    ctx,
                    span,
                    &format!(
                    "no `requires` bound on '{}' mentioning '{}' declares a member '{member_str}'; \
                     cannot project '{}.{member_str}'",
                    kb.qualified_name_of(decl_sort).to_owned(),
                    type_display_name_value(kb, subject),
                    type_display_name_value(kb, subject),
                ),
                ))
            }
        }
        [entry] => match spec_binding_value(kb, &entry.spec, &member_str) {
            // δ-through-the-bound. A member the requirement leaves unwritten, or writes `?`,
            // is no binding of it — the `None` arm, the rigid NEUTRAL (WI-20261020-DNX0E: it
            // was held as the spec's own param, `Key = Storage.Key`, which a written binding
            // could make too). A binding is written, and grounds: a concrete sort (`Key =
            // String`), an opaque nominal (`Key = Token`), or a sibling param of the declaring
            // sort (`Key = K` — grounds to `K`'s ref, resolved by the ordinary alias machinery
            // downstream).
            Some(v) => {
                let binding_key = subject_key_of(kb, &v);
                // The spec's own param symbol is not identifiable: conservatively treat a
                // var-keyed leaf as open (sound — stays rigid).
                let is_placeholder = matches!(binding_key, Some(SubjectKey::Var(_)))
                    && spec_member_param_key(kb, entry.required_sort, &member_str).is_none();
                // A binding to ANOTHER param of the DECLARING sort (`Key = K`, the
                // carrier `C = P` included) stays rigid too: cross-param δ needs the
                // rigid-substitution coherence of the call/body world (increment B) —
                // grounding to the sibling's bare ref here mis-compares against the
                // rigidified forms the signature walk produces. Sound: at most
                // over-rejection, never a wrong ground type.
                let is_sibling_param = binding_key.is_some_and(|b| {
                    kb.type_params_of_sort(decl_sort).iter().any(|p| {
                        spec_member_param_key(kb, decl_sort, p)
                            .is_some_and(|k| subject_keys_equal(kb, b, k))
                    })
                });
                if is_placeholder || is_sibling_param {
                    Ok(ProjResult::Neutral)
                } else {
                    match normalize_spec_binding_type(kb, &v) {
                        Some(ty) => Ok(ProjResult::Grounded(Value::term(ty))),
                        None => Err(projection_type_error(
                            ctx,
                            span,
                            &format!(
                                "'{}.{member_str}' is bound by its `requires` application to \
                             a structured type; δ through a structured bound binding is \
                             not yet supported",
                                type_display_name_value(kb, subject),
                            ),
                        )),
                    }
                }
            }
            // No binding slot at all: the projection is the rigid neutral.
            None => Ok(ProjResult::Neutral),
        },
        _ => Err(projection_type_error(
            ctx,
            span,
            &format!(
                "ambiguous projection '{}.{member_str}': several `requires` bounds on '{}' \
             mentioning it declare '{member_str}'; multi-bound projection is not yet \
             supported",
                type_display_name_value(kb, subject),
                kb.qualified_name_of(decl_sort).to_owned(),
            ),
        )),
    }
}

/// The requirements a projection `P.member` off `decl_sort`'s type parameter keyed `key` is read
/// through ([`resolve_rigid_projection`]), and whether `P` is the operation's own.
///
/// WI-383: when the subject is an OPERATION type-parameter, the licensing bound is the
/// operation's OWN `requires Spec[C = T]` clause (on `OperationInfo.requires`), NOT a sort-level
/// `SortRequiresInfo` chain — so consult the op's requires there.
///
/// WI-974: a sort and an operation of one name (WI-751) are one symbol, so `decl_sort` names
/// both, and both chains are read. Whose parameter the subject IS, the symbol cannot say — each
/// declares its own in a scope of its own (WI-20261025-TGAAD) — so the operation's own
/// declaration list does ([`op_bracket_declares`]): one its bracket declares is the operation's,
/// read as WI-383 reads it. Asking for the keyword written first read the pair by source order.
fn rigid_projection_chain(
    kb: &mut KnowledgeBase,
    decl_sort: Symbol,
    key: SubjectKey,
) -> (Vec<RequiresEntry>, bool) {
    let decl_is_op = kb.has_kind(decl_sort, crate::intern::SymbolKind::Operation);
    let decl_is_sort = kb.has_kind(decl_sort, crate::intern::SymbolKind::Sort);
    let op_param = decl_is_op && (!decl_is_sort || op_bracket_declares(kb, decl_sort, key));
    let chain = match (decl_is_op, decl_is_sort) {
        (true, false) => op_requires_entries(kb, decl_sort),
        (true, true) => {
            let mut both = op_requires_entries(kb, decl_sort);
            both.extend(requires_chain(kb, decl_sort));
            both
        }
        (false, _) => requires_chain(kb, decl_sort),
    };
    (chain, op_param)
}

/// WI-428/430: the carrier-precise candidate filter — the SAME `requires_entry_lends_member`
/// predicate the `ExprCarried` neutral gate uses (one source of truth for which bound's carrier
/// is this subject).
fn rigid_projection_candidates<'c>(
    kb: &KnowledgeBase,
    chain: &'c [RequiresEntry],
    key: SubjectKey,
    member: &str,
) -> Vec<&'c RequiresEntry> {
    chain
        .iter()
        .filter(|e| requires_entry_lends_member(kb, e, key, member))
        .collect()
}

/// WI-20261103-JGW88 — the spec of the one requirement a projection `P.member` off
/// `decl_sort`'s type parameter keyed `key` is read through, as [`resolve_rigid_projection`]
/// reads it; `None` where none lends it, or several do (the projection is then refused).
pub(super) fn rigid_projection_lender(
    kb: &mut KnowledgeBase,
    decl_sort: Symbol,
    key: SubjectKey,
    member: &str,
) -> Option<Symbol> {
    let (chain, _) = rigid_projection_chain(kb, decl_sort, key);
    match rigid_projection_candidates(kb, &chain, key, member).as_slice() {
        [entry] => Some(entry.required_sort),
        _ => None,
    }
}

/// WI-20261003-QGVB1 — `P.member`, `P` a parameter of the declaration whose `requires` are
/// `chain` (a sort's, or an operation's own), read through the requirement that lends the
/// member — the one entry that declares the member and names `P`, which licenses the
/// projection ([`resolve_rigid_projection`]) — at `sigma`, the declaration's parameters by
/// short name: that requirement's goal at those bindings, its open slots said by the provision
/// that answers it ([`requires_chain_goals`]). `P.Key` under `requires Storage[C = P]` at `P =
/// MemStore` is `MemStore`'s `Key`.
///
/// `None` — the projection stays the neutral it is — where no one entry lends the member, where
/// the requirement leaves it open (a carrier `sigma` does not name, one providing the required
/// spec at no binding), and where what it reads still names a parameter or a variable: a
/// sibling `decl` does not bind is no type here.
pub(super) fn member_through_lending_requirement(
    kb: &mut KnowledgeBase,
    chain: &[RequiresEntry],
    subject: &Value,
    member: Symbol,
    sigma: &[(String, Value)],
) -> Option<Value> {
    let key = subject_key_of(kb, subject)?;
    let name = kb.local_name_of(member).to_owned();
    let entry = lending_requirement(kb, chain, key, &name)?;
    let goal = requirement_goal(kb, entry, &|kb, v| subst_requires_value(kb, v, sigma));
    goal_member(kb, goal, &name)
}

/// The member `name` of the instance `goal` states, read as the provisions answering the rest
/// say it where the goal leaves it unwritten. Only the member is said: a slot the provisions name
/// apart beside it does not leave it unread. `None` where it is not one type.
///
/// A placeholder is no type either (WI-20261104-G36KK): `box(v: "a")` leaves `Box`'s `F` as `?_`,
/// a type compatible with anything, and read as the member, `let y: Bool = kr(box(v: "a"), "s")`
/// loaded and failed at run time (MEASURED). What a call's own types fix that names a parameter —
/// the caller's `Q`, a projection off it — is read off the carrier's own provision first
/// ([`own_provision_member_at`]).
fn goal_member(kb: &mut KnowledgeBase, mut goal: SortGoal, name: &str) -> Option<Value> {
    if let Some(open) = goal
        .left_open
        .iter()
        .copied()
        .find(|k| short_name_of(kb.local_name_of(*k)) == name)
    {
        complete_open_slots_at_carrier(kb, &mut goal, &[open]);
    }
    let (_, v) = goal
        .bindings
        .iter()
        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == name)?;
    (!view_contains_type_param(kb, v) && !type_mentions_type_var(kb, v)).then(|| v.clone())
}

/// The bindings of the instance an instance member is taken off: `[C = ?p]` of `Storage[C =
/// ?p].Val`, the projection whose subject is an application of the spec it is read through.
/// `None` for a projection off a parameter or a sort, whose subject is a name. A function value
/// made from an operation writes one for each projection off a parameter it quantifies
/// (`projection_as_instance_member`).
pub(super) fn instance_member_bindings(
    kb: &KnowledgeBase,
    spec: Symbol,
    subject: &Value,
) -> Option<Vec<(Symbol, Value)>> {
    match extract_type(kb, subject) {
        TypeExtractor::Parameterized { base, bindings } if same_sort_canonical(kb, base, spec) => {
            Some(bindings)
        }
        _ => None,
    }
}

/// The concrete sort `subst` fixes an instance's carrier at — the binding of the spec's carrier
/// parameter — with the type it fixes it at, or `None` while it is a variable or a type parameter.
/// Bare or applied: `Storage[C = ?p].Val` with `?p := Wrap[T = Int64]` is at `Wrap`, whose
/// provision answers the instance at its `T = Int64` (WI-20261104-G36KK).
pub(super) fn instance_member_carrier(
    kb: &KnowledgeBase,
    subst: &Substitution,
    spec: Symbol,
    bindings: &[(Symbol, Value)],
) -> Option<(Symbol, Value)> {
    let carrier_param = clause_carrier_param(kb, spec)?;
    let short = short_name_of(kb.local_name_of(carrier_param));
    let (_, at) = bindings
        .iter()
        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)?;
    let walked = walk_value_to_resolved(kb, subst, at.clone());
    let carrier = genuine_concrete_sort(kb, sort_functor_of_view(kb, &walked)?)?;
    Some((carrier, walked))
}

/// An instance member read where `subst` fixes its instance's carrier at a concrete sort, as a
/// requirement lending a parameter's member is read ([`member_through_lending_requirement`]):
/// `Storage[C = ?p].Val` with `?p := MemStore` is the `Val` of the provision answering
/// `Storage[C = MemStore]`. A binding still a variable or a type parameter selects nothing and is
/// left open. `None` while the carrier is not fixed, or where the member is not one type.
pub(super) fn instance_member_at(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec: Symbol,
    bindings: &[(Symbol, Value)],
    member: Symbol,
) -> Option<Value> {
    let (carrier, recv) = instance_member_carrier(kb, subst, spec, bindings)?;
    // The carrier's own provision first, at the argument's type arguments, as a call of the
    // operation the value was made from reads it ([`own_provision_member_at`], WI-20261104-G36KK).
    let name = kb.local_name_of(member).to_owned();
    let recv = walk_type_deep_value(kb, subst, &recv);
    if let Some(read) = own_provision_member_at(kb, carrier, &recv, spec, &name) {
        return Some(read);
    }
    let mut written: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (k, v) in bindings {
        let walked = walk_type_deep_value(kb, subst, v);
        if matches!(walked.head(kb), ViewHead::Var(_)) || is_type_param_view(kb, &walked) {
            continue;
        }
        written.push((*k, walked));
    }
    let left_open = unwritten_requires_slots(kb, spec, &written);
    let goal = SortGoal {
        spec_sort: spec,
        bindings: written,
        carrier: None,
        left_open,
    };
    goal_member(kb, goal, &name)
}

/// WI-20261003-QGVB1 — the one entry of `chain` that lends `member` to the parameter keyed
/// `key` ([`requires_entry_lends_member`]): entries stating one requirement — a clause the
/// chain also holds as a slot it synthesized — are one lender. `None` where none lends it, or
/// two different ones do.
pub(super) fn lending_requirement<'c>(
    kb: &KnowledgeBase,
    chain: &'c [RequiresEntry],
    key: SubjectKey,
    member: &str,
) -> Option<&'c RequiresEntry> {
    let mut lenders = chain
        .iter()
        .filter(|e| requires_entry_lends_member(kb, e, key, member));
    let first = lenders.next()?;
    lenders
        .all(|e| views_structurally_equal(kb, &e.spec, &first.spec))
        .then_some(first)
}

/// WI-428: the [`SubjectKey`] of a spec's OWN member param (`Storage.Key`); `None` when the
/// param symbol is not registered under the expected qualified name. A requirement holds an
/// unwritten member as no binding (WI-20261020-DNX0E), where it once held this param as a
/// placeholder this key recognized.
fn spec_member_param_key(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    member: &str,
) -> Option<SubjectKey> {
    let qn = format!("{}.{member}", kb.qualified_name_of(spec_sort));
    let sym = *kb.symbols.by_qualified_name.get(&qn)?;
    Some(sym_subject_key(kb, sym))
}

/// WI-428: the canonical identity KEY of a rigid-projection subject / a
/// `requires`-binding leaf. A type-parameter (`sort P = ?`) is keyed by its ALIAS-VAR
/// id: the deep walks resolve a param `Ref` into that var (possibly rigidified by
/// WI-392/424), and the `requires` bindings may name a different symbol registration
/// of the same param — the var id is the one identity all spellings share. A
/// non-alias sort is keyed by its symbol (compared via [`same_sort_canonical`]).
#[derive(Clone, Copy)]
pub(super) enum SubjectKey {
    Var(u32),
    Sym(Symbol),
}

/// WI-1059 — if `ty` is a projection `⟨r⟩.M` whose member `M` names a DECLARED type
/// parameter of `sort_sym`, the qualified symbol of that parameter (`<sort_sym>.M`).
///
/// The reader for one fact: a materialized unwritten slot spells its parameter as the
/// projection off the value that carries it ([`rigidify_unwritten_sort_params`]), so
/// `State`'s `P` reaches the projection machinery as `s.P` instead of `Ref(P)`. It is the
/// same parameter — a different SPELLING of it, exactly as `type_param_global_var` bridges
/// the short and op-scoped spellings — and the two sites that must not be fooled by the
/// change of spelling are [`resolve_field_type`]'s declaring-sort verdict and
/// [`project_type_member`]'s carrier key.
///
/// `None` for a non-projection, for a projection off a member that is not a parameter (an
/// ordinary field), and when `sort_sym` is absent.
fn projected_param_of_sort(
    kb: &KnowledgeBase,
    ty: &Value,
    sort_sym: Option<Symbol>,
) -> Option<Symbol> {
    let sort_sym = sort_sym?;
    let TypeExtractor::ExprCarried { member, .. } = extract_type(kb, ty) else {
        return None;
    };
    // WI-954: "is `M` a declared parameter of `sort_sym`" and "which symbol is it" were
    // two questions asked of two different tables; the owner's own declaration list
    // answers both at once.
    kb.type_param_sym_of(sort_sym, short_name_of(kb.local_name_of(member)))
}

pub(super) fn subject_key_of_term(kb: &KnowledgeBase, t: TermId) -> Option<SubjectKey> {
    subject_key_of(kb, &TermIdView(t))
}

/// [`subject_key_of_term`] of a subject or a binding leaf on any carrier: a variable is
/// keyed by its id and a bare name by what it names, whichever carrier holds it.
pub(super) fn subject_key_of<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<SubjectKey> {
    match v.head(kb) {
        ViewHead::Var(Var::Global(x) | Var::Rigid(x)) => Some(SubjectKey::Var(x.raw())),
        _ => spec_binding_head_sym(kb, v).map(|s| sym_subject_key(kb, s)),
    }
}

fn sym_subject_key(kb: &KnowledgeBase, s: Symbol) -> SubjectKey {
    if let Some(target) = resolve_sort_alias(kb, s) {
        if let Term::Var(Var::Global(v) | Var::Rigid(v)) = kb.get_term(target) {
            return SubjectKey::Var(v.raw());
        }
    }
    SubjectKey::Sym(s)
}

/// WI-974 — does the OPERATION `op`'s own bracket declare the type parameter `key`? Read off
/// the operation's declaration list, which is the one place that can tell: a symbol that is
/// a sort and an operation owns one scope, and the sort's `sort T = ?` and the operation's
/// `[U]` both land in it. A parameter written by name (`U.Elem`) is a registration of its
/// own, with no `SortAlias` to the record's variable, so it is matched BY NAME, as WI-383's
/// grounding does ([`crate::kb::op_info::declared_type_param_var`]); one already walked to a
/// variable is matched by that variable.
pub(super) fn op_bracket_declares(kb: &KnowledgeBase, op: Symbol, key: SubjectKey) -> bool {
    match key {
        SubjectKey::Sym(s) => {
            crate::kb::op_info::declared_type_param_var(kb, op, kb.local_name_of(s)).is_some()
        }
        SubjectKey::Var(x) => {
            let declares = |tps: &[(Symbol, Var)]| {
                crate::kb::op_info::bracket_type_params(kb, tps)
                    .any(|(_, v)| matches!(v, Var::Global(id) | Var::Rigid(id) if id.raw() == x))
            };
            match kb.op_record(op).and_then(|r| r.signature.as_ref()) {
                Some(sig) => declares(&sig.type_params),
                None => crate::kb::op_info::lookup_operation_info(kb, op)
                    .is_some_and(|info| declares(&info.type_params)),
            }
        }
    }
}

pub(super) fn subject_keys_equal(kb: &KnowledgeBase, a: SubjectKey, b: SubjectKey) -> bool {
    match (a, b) {
        (SubjectKey::Var(x), SubjectKey::Var(y)) => x == y,
        (SubjectKey::Sym(x), SubjectKey::Sym(y)) => same_sort_canonical(kb, x, y),
        _ => false,
    }
}

/// WI-428: does a `requires` spec application mention the subject KEY among its
/// TOP-LEVEL binding values (`requires Storage[C = P]` mentions `P`)? Nested mentions
/// (`Storage[C = List[P]]`) are not yet read — the candidate filter is conservative
/// (an unmentioned subject surfaces the loud no-bound error, never a silent pick).
pub(super) fn spec_mentions_key(kb: &KnowledgeBase, spec: &Value, key: SubjectKey) -> bool {
    // One read for every carrier: a binding that names the subject names it on a term, as a
    // variable on the value carrier and as an occurrence alike.
    spec.named_keys(kb).into_iter().any(|k| {
        spec.named_arg(kb, k)
            .and_then(|binding| subject_key_of(kb, &binding))
            .is_some_and(|sk| subject_keys_equal(kb, sk, key))
    })
}

/// The head symbol of a `requires`-application binding VALUE leaf — `Ref(s)` (a
/// type-param binding, `make_sort_ref`), a NULLARY `Fn{s}` (a plain sort name via
/// `name_to_sort_term`), or an `Ident(s)`: [`view_ref_symbol`], the one bare-name reader
/// since c1872e94. A structured binding (a nested application) is not a leaf → `None`.
///
/// WI-20260923-N3W68 (#13) — this was its own match, and it differed from
/// [`view_ref_symbol`] twice: it did not read an `Ident`, and it fell back to
/// [`extract_sort_ref_sym`] for "the deep `sort_ref(name: Ref(s))`", a form [`type_head`]
/// does not recognize (it reads as `Parameterized { base: sort_ref }`, and nothing mints
/// it since WI-361) — so the fallback answered `None` for every term the arms above had
/// not. MEASURED, neither difference was reachable: a probe on both fired zero times
/// across the workspace suite. The delegation removes the second reader, not a behaviour
/// any corpus sees.
///
/// Of a binding on any carrier, as [`spec_binding_value`] hands one out.
pub(super) fn spec_binding_head_sym<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    view_ref_symbol(kb, v)
}

/// The binding VALUE a `requires` application carries for `member`, when bound
/// (`requires Storage[C = P, Key = String]` binds `Key`), on the carrier it rides — a
/// binding that holds a value (`Key = Buf[T = Int64, N = 3]`) is bound as plainly as one
/// that is a term.
pub(super) fn spec_binding_value(kb: &KnowledgeBase, spec: &Value, member: &str) -> Option<Value> {
    let key = spec
        .named_keys(kb)
        .into_iter()
        .find(|k| kb.local_name_of(*k) == member)?;
    named_child_value(kb, spec, key)
}

/// Normalize a `requires`-binding value LEAF to the plain TYPE shape (`Ref(s)`). A
/// structured binding has no plain normalization yet → `None` (the caller surfaces a
/// loud not-yet-supported error, never a silently wrong shape).
pub(super) fn normalize_spec_binding_type<V: TermView>(
    kb: &mut KnowledgeBase,
    v: &V,
) -> Option<TermId> {
    let s = view_ref_symbol(kb, v)?;
    // Already that reference: returned as it is, with nothing allocated.
    if let BindValue::Term(t) = v.as_bind_value() {
        if matches!(kb.get_term(t), Term::Ref(_)) {
            return Some(t);
        }
    }
    Some(kb.alloc(Term::Ref(s)))
}

/// WI-20260909-S8CBV — the sentence a FAILED δ contributes to a requirement refusal.
///
/// Both projection-carrying sites (the bridge and [`build_op_scoped_dicts`]) let an
/// un-eliminable spec ride on, so a δ FAILURE and a δ NEUTRAL reach the same "still a
/// projection" verdict below. They are different faults — a member the receiver's sort
/// does not declare, versus a receiver this call leaves abstract — and reporting them
/// with one sentence told the author their ARGUMENTS were wrong when the REQUIREMENT
/// was. `/code-review` drove it. Every projection failure is raised through
/// [`projection_type_error`], whose `actual` is the sentence; anything else renders
/// generically rather than silently as nothing.
pub(super) fn delta_failure_text(e: &TypeError) -> String {
    match e {
        TypeError::Other { actual, .. } => actual.clone(),
        _ => "the projection could not be eliminated at this call".to_owned(),
    }
}

/// A loud [`TypeError`] for an ill-formed / unsupported type projection.
/// WI-399: the error context is now THREADED (was hardcoded `OperationReturn`) so a
/// projection eliminated at a non-call site reports the right place — a `let`-binding
/// annotation (`LetBinding`), not a phantom operation return. The op-call callers
/// (`check_apply_iter`) still pass `OperationReturn`, preserving their message.
/// WI-510: `#[track_caller]` so the `here()` origin threads through to the real
/// call site rather than collapsing all 10+ callers to this helper's own line.
///
/// (This doc and the attribute sat above [`delta_failure_text`] from WI-20260909-S8CBV,
/// which inserted that function between them and this one — so the attribute tracked a
/// function that builds no error, and every projection error's origin was this helper's
/// own line. `projection_error_origin_test` drives the attribute where it belongs.)
#[track_caller]
pub(super) fn projection_type_error(
    ctx: &TypeErrorContext,
    span: Option<Span>,
    msg: &str,
) -> TypeError {
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: ctx.clone(),
        expected: "a well-formed type projection".to_owned(),
        actual: msg.to_owned(),
    }
}
