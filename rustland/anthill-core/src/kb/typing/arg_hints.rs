//! Expected-type hints threaded into call arguments before they are typed (higher-order,
//! constructor-field, tuple and variant slots).

use super::*;

/// WI-275: the expected-type hint for a higher-order argument occurrence. Only a
/// lambda or a bare reference needs a top-down function type — to type a lambda's
/// parameter, or to eta-lift an operation name to a function value — so those, in
/// a function-typed parameter slot (`arrow` / `Function[A, B, E]`), get that type
/// as their hint; every other argument gets `None`, preserving the WI-379
/// args-before-expected synthesis order.
pub(super) fn hof_arg_hint(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    param_type: Option<Value>,
) -> Option<Value> {
    let pt = param_type?;
    if is_hof_shaped(kb, arg) && arrow_parts(kb, &pt).is_some() {
        Some(pt)
    } else {
        None
    }
}

/// Proposal 074 §1.1 — a spec application written at a parameter typed at a sort with a
/// dictionary (`Additive[T = Int64]` at `x: Additive`) is given the parameter's type as its
/// hint, so that it is refused there, naming `Dictionary.instance[…]()`
/// ([`spec_application_where_a_dictionary_is_expected`]), rather than typed as the type value
/// it spells and refused as a `Type` where `Additive` is expected. A conditional, a `match` or a
/// `let` whose value is such an application is hinted too.
pub(super) fn spec_instance_arg_hint(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    param_type: Option<&Value>,
) -> Option<Value> {
    let pt = param_type?;
    let spec = match extract_type(kb, pt) {
        TypeExtractor::SortRef(s) => s,
        TypeExtractor::Parameterized { base, .. } => base,
        _ => return None,
    };
    // The cheap shape test first: nearly every argument is no spec application.
    (yields_spec_application(kb, arg, Some(kb.canonical_sort_sym(spec)))
        && spec_over_parameter(kb, spec).is_some())
    .then(|| pt.clone())
}

/// Is the value of `occ` a spec application over a parameter — written as one, or the result
/// of an `if`, a `match` or a `let` one of whose results is? Of `spec` where given, of any such
/// spec otherwise.
pub(super) fn yields_spec_application(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    spec: Option<Symbol>,
) -> bool {
    match occ.as_expr() {
        Some(Expr::TypeValue { head, .. }) => match spec {
            Some(s) => kb.canonical_sort_sym(*head) == s,
            None => spec_over_parameter(kb, *head).is_some(),
        },
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            yields_spec_application(kb, then_branch, spec)
                || yields_spec_application(kb, else_branch, spec)
        }
        Some(Expr::Match { branches, .. }) => branches
            .iter()
            .any(|b| yields_spec_application(kb, &b.body, spec)),
        Some(Expr::Let { body, .. }) => yields_spec_application(kb, body, spec),
        _ => false,
    }
}

/// The `Term` a quote's own field declares, handed to an operation's name written there,
/// which in a fact pattern is the term it spells (`check_bare_ref`'s quoted-field arm), or
/// `None`. An entity constructor has no operation record for [`hof_arg_hint`] to read.
pub(super) fn quoted_field_hint(
    kb: &KnowledgeBase,
    entity: Symbol,
    label: Symbol,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    // Only a quote's own field (`anthill.reflect.quoted`'s `term`, proposal 068 §1.3): a field
    // declared `Term` reads as any other since WI-20261128-XFD17, so an operation's name there
    // is read as at any other slot.
    if !kb.is_quote_functor(entity) {
        return None;
    }
    let fields = kb.entity_field_types(entity)?;
    let (_, ty) = fields.iter().find(|(f, _)| same_label(kb, *f, label))?;
    (rule_operation_name(kb, arg) && is_reflect_term_type(kb, ty)).then(|| ty.clone())
}

/// Is `arg` an operation's name as a rule body's own term writes it — `Ref(op)`, or the
/// dotted chain ([`dotted_operation_through`])? Not a lambda, and not an operation body's
/// `VarRef`, which may name a local.
fn rule_operation_name(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    match arg.as_expr() {
        Some(Expr::Ref(s)) => kb.has_kind(*s, crate::intern::SymbolKind::Operation),
        _ => arg.is_dot_chain() && dotted_operation_through(kb, arg).is_some(),
    }
}

/// WI-485: the type of an argument occurrence that is a plain variable / operation
/// REFERENCE, read straight from the typing env WITHOUT synthesizing it. The receiver
/// arg `xs` of `findX(xs, lambda …)` (or the dot-call `xs.findX(…)`) is a `VarRef` whose
/// `List[Int64]` type is already bound in `env`, so a sibling callback param's projection
/// (`pred: (x: s.T) -> …`) can be eliminated against it at HINT time.
pub(super) fn varref_arg_env_type(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    let name = leaf_var_ref(arg)?;
    // WI-723: a dot-call receiver reference already TYPED in an earlier frame
    // (`r.where(λ)` synthesizes `where(r, λ)` with `r` pre-typed + stamped) carries
    // its type on the node — but a RULE reference (a `Relation[T]` value, WI-714) is
    // not bound in the value env, so `lookup_var` misses it. Read the stamped
    // `inferred_type` as a fallback so the receiver's schema still eliminates a
    // sibling callback param's projection (`(c: r.T) -> Bool`) at hint time — the
    // same threading a let-local receiver gets for free through the env. Env first:
    // a still-flexible env binding is the live one; the stamp is only a fallback for
    // a reference the env doesn't carry.
    // WI-20260904-50B2K part (c), step 2 — NO SCHEMA THROUGH THE HINT CHANNEL. This is
    // the THIRD reader of `env.lookup_var`, and unlike the other two it computes a HINT
    // rather than a verdict: it has no walk to hand an obligation to and no `Result` to
    // refuse with. A ∀ pushed down as an `expected` would be a hint no consumer can read
    // — so it answers `None` here, which is the pre-(c) behaviour for a name the env
    // does not carry, and the real elimination happens at the reader that types the
    // reference. /code-review named this site with the two it drove.
    //
    // NO ROW HOLDS THIS, MEASURED: backing it out leaves all 27 rows of
    // `wi_50b2k_binder_inference_test` green, because this helper is only reached for a
    // DOT-CALL RECEIVER (`projection_receiver_type` is its sole caller) and a lambda has
    // no members to dot into. It is kept as the third reader of one channel being made
    // to agree with the other two, and is recorded as having no witness rather than
    // being credited with one.
    // THE FALLBACK IS FILTERED TOO, and the first cut filtered only the env hit — which
    // the fallback then defeated: `set_inferred_type` stamps the lambda's own type onto
    // its occurrence, so a `VarRef` to a let-bound generalized lambda reaches the SAME
    // schema through `inferred_type()`. A guard whose bypass is the next line of the
    // same expression is not a guard. /code-review found it.
    env.lookup_var(name)
        .or_else(|| arg.inferred_type())
        .filter(|t| !matches!(type_head(kb, t), TypeHead::PolyType))
}

/// WI-714: the `Relation[T]` type of an argument occurrence that is a bare RULE
/// reference (`join(r1, r2, …)`'s `r2`), computed directly from the rule's schema. A
/// rule reference is a `Relation` value (WI-714 C2/C3) but is never bound in the value
/// env, so [`varref_arg_env_type`] misses it — yet a sibling callback param may project
/// its schema (`cond: (c: r1.T, q: r2.T) -> Bool`), which must be eliminated at HINT time
/// so the two-row lambda's binder types at the concrete schema. Only fires for a
/// reference whose resolved symbol is a `Goal`/`Rule`; any other arg yields `None` (the
/// env/stamp path already covers a receiver and ordinary values).
///
/// WI-898: `EquationFunctor` is deliberately not in that set — it owns no clauses, so
/// there is no schema to project. `None` here is correct and not a silent skip: the
/// argument still gets typed on the ordinary path, where `check_bare_ref`'s own
/// `EquationFunctor` arm reports it.
///
/// WI-734 asked whether this recompute could be retired in favour of the `inferred_type`
/// stamp the RECEIVER path already uses, so a bare rule-ref argument and a bare rule-ref
/// receiver share one mechanism. IT CANNOT — and the reason is ORDERING, not oversight.
/// A/B-verified: dropping this rung from [`projection_receiver_type`] fails all five
/// `wi714_join` tests with `<unresolved receiver>.name` / `.who` / `.dept`.
///
/// The consumer is the row-lambda's callback param HINT. At the `DotApply` frame only the
/// RECEIVER is pre-typed (WI-443) — a callback argument is deliberately not — so when
/// `join(r1, lambda (c, q) -> …)` hints `q` with `r2`'s schema, `r2` has not been typed
/// yet and carries NO stamp to read. A stamp cannot satisfy a reader that runs before the
/// producer. Retiring this would require pre-typing sibling args at the DotApply frame,
/// which is the very thing WI-443 removed.
pub(super) fn relation_ref_arg_type(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    let name = leaf_var_ref(arg)?;
    if !kb.cites_a_relation(name) {
        return None;
    }
    relation_reference_type(kb, name, Some(arg.span.span), arg, None).ok()
}

/// WI-275: a lambda or a bare reference — the two argument shapes that need a top-down
/// function type (to type a lambda's parameter, or to eta-lift an operation name to a
/// function value). [`hof_arg_hint`] gives those, and only those, the declared param type.
/// A member written without parentheses on a sort (`Box.inc`, `t.wrap`) is a bare
/// reference spelled with a dot, and is one of them
/// ([`paren_less_member_as_function`]).
///
/// WI-793 named it: the SAME predicate decides which arguments must never be staged
/// ahead of the hints, because a staged argument is visited before any hint exists and
/// these are exactly the arguments a hint is for.
///
/// A rule body's own term writes a bare operation name as `Ref`, where an operation body
/// writes it as `VarRef`: a call there is typed as an operation body is (068 §3), so that
/// reference is one too. Any other `Ref` — a nullary constructor, a resolved name — is a
/// value. And it keeps a dotted one as the `field_access` chain the operation body lowers to
/// the member written without parentheses (`S.twice`, [`dotted_citation_operation`]), so
/// that chain is one as well.
pub(super) fn is_hof_shaped(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    if arg.is_dot_chain() {
        return dotted_operation_through(kb, arg).is_some();
    }
    match arg.as_expr() {
        Some(Expr::Lambda { .. } | Expr::VarRef { .. }) => true,
        Some(Expr::Ref(s)) => kb.has_kind(*s, crate::intern::SymbolKind::Operation),
        Some(
            Expr::Apply {
                pos_args,
                named_args,
                ..
            }
            | Expr::DotApply {
                pos_args,
                named_args,
                ..
            },
        ) => arg.is_paren_less() && pos_args.is_empty() && named_args.is_empty(),
        _ => false,
    }
}

/// WI-793: the UNIFIED `pos_args ++ named_args` index of the argument bound to parameter
/// `param_pos` — [`bound_arg`]'s answer (the positional argument that FILLS it by the call's
/// ranking, `pos_slots`, else the one named with its LABEL) in one index space, so a staged
/// argument can be named once and located in either channel. [`arg_at`] reads it back;
/// [`param_sym_for_arg_index`] is the inverse.
///
/// WI-20260929-0RP29: by the RANKING, not by slot — in a mixed call positional arguments
/// rank among the parameters the labels left open, so the slot named another argument:
/// `g(ints, lambda x -> x + 1, a: strs)` typed the lambda against the wrong sibling and was
/// refused where the positional and all-named spellings ran (MEASURED).
fn param_arg_index(
    kb: &KnowledgeBase,
    ps: &[(Symbol, Value)],
    pos_slots: &[Option<usize>],
    param_pos: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<usize> {
    Some(match bound_arg(kb, ps, pos_slots, param_pos, named_args)? {
        BoundArg::Pos(j) => j,
        BoundArg::Named(k) => pos_slots.len() + k,
    })
}

/// WI-793: the argument at a unified [`param_arg_index`].
///
/// Written as an explicit branch rather than `pos_args.get(u).or_else(|| named_args.get(u
/// - pos_args.len()))`: that form is correct only because `or_else` is lazy, so the
/// subtraction's precondition lives in the evaluation order instead of in the code. Here
/// the `else` states it.
pub(super) fn arg_at<'a>(
    pos_args: &'a [Rc<NodeOccurrence>],
    named_args: &'a [(Symbol, Rc<NodeOccurrence>)],
    unified: usize,
) -> Option<&'a Rc<NodeOccurrence>> {
    if unified < pos_args.len() {
        pos_args.get(unified)
    } else {
        named_args.get(unified - pos_args.len()).map(|(_, a)| a)
    }
}

/// WI-793: the parameter symbol an argument at a unified index is bound to — the inverse
/// of [`param_arg_index`], used to key a staged argument's computed type back onto its
/// parameter.
pub(super) fn param_sym_for_arg_index(
    kb: &KnowledgeBase,
    ps: &[(Symbol, Value)],
    pos_slots: &[Option<usize>],
    unified: usize,
    pos_len: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<Symbol> {
    if unified < pos_len {
        return pos_slots
            .get(unified)
            .copied()
            .flatten()
            .and_then(|p| ps.get(p))
            .map(|(s, _)| *s);
    }
    let label = named_args.get(unified - pos_len)?.0;
    ps.iter()
        .find(|(s, _)| same_label(kb, *s, label))
        .map(|(s, _)| *s)
}

/// WI-20260828-N2FHM — does a declared param type MENTION one of `spec_sort`'s own type
/// params? The gate on the carrier-param staging trigger, and the exact question
/// [`op_tp_pinning_params`] asks for WI-821's — asked over a carrier that one cannot read.
///
/// BESIDE [`type_mentions_op_tp`], which asks the same of the callee's OWN type parameters
/// and reads every carrier as this does. This one reads the occurrence carrier because the
/// shape it exists for rides it: `Iterable.find`'s `pred: (x: Element) -> Bool @ {EffP,
/// -Modify[x]}`, where the dependent-absence arrow puts the type. It walks the
/// carrier-agnostic [`extract_type`] view, and hands a `Value::Term` subtree straight to
/// `type_term_mentions_op_tp` so the two agree wherever both can see.
///
/// Leaves are compared by SYMBOL as well as by canonical `VarId`, since a sort param is
/// spelled `Ref`/`Ident`/nullary-`Fn` through its alias and `extract_type` renders those as
/// `SortRef`/`TypeVar` without the term to run [`elem_var_step`] over.
pub(super) fn type_mentions_spec_param(
    kb: &KnowledgeBase,
    ty: &Value,
    spec_syms: &[Symbol],
    spec_vars: &[VarId],
) -> bool {
    if let Value::Term { id, .. } = ty {
        return type_term_mentions_op_tp(kb, *id, spec_vars);
    }
    let names = |sym: Symbol| spec_syms.iter().any(|s| same_sort_canonical(kb, *s, sym));
    let recur = |v: &Value| type_mentions_spec_param(kb, v, spec_syms, spec_vars);
    match extract_type(kb, ty) {
        TypeExtractor::SortRef(sym) | TypeExtractor::TypeVar(sym) => names(sym),
        TypeExtractor::Parameterized { base, bindings } => {
            names(base) || bindings.iter().any(|(_, v)| recur(v))
        }
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders: _,
        } => recur(&param) || recur(&result) || recur(&effects),
        TypeExtractor::NamedTuple(fields) => fields.iter().any(|(_, v)| recur(v)),
        TypeExtractor::EffectsRows(e) => recur(&e),
        // WI-20260904-50B2K part (c): a spec parameter named in a CONSTRAINT is mentioned
        // by this type as surely as one in the body — `Additive[T = ?a]` is the shape this
        // predicate exists to see.
        TypeExtractor::PolyType { context, body, .. } => recur(&body) || context.iter().any(recur),
        TypeExtractor::Denoted(v) => recur(&v),
        TypeExtractor::ExprCarried { value, .. } => recur(&value),
        // A logical variable, a rigid, and the two empties are LEAVES that name no
        // declared param. `RigidTypeProjection` bottoms out in a skolem, likewise.
        TypeExtractor::FlexVar { .. }
        | TypeExtractor::Skolem { .. }
        | TypeExtractor::RigidTypeProjection { .. }
        | TypeExtractor::Nothing
        | TypeExtractor::Error => false,
    }
}

/// WI-485 + WI-793: the param→argument-type map that lets a sibling callback param's
/// projection be eliminated BEFORE it hints a lambda — plus the argument positions whose
/// type this call must compute FIRST for that map to be complete.
///
/// THE ORDERING PROBLEM this exists to solve. A callback param can be typed with a
/// path-dependent projection over a SIBLING param — `List.foldLeft`'s
/// `f: (acc: Acc, x: xs.T) -> Acc`. That declared type is what gets pushed into a lambda
/// argument as its expected type, and it is the only thing that tells the binder `x` what
/// it is, so `xs.T` must become `Int64` BEFORE the lambda is visited. That needs the type
/// of the argument in the `xs` slot. But the `Expr::Apply` arm builds hints for EVERY
/// argument and only then pushes the argument Visits — so at hint time nothing has been
/// typed at all, the receiver included.
///
/// WI-485 worked around it with readers that need no typing: an env binding for a
/// var-ref, a rule's schema, a stamp from an earlier frame. Those cover a receiver whose
/// type already exists somewhere. They do not cover an ordinary EXPRESSION — a list
/// literal `[1, 2, 3]`, a `cons` spine, a call `mk()` — so `List.foldLeft([1, 2, 3], 0, λ)`
/// hinted the lambda with an un-eliminated `xs.T`, the binder bound the rigid NEUTRAL, and
/// a CORRECT program failed to LOAD with `expected Int64, got xs.T` (WI-793). A named
/// operation callback was unaffected — its own declared param types drive, and the arrow
/// conforms after the WI-398 call-site elimination — which is why the defect needed the
/// literal AND the lambda together.
///
/// So the second return value is the fix: the arguments to VISIT FIRST, in dependency
/// order, rather than typing them a second time out of band. This is the shape the
/// DOT-CALL path already had — `[1, 2, 3].foldLeft(0, λ)` never had the bug because the
/// `DotApply` frame pushes only its receiver's Visit and reads that result before the
/// arguments are typed (WI-443). Staging gives the qualified spelling the same footing,
/// on the same work-stack, with the same fuel and the same `@[simp]` gate.
///
/// STAGING IS NARROW, and each condition earns its place:
///  - the call must have a higher-order argument at all (the caller's gate) — a hint is
///    only load-bearing for a lambda;
///  - the parameter must be one some OTHER parameter's type actually PROJECTS (what
///    `projected` computes), or — WI-821 — one that PINS a callee TYPE PARAM some
///    hof-shaped argument's param type mentions (what `tp_pinning` computes): in
///    `apply_fn(fn: Function[A = X, B = Int64], a: X)` the lambda's binder types from
///    `X`, and only the `a` argument can pin it, so `a` must be typed first or the
///    lambda body types against an unconstrained wildcard — and a requires-carrying
///    call inside it builds its dispatch dict against that wildcard (the WI-817
///    witness measured exactly that);
///  - or — WI-20260828-N2FHM — one that could be the callee's CARRIER-PARAM RECEIVER
///    (`Iterable.find(c: C, …)`, what [`spec_carrier_param_candidates`] recognizes),
///    since a callback param naming one of the spec's own params (`x: Element`) is
///    grounded from that receiver's provision and from nothing in the signature;
///  - the no-typing readers must have MISSED, so a var-ref receiver still costs nothing;
///  - and the argument must not itself be [`is_hof_shaped`]. That last one is not
///    hypothetical: `foo(g: (x: Int64) -> Int64, h: (y: g.T) -> Int64)` puts a CALLBACK
///    in `projected`, and staging it would visit the lambda with no hint — the exact
///    thing this machinery exists to provide.
pub(super) fn known_arg_types_and_staged(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    functor: Symbol,
    op: &OperationInfoFull,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> (HashMap<Symbol, Value>, Vec<usize>) {
    let ps = &op.params;
    let pos_slots = positional_param_indices(kb, ps, pos_args.len(), named_args);
    // The params some param type PROJECTS. ONE walk of the signature; empty ⟹ this call
    // eliminates nothing, so no argument is worth staging.
    let mut projected: Vec<Symbol> = Vec::new();
    for (_, t) in ps.iter() {
        collect_projection_receivers(kb, t, &mut projected);
    }
    // WI-821: the params that can PIN a callee type param a hof-shaped argument's
    // declared type mentions (see the doc above). Disjoint from `projected` in
    // mechanism (type-param identity, not path projection) but identical in
    // treatment: their arguments are typed first so the hint map can be completed.
    let mut tp_pinning = op_tp_pinning_params(kb, functor, op, pos_args, &pos_slots, named_args);
    // WI-20261204-41GH9 (078 §3) — the FOURTH trigger: an argument that is a call with no value
    // of its spec (`Set.empty()` in `Set.insert(Set.empty(), 1)`), answered by the ladder at the
    // type the call fixes. What the enclosing call's OTHER arguments bind is that type — a
    // sibling argument is the same call, not a later use — so they are typed first and the
    // silent call is hinted at its parameter's instantiation ([`silent_spec_call_hint`]).
    for p in silent_call_pinning_params(kb, functor, op, pos_args, &pos_slots, named_args) {
        if !tp_pinning.contains(&p) {
            tp_pinning.push(p);
        }
    }
    // WI-20260828-N2FHM: the THIRD trigger — the callee's CARRIER-PARAM receiver
    // (`Iterable.find(c: C, …)`). A callback param that names one of the spec's OWN params
    // (`pred: (x: Element) -> Bool`) is grounded from that receiver's PROVISION, not from
    // the signature, so `bind_spec_params_for_hint` needs its type before the lambda is
    // hinted — and neither trigger above reached it when this one was added. `projected`
    // sees only path projections, and `tp_pinning`'s mention-walk then answered `false` for
    // a `Value::Node` param type, which is exactly what `find`'s dependent-absence arrow
    // (`@ {EffP, -Modify[x]}`) is. That walk reads every carrier now; whether `tp_pinning`
    // alone would stage this receiver has not been measured, and this trigger stays its
    // own. MEASURED: with a var-ref receiver the WI-485 env reader
    // already supplies the type and this changes nothing; with a COMPUTED receiver
    // (`find(rows(), λ)`) nothing was staged, the binder typed as the bare sort ref
    // `Iterable.Element`, and `r.flag` reached eval as an un-desugared `DotApply`.
    //
    // No wider than the classification it feeds: [`spec_carrier_param_candidates`] is the
    // recognizer `carrier_param_receiver` itself runs, so an argument staged here is one
    // whose type that classification will read.
    let spec_carrier: SmallVec<[Symbol; 2]> = spec_carrier_param_candidates(kb, ps, functor)
        .filter(|(spec_sort, _)| {
            // THE GATE, the peer of `op_tp_pinning_params`' `some_hof_mentions_tp` (added on
            // /code-review): stage nothing unless a HOF-shaped argument's declared type
            // actually names one of the spec's params — otherwise every call to a
            // carrier-param spec op that happens to carry a lambda took the two-phase
            // `ApplyHints` path for a hint that could not change. `find(xs, λ)` passes it on
            // `pred: (x: Element) -> …`; `Stream.find`, whose `pred: (x: s.T)` is a path
            // PROJECTION rather than a spec param, does not — that one is `projected`'s.
            //
            // IT IS NOT VACUOUS, measured rather than argued: on one stdlib + fixture load
            // the gate is asked 97 times and DECLINES 36 of them, so better than a third of
            // the calls that reach here keep their single-phase order. No verdict changes
            // either way — this is an ordering gate, and nothing in the corpus can be red
            // for it — so the count IS the evidence, and there is no test to point at.
            let spec_params = sort_type_params_as_pairs(kb, *spec_sort);
            let spec_syms: SmallVec<[Symbol; 4]> = spec_params.iter().map(|(s, _)| *s).collect();
            let spec_vars: SmallVec<[VarId; 4]> = spec_params
                .iter()
                .filter_map(|(_, t)| match kb.get_term(*t) {
                    Term::Var(Var::Global(v)) => Some(*v),
                    _ => None,
                })
                .collect();
            ps.iter().enumerate().any(|(j, (_, pty))| {
                param_arg_index(kb, ps, &pos_slots, j, named_args)
                    .and_then(|u| arg_at(pos_args, named_args, u))
                    .is_some_and(|a| is_hof_shaped(kb, a))
                    && type_mentions_spec_param(kb, pty, &spec_syms, &spec_vars)
            })
        })
        .map(|(_, cands)| cands.iter().map(|(_, psym, _)| *psym).collect())
        .unwrap_or_default();
    let mut known: HashMap<Symbol, Value> = HashMap::new();
    let mut staged: Vec<usize> = Vec::new();
    for (j, (psym, _)) in ps.iter().enumerate() {
        let Some(unified) = param_arg_index(kb, ps, &pos_slots, j, named_args) else {
            continue;
        };
        let Some(a) = arg_at(pos_args, named_args, unified) else {
            continue;
        };
        // A sibling callback param may project this arg's schema (`join`'s
        // `cond: (c: r1.T, q: r2.T) -> Bool`). The env covers a let-bound receiver
        // (WI-723); a bare RULE-reference arg (`join(r1, r2, …)`'s `r2`) is a
        // `Relation[T]` value never bound in the env, so its schema is computed directly
        // (WI-714) — else `r2.T` cannot be eliminated at hint time and the two-row
        // lambda's binder stays an unresolved projection. WI-750: the third reader (the
        // node's STAMPED type) covers a COMPUTED receiver — `r.where(λ).where(λ)`, whose
        // inner call is an `Expr::Apply` that neither of the first two match.
        //
        // SCOPE OF THE STAMP READER, stated as the code actually behaves — carried
        // forward from WI-750 because it is a warning aimed at edits like WI-793's, and
        // the `projected` / `is_hof_shaped` gates BELOW must not be read back onto it:
        // `projection_receiver_type` reads the stamp of ANY arg in ANY `Expr::Apply`
        // carrying a HOF arg. There is no receiver gate on it, and it would be wrong to
        // claim one. What bounds it is that a stamp is only present where a pass already
        // typed the node, which for the shape WI-750 fixed is the spliced dot-call
        // receiver. On a RE-typed tree other args carry stamps too and may now contribute
        // a binding; that is a widening, deliberate — a computed
        // `join(r1, mk().where(λ), cond)` operand needs exactly the same reading — but it
        // means the bound is EMPIRICAL, not structural, so do not rely on "receiver only"
        // when editing here. Leaf args are unaffected either way: `varref_arg_env_type`
        // already consulted the stamp for them.
        //
        // The staging gates below are narrower than this reader ON PURPOSE and do not
        // constrain it: they decide only which args are worth TYPING, never which args
        // may be READ.
        //
        // `env` stays FIRST: a still-flexible env binding is the live one, a stamp only a
        // fallback. This is [`projection_receiver_type`], the reader the WI-714 projection
        // path already composes.
        if let Some(t) = projection_receiver_type(kb, env, a) {
            known.insert(*psym, t);
        } else if (projected.contains(psym)
            || tp_pinning.contains(psym)
            || spec_carrier.contains(psym))
            && !is_hof_shaped(kb, a)
            && !arg_holds_function_value(kb, a)
            && !is_silent_spec_call(kb, a)
        {
            staged.push(unified);
        }
    }
    // ASCENDING: the caller pushes the staged Visits in reverse, so their results land on
    // the results stack in this order, and the `Apply` frame splices them back by it.
    // A named argument's unified index does not follow declaration order, so this sort is
    // load-bearing, not tidiness.
    staged.sort_unstable();
    staged.dedup();
    (known, staged)
}

/// WI-821: the params of the callee whose declared type can PIN a callee TYPE
/// PARAM that some hof-shaped argument's declared param type mentions — the
/// type-param sibling of `collect_projection_receivers`' path-projection
/// trigger. In `apply_fn(fn: Function[A = X, B = Int64], a: X)` a lambda in
/// the `fn` slot is hinted from `X`, and only the `a` argument determines it,
/// so `a` is worth staging. Covers the callee's op-scoped `[X]` params (their
/// declared-type mentions ARE `Var::Global` terms — `extract_type_params`'
/// invariant) and its parent sort's params (the same pinning shape one scope
/// up, mentioned as `Ref`/nullary-`Fn` through the sort alias — both spellings
/// via [`elem_var_step`]). Empty whenever nothing is pinnable, no hof-shaped
/// argument mentions a pinnable param, or the mention walk cannot see the
/// spelling (a `Value::Node` param type) — staging then simply does not
/// extend, today's order stands.
fn op_tp_pinning_params(
    kb: &KnowledgeBase,
    functor: Symbol,
    op: &OperationInfoFull,
    pos_args: &[Rc<NodeOccurrence>],
    pos_slots: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Vec<Symbol> {
    // WI-849: the op table holds each param's `Var` directly. A non-`Global` entry is
    // SKIPPED, not refused — this function computes a STAGING HINT (which arguments to
    // type first), so an entry it cannot use costs only a missed reordering, never a
    // wrong judgement. Deliberately not an `unreachable!` even though
    // `extract_type_params` yields only `Global` today: `OpInfoRecord::type_params` is a
    // `pub` field on a `pub` struct, so an out-of-crate producer can hand this a `Rigid`
    // or `DeBruijn`, and aborting a downstream tool over a heuristic would be far worse
    // than declining to stage.
    let mut tp_vars: Vec<VarId> = op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(v) => Some(*v),
            _ => None,
        })
        .collect();
    // (code-review) Kind-gate + memoized read. A free op's parent is a NAMESPACE, and
    // the uncached `impl_param_symbols` → `type_params_of_sort` walk scanned the whole
    // symbol table per call — paid on every call with any lambda-or-VarRef argument
    // just to learn a namespace has no params. (WI-954 made that walk an owner-scope
    // read, so the memo is now about not rebuilding the pairs, not about the scan.)
    // `sort_type_params_as_pairs` is the same filter chain, memoized on
    // `sort_param_pairs_cache`. WI-956: the gate is
    // `impl_parent_sort_of_op`'s, which asks `has_kind` — see its doc for the
    // re-declared sort whose params this dropped under `kind_of`.
    if let Some(parent) = impl_parent_sort_of_op(kb, functor) {
        for (_, target) in sort_type_params_as_pairs(kb, parent).iter() {
            if let Term::Var(Var::Global(v)) = kb.get_term(*target) {
                tp_vars.push(*v);
            }
        }
    }
    if tp_vars.is_empty() {
        return Vec::new();
    }
    let ps = &op.params;
    // ONE walk per param type, shared by the hof-side scan and the collect.
    let mentions: Vec<bool> = ps
        .iter()
        .map(|(_, t)| type_mentions_op_tp(kb, t, &tp_vars))
        .collect();
    let some_hof_mentions_tp = ps.iter().enumerate().any(|(j, _)| {
        mentions[j]
            && param_arg_index(kb, ps, pos_slots, j, named_args)
                .and_then(|u| arg_at(pos_args, named_args, u))
                .is_some_and(|a| is_hof_shaped(kb, a) || arg_holds_function_value(kb, a))
    });
    if !some_hof_mentions_tp {
        return Vec::new();
    }
    ps.iter()
        .zip(&mentions)
        .filter(|(_, m)| **m)
        .map(|((s, _), _)| *s)
        .collect()
}

/// WI-20261204-41GH9 (078 §3) — is `arg` a call of a spec's member that names the spec in its
/// result alone (`Set.empty()`, `Coll.empty[T = Int64]()`): a call with no value of the spec,
/// whose provider the ladder chooses at the type the call is expected at?
pub(super) fn is_silent_spec_call(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    let Some(Expr::Apply { functor, .. }) = arg.as_expr() else {
        return false;
    };
    spec_op_parent_sort(kb, *functor).is_some_and(|spec| {
        signature_carrier(kb, *functor, spec) == Some(SignatureCarrier::ResultOnly)
    })
}

/// WI-20261204-41GH9 (078 §3) — the params of the callee whose arguments fix a type parameter
/// the parameter a SILENT spec call stands at mentions ([`is_silent_spec_call`]): in
/// `Set.insert(Set.empty(), 1)`, `x: T` fixes the `T` of `s: Self`. Typed first, they let the
/// silent call be hinted at `Set[T = Int64]` and answered there. Empty where no argument is
/// such a call, or its parameter mentions no type parameter of the callee.
fn silent_call_pinning_params(
    kb: &KnowledgeBase,
    functor: Symbol,
    op: &OperationInfoFull,
    pos_args: &[Rc<NodeOccurrence>],
    pos_slots: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Vec<Symbol> {
    let ps = &op.params;
    let silent: Vec<usize> = (0..ps.len())
        .filter(|&j| {
            param_arg_index(kb, ps, pos_slots, j, named_args)
                .and_then(|u| arg_at(pos_args, named_args, u))
                .is_some_and(|a| is_silent_spec_call(kb, a))
        })
        .collect();
    if silent.is_empty() {
        return Vec::new();
    }
    let mut tp_vars: Vec<VarId> = op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(v) => Some(*v),
            _ => None,
        })
        .collect();
    if let Some(parent) = impl_parent_sort_of_op(kb, functor) {
        for (_, target) in sort_type_params_as_pairs(kb, parent).iter() {
            if let Term::Var(Var::Global(v)) = kb.get_term(*target) {
                tp_vars.push(*v);
            }
        }
    }
    if tp_vars.is_empty() || !silent.iter().any(|&j| type_mentions_op_tp(kb, &ps[j].1, &tp_vars)) {
        return Vec::new();
    }
    ps.iter()
        .enumerate()
        .filter(|(j, (_, t))| !silent.contains(j) && type_mentions_op_tp(kb, t, &tp_vars))
        .map(|(_, (p, _))| *p)
        .collect()
}

/// WI-20261204-41GH9 (078 §3) — the hint a SILENT spec call argument ([`is_silent_spec_call`])
/// takes: its parameter's type at the instantiation the call's other arguments fix (`inst`),
/// where that is ground. `Set.empty()` at `Set.insert`'s `s: Self`, beside `x: T` fixed at
/// `Int64`, is typed at `Set[T = Int64]`, and the ladder answers there (a `HashSet`). Without
/// it the inner call was typed before `1` and refused as the ambiguity of an open `T`.
fn silent_spec_call_hint(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    pt: Option<&Value>,
    inst: Option<&Substitution>,
) -> Option<Value> {
    let (pt, inst) = (pt?, inst?);
    if !is_silent_spec_call(kb, arg) || value_contains_projection(kb, pt) {
        return None;
    }
    let at = resolve_type_deep_value(kb, inst, pt);
    (resolved_type_is_ground(kb, &at) && !type_mentions_type_var(kb, &at)).then_some(at)
}

/// WI-821: does a declared param type mention one of the callee's pinnable
/// type params? Leaves classify through [`elem_var_step`] — the shared
/// "element term → canonical var" primitive — so an op-tp's direct
/// `Var::Global` and a sort param's `Ref`/`Ident`/nullary-`Fn` alias spelling
/// answer uniformly (a `Var::Rigid` can never be in `tp_vars`, so its arm is
/// inert here).
///
/// ON EVERY CARRIER: a term by its subterms, any other through the view, leaf by leaf the
/// same question. It answered `false` off the term carrier, so a callback parameter whose
/// type rode an occurrence staged no sibling: over `each(s: Self, f: (q: T) -> Foo[T =
/// Int64, N = 3])`, `Sp.each(Car.car(1), lambda q -> mk(q.n))` typed `q` before its
/// receiver and was refused, "Sp.T.n: … no such member" (MEASURED).
pub(super) fn type_mentions_op_tp(kb: &KnowledgeBase, ty: &Value, tp_vars: &[VarId]) -> bool {
    match ty {
        Value::Term { id, .. } => type_term_mentions_op_tp(kb, *id, tp_vars),
        other => type_view_mentions_op_tp(kb, other, tp_vars),
    }
}

/// [`type_mentions_op_tp`] read through the view.
fn type_view_mentions_op_tp<V: TermView>(kb: &KnowledgeBase, ty: &V, tp_vars: &[VarId]) -> bool {
    if elem_var_step(kb, ty).is_some_and(|(v, _)| tp_vars.contains(&v)) {
        return true;
    }
    match ty.head(kb) {
        ViewHead::Functor { pos_arity, .. } => {
            view_any_child(kb, ty, pos_arity, |c| type_view_mentions_op_tp(kb, c, tp_vars))
        }
        _ => false,
    }
}

/// The `TermId` walk under [`type_mentions_op_tp`].
fn type_term_mentions_op_tp(kb: &KnowledgeBase, tid: TermId, tp_vars: &[VarId]) -> bool {
    term_any_subterm(kb, tid, &|t, _| {
        elem_var_step(kb, &TermIdView(t)).is_some_and(|(v, _)| tp_vars.contains(&v))
    })
}

/// WI-821: the substitution that instantiates a hof param type's callee type
/// params from the KNOWN sibling argument types — unify each known param's
/// DECLARED type against its argument's type (`a: X` vs `Wrap[A = GT]` pins
/// `X`), exactly the pinning the call itself performs later at argument
/// unification, done early so a lambda's hint can carry it. Nothing is added
/// when nothing is known or nothing BINDS (a monomorphic callee's pairs unify
/// without binding) — the hint then stays as declared.
///
/// WI-20260926-NEKR0: a type parameter several known arguments bind is their JOIN, bound
/// first — the instantiation `check_apply_iter` makes — so a hint cannot carry the first
/// argument's type where the call instantiates a wider one. A call with no join hints as
/// declared; the call itself refuses it.
///
/// INTO `s`, after what the receiver binds there ([`bind_self_receiver_params_for_hint`],
/// [`bind_spec_params_for_hint`]): the call binds a spec parameter from its receiver BEFORE it
/// unifies any argument, so a sibling argument meets that binding here as there — pinned from
/// the sibling first, `T` read a wider tuple than the receiver's provision binds and the lambda's
/// hint disagreed with the slot the call checks it against (MEASURED: review 9).
pub(super) fn hint_instantiation_into(
    kb: &mut KnowledgeBase,
    s: &mut Substitution,
    functor: Symbol,
    ps: &[(Symbol, Value)],
    known: &HashMap<Symbol, Value>,
) {
    if known.is_empty() {
        return;
    }
    if let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, functor) {
        let refs: Vec<(Symbol, &Value, &Value)> = ps
            .iter()
            .filter_map(|(p, d)| known.get(p).map(|a| (*p, d, a)))
            .collect();
        let mut probe = s.clone();
        if join_repeated_type_params(kb, &mut probe, JoinCandidates::TypeParams(&rec.type_params), &refs).is_ok() {
            *s = probe;
        }
    }
    for (psym, declared) in ps {
        if let Some(arg_ty) = known.get(psym) {
            // Probe on a CLONE of the accumulated σ and commit atomically: a
            // failed pair mutates as it goes and its partial bindings must not
            // ride into the hint (they would move a plain argument type error
            // onto a corrupted lambda binder). The clone sees earlier pairs'
            // bindings, so a pair that unifies alone but conflicts CROSS-pair
            // is also discarded whole — the fresh-probe version was blind to
            // that (code-review). `Substitution::clone` is O(1) (imbl), so
            // this is one unification per pair, not two.
            let mut probe = s.clone();
            if unify_types(kb, &mut probe, declared, arg_ty) {
                *s = probe;
            }
        }
    }
}

/// WI-20261001-80ZV8 — a DATA sort's parameter that several KNOWN arguments bind, instantiated
/// as the call will instantiate it ([`join_repeated_sort_params`], [`sort_params_join`]) and
/// FIRST, before the receiver and the siblings pin it — the order `check_apply_iter` asks in.
///
/// The call checks a lambda argument against its parameter at the call's instantiation, so the
/// hint the lambda is typed from has to carry that one. Pinned from the first sibling instead,
/// `Stack.each(c, shapes, lambda (v) -> area(v))` over `each(x: T, s: Self, f: (v: T) ->
/// Int64)`, a `Circle` and a `Stack[T = Shape]` hinted `v: Circle` and was then refused at
/// `f`, `expected Shape -> Int64, got Circle -> Int64`, where `each2(s, x, f)` loaded
/// (MEASURED). A projection-bearing parameter is left out here as it is there.
fn join_sort_params_for_hint(
    kb: &mut KnowledgeBase,
    s: &mut Substitution,
    functor: Symbol,
    ps: &[(Symbol, Value)],
    known: &HashMap<Symbol, Value>,
) {
    let Some(sort) = impl_parent_sort_of_op(kb, functor)
        .filter(|sort| known.len() > 1 && sort_params_join(kb, *sort))
    else {
        return;
    };
    let refs: Vec<(Symbol, &Value, &Value)> = ps
        .iter()
        .filter(|(_, declared)| !value_contains_projection(kb, declared))
        .filter_map(|(p, declared)| known.get(p).map(|arg| (*p, declared, arg)))
        .collect();
    join_repeated_sort_params(kb, s, sort, &refs);
}

/// WI-275/427/707: the top-down hint for ONE argument, given its declared parameter type.
/// Shared by the positional and named channels (they differ only in how `pt` is looked
/// up) and by both staging phases, so a hint cannot be computed one way before the
/// receiver is typed and another way after.
///
/// WI-821: `inst` — the [`hint_instantiation_into`] pinning callee type params from
/// known sibling argument types — is applied to the two hints that read the parameter in
/// the CALLER's terms, a HOF hint and a sequence literal's, as the projection elimination
/// is: the other hint kinds are gated on ground declared types and never mention a callee
/// type param.
pub(super) fn one_arg_hint(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    arg: &Rc<NodeOccurrence>,
    pt: Option<Value>,
    known: &HashMap<Symbol, Value>,
    arg_paths: &HashMap<Symbol, Vec<Symbol>>,
    wrapped: &HashMap<Symbol, Symbol>,
    inst: Option<&Substitution>,
    records: Option<CallRecords<'_>>,
) -> Option<Value> {
    // WI-485: eliminate a callback param projection for the lambda hint (`s.T ⟹ Int64`);
    // keep the original `pt` for the nested-call hint (that path is gated on a ground
    // type and rides the call-site path).
    let pt_hof = pt
        .as_ref()
        .and_then(|t| {
            eliminate_callback_hint_projection(kb, t, known, arg_paths, wrapped, functor, records)
        })
        .or_else(|| pt.clone());
    // Only a hof-shaped arg and a sequence literal consume `pt_hof` (their hints' own gates),
    // so the deep rebuild is skipped for every other argument.
    //
    // A SEQUENCE LITERAL reads it too — the parameter type in the CALLER's terms, projections
    // eliminated and the instantiation applied. It is typed BY its hint (WI-1096), so the raw
    // `p: List[T = (a: s.J, b: J)]` typed `[(a: [k], b: [k])]` with the callee's `s.J`, which no
    // caller names, and the argument check refused it against the eliminated slot (MEASURED:
    // review 9 — reached once the receiver's provision binds `J` at depth).
    let pt_hof = match (inst, pt_hof) {
        (Some(s), Some(t))
            if is_hof_shaped(kb, arg)
                || seq_literal_kind(kb, arg).is_some()
                || arg_holds_function_value(kb, arg) =>
        {
            Some(resolve_type_deep_value(kb, s, &t))
        }
        (_, t) => t,
    };
    let pt_eliminated = pt_hof.clone();
    // A sequence literal is typed BY its hint, so one still holding a projection the elimination
    // could not read — a STAGED literal, hinted before the receiver it projects is typed — would
    // be typed in the callee's names, which no caller value has: `f(mk(), [(a: 2, b: 3)], …)`
    // over `p: List[T = (a: s.J, b: s.J)]` was refused "expected (a: s.J, b: s.J)" (MEASURED, on
    // every build). Such a literal types bottom-up, and the call checks it against the slot.
    let seq_pt = pt_eliminated
        .as_ref()
        .filter(|t| !value_contains_projection(kb, t));
    // First what the slot says of a payload held in the argument, which no hint below says: with a
    // projection unread, in the callee's names, nothing, as of a literal.
    if let Some(slot) = seq_pt.and_then(|slot| option_payload_hint(kb, arg, slot)) {
        return Some(slot);
    }
    // WI-20261103-95S43 — A NESTED CALL IS NOT HINTED WITH A PROJECTION. The call reads a
    // parameter's projections (its elimination, after the args are typed) and checks the argument
    // against that reading, so a hint carrying one UNREAD pins the nested call's variable to a type
    // the check then refuses — an expression-carried one in the CALLEE's names, which the argument
    // does not have. MEASURED: `k(leaf(e: 1), nothing())` over `v: Option[T = s.E]` was refused
    // "expected Option[T = Int64], got Option[T = s.E]", `k(nothing())` over `v: Option[T =
    // MemStore.Key]` "… got Option[T = MemStore.Key]", and inside a spec `has(c, first(c))` over
    // `e: c.Elem` placed `first` at `Elem = c.Elem`, "another instance". [`nested_call_arg_hint`]
    // said its ground gate skipped a projection, and a projection rides a term and is ground. A
    // constructor's field type is checked as written, and a rigid projection there still hints
    // (`holder(v: nothing())` over `v: Option[T = MemStore.Key]` loads). Asked in the hint's
    // own closure: only a call argument the hints before it declined reaches it.
    // NO `Type` HINT (WI-20260824-JM6ZW). A sort written as an argument is a type value
    // because the LOADER recorded it so (`Expr::TypeValue`, proposal 055 §1), in an
    // operation body and in a rule body alike; the declared `Type` of the slot VALIDATES
    // that value in the argument check and decides nothing about what it is.
    // A constructor takes its variant from its slot (§8.2), and the slot is what the call's own
    // bracket or receiver fixes it at, as a literal's is: `HashSet[T = Colour.red].insert(s,
    // red(v: 1))`, which a set literal at that type is built by, was refused, "expected red, got
    // Colour". Where they fix a part of it the slot is read as it is written: an `if` in a tuple
    // was held to the callee's own `?B`.
    let variant_pt = match (inst, &pt) {
        (Some(s), Some(t)) if arg_is_constructor_application(kb, arg) && !type_is_ground(kb, t) => {
            Some(walk_type_deep_value(kb, s, t)).filter(|t| type_is_determined(kb, t))
        }
        _ => None,
    }
    .or_else(|| pt.clone());
    let base = hof_arg_hint(kb, arg, pt_hof)
        .or_else(|| silent_spec_call_hint(kb, arg, pt.as_ref(), inst))
        .or_else(|| spec_instance_arg_hint(kb, arg, pt.as_ref()))
        .or_else(|| {
            nested_call_arg_hint(kb, arg, pt.as_ref().filter(|t| !value_contains_projection(kb, t)))
        })
        .or_else(|| variant_slot_arg_hint(kb, arg, variant_pt.as_ref()))
        .or_else(|| seq_slot_arg_hint(kb, arg, seq_pt, SlotOwner::Call(functor)));
    if base.is_some() {
        return base;
    }
    // WI-20260828-5NSZY: the last kind, written after the chain rather than inside it
    // because its gate needs `&mut kb` (it performs a unification to walk the parameter
    // type through the constructor) while the ones above read immutably. Last, so it
    // cannot pre-empt a hint any of them would have produced.
    // WI-20260828-5NSZY review: the PROJECTION-ELIMINATED type (`pt_hof`), not the raw `pt`.
    // Every other callback-shaped hint reads the eliminated one (WI-485), and this hint's
    // whole job is to deliver an arrow to a name that will be checked against it — an
    // un-eliminated `s.T` there would be checked against a projection the caller has already
    // resolved. Falls back to `pt` when elimination declines, which is what `pt_hof` already
    // encodes. MEASURED: no verdict in the workspace changes, so this is an agreement with
    // the siblings rather than a fix — recorded because `one_arg_hint`'s own doc says the
    // non-HOF hints "never mention a callee type param", which this one can.
    let pt = pt_eliminated.or(pt)?;
    ctor_arg_unlocks_a_field_hint(kb, arg, &pt).then_some(pt)
}

/// The spec parameters a SELF-RECEIVER spec operation's receiver binds through its carrier's own
/// provision (`Sp.each(k, …)` over `each(s: Sp, f: (q: T) -> Int64, z: T)` at `Car provides Sp[T =
/// Option[T = Car]]`), read as the call reads them ([`concrete_receiver_carrier`],
/// [`bind_spec_params_from_provision`]) — into the hint's σ before any sibling argument pins them.
/// Nothing when the operation has no self-receiver, its receiver's type is not known yet, or the
/// receiver is no concrete carrier.
pub(super) fn bind_self_receiver_params_for_hint(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    functor: Symbol,
    params: &[(Symbol, Value)],
    known: &HashMap<Symbol, Value>,
) {
    let Some(spec_sort) = spec_op_parent_sort(kb, functor) else {
        return;
    };
    let Some(idx) = self_receiver_param_index(kb, params, spec_sort) else {
        return;
    };
    let Some(recv_ty) = known.get(&params[idx].0).cloned() else {
        return;
    };
    if let Some(carrier) = concrete_receiver_carrier(kb, spec_sort, &recv_ty) {
        bind_spec_params_from_provision(kb, subst, spec_sort, carrier, &recv_ty, Some(&params[idx].1));
    }
}

/// WI-20260828-N2FHM — the substitution that grounds a spec's OWN type params from the
/// receiver argument's carrier, computed at HINT time so a callback param that names one
/// can be eliminated before it hints a lambda.
///
/// THE GAP THIS CLOSES, measured. `Iterable.find(c: C, pred: (x: Element) -> Bool)` types
/// its callback binder from `Element`, a param of the SPEC — not, as `Stream.find`'s
/// `pred: (x: s.T)` does, a PROJECTION of a sibling. WI-485's elimination and WI-821's
/// `hint_instantiation_into` between them cover the projection and the callee-type-param
/// spellings; neither covers this one. `hint_instantiation_into` unifies the declared
/// `c: C` against `List[T = Row]` and so binds `C`, but nothing in the signature relates
/// `Element` to `C` — that relation lives in the carrier's PROVISION
/// (`List provides Stream provides Iterable[C = …, Element = T, E = {}]`), which is
/// exactly what [`carrier_param_receiver`] classifies and
/// [`bind_spec_params_from_carrier_param`] reads. So `find(rows, lambda r -> r.flag)`
/// hinted its binder with the bare sort ref `Iterable.Element`, the dot found no `flag`
/// on it, and the resulting `DotDispatchNoMatch` was swallowed by the match frame
/// (repaired separately) — leaving an un-desugared `Expr::DotApply` for eval to die on.
///
/// ONE DECISION PROCEDURE, TWO MOMENTS: this runs the SAME classification + binder pair
/// `check_apply` runs after the arguments are typed, differing only in where the
/// receiver's type comes from (the WI-793 `known` map rather than the typed results).
/// It cannot bind anything the later pass would not bind — same view, same provision,
/// same skip of the carrier param `C` — so it can only make a hint MORE ground, never
/// redirect a dispatch.
///
/// `false` whenever the classification declines (no carrier-param receiver, no provision
/// view, a receiver whose type no no-typing reader knows) or nothing binds; the hint then
/// stays exactly as declared, which is today's behaviour.
///
/// Binds into the SAME `subst` the sibling pins ([`hint_instantiation_into`]) fill after it,
/// not a second one the caller would have to merge — and BEFORE them, as the call binds a spec
/// parameter from its receiver before it unifies any argument: a pin that disagrees with the
/// provision is then dropped here as the argument's unification fails there, rather than the
/// hint reading the sibling's type where the call reads the provision's. One σ keeps the hint's
/// single deep resolve.
pub(super) fn bind_spec_params_for_hint(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    functor: Symbol,
    params: &[(Symbol, Value)],
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    known: &HashMap<Symbol, Value>,
) -> bool {
    if known.is_empty() {
        return false;
    }
    let pos_params = positional_param_indices(kb, params, pos_args.len(), named_args);
    let Some((spec_sort, carrier_sym, recv_ty, view, carrier_pvid, recv_arg_sym)) =
        carrier_param_receiver(
            kb,
            params,
            functor,
            pos_args,
            &pos_params,
            named_args,
            &|_i, pname| known.get(&pname).cloned(),
        )
    else {
        return false;
    };
    let bound = bind_spec_params_from_carrier_param(
        kb,
        subst,
        spec_sort,
        carrier_sym,
        carrier_pvid,
        &recv_ty,
        view.clone(),
        recv_arg_sym,
    );
    // And what the provision binds to a type of its own (`Bag provides Holder[C = Bag,
    // Element = Rec]`), which the call binds after its arguments: a hint has no arguments
    // to wait for.
    let ground = bind_ground_value_params_from_provider(kb, subst, spec_sort, &view);
    bound || ground
}

/// WI-20261013-M32C2 — the parameter list a call of a FUNCTION VALUE (`fn_type`, the type
/// the scope gives the callee) is checked against, for the hints its arguments take: its `A`
/// read by the application match ([`application_target`], what Path 2 of `check_apply_iter`
/// checks against) — the components where the call writes as many arguments as `A` has, the
/// whole `A` where it writes one — or `None` where it gives none: a count that cannot be
/// right, a callee whose type states no `A`.
///
/// Without it such a call took no slot hint of any kind, so a named operation and a function
/// value with the same parameter disagreed: with `f: (c: Colour.red) -> Int64`, `f(red(v: 1))`
/// was refused `expected red, got Colour` where `takeRed(red(v: 1))` loads (§8.2), and with
/// `f: (xs: List[T = Sp]) -> Int64`, `f([car(n: 1), van(n: 2)])` was refused as having no
/// element type where `total([…])` answers.
///
/// A QUANTIFIED value (`let g = lambda x -> x + x`) gets nothing: its arrow is under a ∀,
/// which the check opens per call and this reader does not, so it states no slots — the
/// reading such a call had before.
pub(super) fn function_value_param_slots(
    kb: &mut KnowledgeBase,
    fn_type: &Value,
    positional: usize,
    total: usize,
) -> Option<Vec<(Symbol, Value)>> {
    let callee_ty = extract_callable_type(kb, fn_type);
    let whole = |kb: &mut KnowledgeBase, a: Value| Some(vec![(kb.intern(&positional_label(0)), a)]);
    match application_target(kb, &Substitution::new(), &callee_ty) {
        ApplicationTarget::Tuple(fields) if total == fields.len() => Some(fields),
        // One argument for a wider tuple may be the tuple itself.
        ApplicationTarget::Tuple(fields) if total == 1 && positional == 1 => {
            let a = named_tuple_value(kb, &fields, crate::kb::node_occurrence::empty_span(), None);
            whole(kb, a)
        }
        ApplicationTarget::Whole(a) if total == 1 && positional == 1 => whole(kb, a),
        _ => None,
    }
}

/// WI-275: the top-down hints for every argument of a call, positional then named.
///
/// WI-793 note on why calling this BEFORE the staged arguments are typed is sound: the
/// projection-eliminated type is read by [`hof_arg_hint`], which answers `None` for anything
/// not [`is_hof_shaped`], and by a sequence literal's hint, which a projection the incomplete
/// map leaves unread withholds ([`one_arg_hint`]). A staged argument is never hof-shaped, so an
/// incomplete map can only make a staged literal type bottom-up — it cannot hint it wrongly.
/// That is what lets a staged argument keep the `nested_call_arg_hint` it would otherwise have
/// received.
///
/// `records`: the calling body and the call's own record ([`CallRecords`]) — an argument path is
/// read through the caller's `let` aliases as the call reads it ([`call_arg_paths`]), and a
/// parameter's path the hint opens is kept where the call's check reads it. `None` for a
/// reading that is no call's.
///
/// `site`: what the call's own bracket and receiver bind — see `inst` below.
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_arg_hints(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    op_params: Option<&Vec<(Symbol, Value)>>,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    known: &HashMap<Symbol, Value>,
    records: Option<CallRecords<'_>>,
    site: Option<&Substitution>,
) -> (Vec<Option<Value>>, Vec<Option<Value>>) {
    // WI-821: pin callee type params from the known sibling argument types once,
    // so every HOF hint below carries the instantiation (`Function[A = X]` hints
    // as `Function[A = Wrap[…]]` when the sibling `a: X` argument is known).
    //
    // WI-20260828-N2FHM: and, into the SAME σ, the callee spec's own params read off the
    // receiver's provision — the third spelling a callback param can name its element in
    // (`Iterable.find`'s `pred: (x: Element) -> Bool`), which neither the WI-485
    // projection elimination nor the pairwise pinning above can reach. See
    // [`bind_spec_params_for_hint`].
    //
    // Nothing is known of a call none of whose arguments has been typed yet — every call
    // without a higher-order argument — and then nothing below reads either map.
    //
    // `site` — WHAT THE CALL'S OWN BRACKET AND RECEIVER BIND
    // ([`call_site_bindings_for_hint`]) — is in σ before any of it, as the call binds them
    // before it reads an argument: a parameter they pin to an arrow hints a bare operation
    // name with it, whatever else is known.
    let inst = op_params
        .filter(|_| !known.is_empty() || site.is_some())
        .and_then(|ps| {
            let mut s = site.cloned().unwrap_or_default();
            if !known.is_empty() {
                join_sort_params_for_hint(kb, &mut s, functor, ps, known);
                bind_self_receiver_params_for_hint(kb, &mut s, functor, ps, known);
                bind_spec_params_for_hint(kb, &mut s, functor, ps, pos_args, named_args, known);
                hint_instantiation_into(kb, &mut s, functor, ps, known);
            }
            (!s.is_empty()).then_some(s)
        });
    // What a callback parameter's PROJECTION reads ([`projection_receivers`]): the sibling
    // argument's type, or the option its parameter receives for one the call will wrap in
    // `some(…)` — `app(5, lambda (x) -> x + 1)` behind `f: (x: k.T) -> Int64` hints `x` as the
    // `Int64` the call's own elimination reads. The two pinning readers above key on the
    // argument itself.
    let no_subst = Substitution::new();
    let receivers = match op_params {
        Some(ps) if !known.is_empty() => {
            projection_receivers(kb, inst.as_ref().unwrap_or(&no_subst), ps, known, functor)
        }
        _ => std::borrow::Cow::Borrowed(known),
    };
    let wrapped = wrapped_arg_params(kb, &receivers, known);
    let known = &*receivers;
    // WI-20260904-50B2K — WHICH PARAMETER A POSITIONAL ARGUMENT TAKES IS
    // [`positional_param_indices`]' QUESTION, not `ps.get(i)`. A named argument CONSUMES a
    // parameter, so a positional one beside it does not land at its own index — the
    // rank-among-NOT-named rule (WI-20260827-1F0QP), which `check_apply_iter` has always
    // used for the CHECK. This loop used a raw index, so the hint and the check read
    // different slots. Driven, and it is a WRONGLY REFUSED program rather than a missed
    // hint:
    //
    //     operation f4(a: Function[A = String, B = String],
    //                  b: Function[A = Int64,  B = Int64]) -> Int64
    //     f4(lambda x -> x + 1, a: g)
    //       -> "type mismatch in add.b (op-arg): expected String, got Int64"
    //
    // The lambda is parameter `b`, and the raw index hinted it with `a`'s `String`, so its
    // body was checked at the wrong type. BOTH BODIES reported it identically — this loop
    // is shared, which is what kept the defect symmetric and is why the rule-body/operation-body
    // agreement never showed it. Found by /code-review on the sibling list in
    // [`data_slot_arg_hints`], which had been corrected to this owner and left this one
    // disagreeing INSIDE ONE FUNCTION.
    //
    // ON AN OVER-APPLIED MIXED CALL THIS HINTS NOTHING, AND THE TWO OVER-ARITY SPELLINGS
    // THEREFORE DISAGREE. `positional_param_indices` answers `OverArity` with all-`None`
    // (its own documented decision: which argument is surplus has no answer), while its
    // `named_args.is_empty()` early return still maps `i < params.len()`. MEASURED:
    //
    //   f(lambda x -> x + x, 7, n: 2)   2 errors — the arity error, AND a spurious
    //                                   `missing requires Additive[T = …]` from the
    //                                   binder nothing hinted
    //   f(lambda x -> x + x, 2, 3)      1 error  — the arity error alone
    //
    // KEPT, and the reason is that every repair is worse than the symptom. Restoring a
    // leading-argument guess for the HINT re-creates exactly the defect the comment above
    // records — hint and check reading different slot owners — and a wrong hint is not
    // cosmetic: it checks a lambda body at the wrong type and REFUSES. Here the call is
    // already refused for arity, so what is at stake is one extra true-but-consequential
    // error on a program that cannot load either way, against re-opening a channel that
    // wrongly refused a VALID one. Raised by /code-review; measured before deciding.
    let pos_slots = op_params
        .map(|ps| positional_param_indices(kb, ps, pos_args.len(), named_args))
        .unwrap_or_default();
    // Each argument's value path by the parameter it binds — what a callback hint's neutral
    // projection is re-keyed to, as the call re-keys the slot ([`eliminate_callback_hint_projection`]).
    let no_aliases = HashMap::new();
    let aliases = records.map_or(&no_aliases, |r| r.caller.receiver_aliases());
    let arg_paths = match op_params {
        Some(ps) if !known.is_empty() => {
            call_arg_paths(kb, aliases, ps, &pos_slots, pos_args, named_args)
        }
        _ => HashMap::new(),
    };
    let mut pos_hints = Vec::with_capacity(pos_args.len());
    for (i, arg) in pos_args.iter().enumerate() {
        let pt = pos_slots
            .get(i)
            .copied()
            .flatten()
            .and_then(|slot| op_params.and_then(|ps| ps.get(slot)))
            .map(|(_, t)| t.clone());
        pos_hints.push(one_arg_hint(
            kb,
            functor,
            arg,
            pt,
            known,
            &arg_paths,
            &wrapped,
            inst.as_ref(),
            records,
        ));
    }
    let mut named_hints = Vec::with_capacity(named_args.len());
    for (name, arg) in named_args.iter() {
        // WI-426: match the named-arg label to its param by name.
        let pt = op_params
            .and_then(|ps| ps.iter().find(|(s, _)| same_label(kb, *s, *name)))
            .map(|(_, t)| t.clone());
        named_hints.push(one_arg_hint(
            kb,
            functor,
            arg,
            pt,
            known,
            &arg_paths,
            &wrapped,
            inst.as_ref(),
            records,
        ));
    }
    (pos_hints, named_hints)
}

/// The VALUE PATH each argument of a call is, by the parameter it binds — a variable, a field
/// path (`w.st`), or a `let` alias read as the path it names ([`canonical_receiver_path`]) — for
/// the neutral re-key of a projection over that parameter: in the call's parameters, return and
/// effects, and in a callback argument's hint, which must name the receiver as they do. An
/// argument that is no stable path (a call's result, a literal) has none.
pub(super) fn call_arg_paths(
    kb: &mut KnowledgeBase,
    aliases: &HashMap<Symbol, Vec<Symbol>>,
    params: &[(Symbol, Value)],
    pos_call_params: &[Option<usize>],
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> HashMap<Symbol, Vec<Symbol>> {
    let mut paths = HashMap::new();
    for (i, arg) in pos_args.iter().enumerate() {
        let Some((param, _)) = pos_call_params.get(i).copied().flatten().and_then(|p| params.get(p))
        else {
            continue;
        };
        if let Some(path) = stable_receiver_path(kb, arg) {
            paths.insert(*param, canonical_receiver_path(aliases, path));
        }
    }
    for (label, arg) in named_args {
        let Some((param, _)) = match_named_arg_param(kb, params, *label) else {
            continue;
        };
        let param = *param;
        if let Some(path) = stable_receiver_path(kb, arg) {
            paths.insert(param, canonical_receiver_path(aliases, path));
        }
    }
    paths
}

/// The parameters a call hands `some(arg)` for their argument — whose receiver
/// ([`projection_receivers`], borrowed where it changed none) is not the argument's own type —
/// each with the field the argument is at in it ([`some_payload_label`]). Such a parameter's value is built by the call, so a path
/// off it is the argument's only THROUGH that field: over `o: Option[T = Hold3]` given `k`,
/// `o.value.s` is `k.s`, and `o` itself is no path of the caller's ([`rekeyed_segs`]). Re-keyed
/// as the argument, `o.value.s` read as `k.value.s`, a path no value has, and `f(k, k.s.t)` over
/// `f(o: Option[T = Hold3], x: o.value.s.T)` was refused (MEASURED).
pub(super) fn wrapped_arg_params(
    kb: &mut KnowledgeBase,
    receivers: &std::borrow::Cow<'_, HashMap<Symbol, Value>>,
    arg_types: &HashMap<Symbol, Value>,
) -> HashMap<Symbol, Symbol> {
    let std::borrow::Cow::Owned(receivers) = receivers else {
        return HashMap::new();
    };
    let wrapped: Vec<Symbol> = receivers
        .iter()
        .filter(|(param, received)| {
            arg_types
                .get(*param)
                .is_some_and(|arg| !views_structurally_equal(kb, *received, arg))
        })
        .map(|(param, _)| *param)
        .collect();
    if wrapped.is_empty() {
        return HashMap::new();
    }
    let payload = some_payload_label(kb);
    wrapped.into_iter().map(|param| (param, payload)).collect()
}

/// WI-485: eliminate a cross-param projection in a callback PARAM type (e.g. find's
/// `pred: (x: s.T) -> Bool @ {EffP, -Modify[x]}`) against the receiver param's argument
/// type, so a LAMBDA callback's param is hinted with the THREADED element
/// (`s.T ⟹ Int64` when the receiver `s`'s argument is `xs: List[Int64]`). The WI-398
/// call-site elimination runs only AFTER every argument is synthesized — too late for a
/// lambda, whose BODY is checked at synthesis against the pushed param hint (a named-op
/// callback is unaffected: its own declared param drives, and the arrow conforms after the
/// WI-398 elimination). Returns the eliminated type, or `None` to keep the original when
/// the projection's receiver arg is not a known `VarRef`; an un-eliminable projection is
/// swallowed here (the later call-site elimination still reports a genuine bad projection
/// loudly), never silently grounded.
///
/// `arg_paths`: the arguments' value paths by parameter — a NEUTRAL the elimination leaves is
/// re-keyed to the argument it projects off, as the call re-keys the slot it then checks the
/// lambda against: hinted with the callee's `s.provider.K`, `lambda (x) -> 42` for `f: (x:
/// s.provider.K) -> Int64` was refused against the call's `st.provider.K` (MEASURED: review 9).
///
/// `records`: where the call's check reads the field paths this opens ([`CallRecords`]) — off an
/// argument that is no path, hinted at one unknown and checked at another, `lambda (x) -> 42`
/// for `f: (x: h.s.T) -> Int64` was refused "expected ?T -> Int64, got ?T -> Int64".
fn eliminate_callback_hint_projection(
    kb: &mut KnowledgeBase,
    pt: &Value,
    param_arg_types: &HashMap<Symbol, Value>,
    arg_paths: &HashMap<Symbol, Vec<Symbol>>,
    wrapped: &HashMap<Symbol, Symbol>,
    fn_sym: Symbol,
    records: Option<CallRecords<'_>>,
) -> Option<Value> {
    if param_arg_types.is_empty() || !value_contains_projection(kb, pt) {
        return None;
    }
    let ctx = TypeErrorContext::OperationReturn {
        op_name: fn_sym,
        surface: None,
    };
    Discharge {
        arg_paths: Some(arg_paths),
        wrapped: Some(wrapped),
        ..Discharge::new(param_arg_types, Receivers::Call(records), &ctx, None)
    }
    .eliminate(kb, pt)
    .ok()
}

/// WI-427: true iff the type mentions a `TypeExtractor.TypeVar` form anywhere — an
/// operation's own type parameter, which is out of scope as a top-down hint for a
/// *different* call (and a wildcard in the subtype relation, so it could never pin by
/// equality anyway). The recursive complement of [`type_is_ground`], which catches logic
/// vars and SORT-param refs but keys its functor test on sort-param symbols only. Read
/// through the view, so on any carrier.
pub(super) fn type_mentions_type_var<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    match v.head(kb) {
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            // Not the type face of the entity `TypeVar`, which shares its name and is that
            // entity's nominal type (`type_head`'s face arm).
            (!functor.is_type_face()
                && kb.qualified_name_of(functor) == "anthill.prelude.TypeExtractor.TypeVar")
                || view_any_child(kb, v, pos_arity, |c| type_mentions_type_var(kb, c))
        }
        _ => false,
    }
}

/// WI-427: the expected-type hint for a nested-call argument — the
/// `expected → argument` half of bidirectional inference (WI-379 delivered
/// the `argument → expected` half). The declared param type flows *down*
/// into an argument that is itself a call, so a callee type-param that
/// appears ONLY in the argument's return type
/// (`poly[X]() -> Wrapper[P = Inner[T = X]]` in a
/// `Wrapper[P = Inner[T = String]]` slot) is pinned by the call context
/// instead of failing "X unconstrained".
///
/// SOUNDNESS (the WI-379 variance sidestep, expansion-during-unification.md):
/// the hint is pushed only where it pins by EQUALITY — a fully-GROUND
/// declared param type (no logic var, no sort-param ref, no TypeVar
/// anywhere). A call's PARAMETER type holding a projection is not handed here
/// ([`one_arg_hint`]); a constructor's FIELD type is, as written. Inside the argument's own
/// `check_apply_iter` the hint is consulted only AFTER its arguments pinned
/// the params (the WI-270/379 fill-only-still-free order) and a
/// contradicting hint binds nothing — so a wrong hint cannot mask the
/// normal arg-vs-param mismatch diagnostic, and no metavariable is ever
/// solved through a `<:` constraint.
pub(super) fn nested_call_arg_hint(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    param_type: Option<&Value>,
) -> Option<Value> {
    let pt = param_type?;
    // A bare citation of a relation is a call of it with no arguments (060.1 §9 item 2,
    // WI-20261127-DAPCN S2): `take(tag)` at `r: Relation[T = (x: Wrap[T = Colour]), …]` fixes
    // `tag`'s column at `Colour`, as `take(mk())` fixes `mk[T]`'s `T`. Unhinted, the citation
    // left its column open and was refused for it.
    let is_call_arg = match &arg.kind {
        NodeKind::Expr {
            expr: Expr::Apply { .. },
            ..
        } => true,
        NodeKind::Expr {
            expr: Expr::Ref(sym) | Expr::VarRef { name: sym },
            ..
        } => kb.cites_a_relation(*sym),
        _ => false,
    };
    // A bare `Option` takes a value of any type, an option or its payload, and pins nothing: told
    // that it gives an `Option`, the `?a - ?b` of `held(?a - ?b)` over `held(o: Option)` was read as
    // one, and reached `held` bare (MEASURED, WI-20261227-0H77H).
    let pins_by_equality = resolved_type_is_ground(kb, pt)
        && !type_mentions_type_var(kb, pt)
        && !is_bare_option(kb, pt);
    if is_call_arg && pins_by_equality {
        Some(pt.clone())
    } else {
        None
    }
}

/// WI-20260826-JSFHG: the hint a slot declared with a VARIANT type — `Colour.red`,
/// `Option.some[T = Int64]` — pushes down to a CONSTRUCTOR-application argument, so the
/// application is classified at the constructor §8.2 says it belongs to rather than at
/// the parent sort. The `expected → argument` direction of the same decision
/// [`check_constructor_iter`] makes from its own `expected`, and it shares that decision's
/// ONE predicate ([`type_head_names_an_entity`]) so the two cannot drift.
///
/// A HINT KIND confined the way its siblings are: gated on the slot
/// naming an entity AND on the argument being a TUPLE literal or a constructor application
/// ([`arg_is_constructor_application`]) — the argument shapes whose classification this
/// changes. Every other argument keeps exactly the `hof_arg_hint` /
/// `nested_call_arg_hint` it has today. A LIST/SET literal was a
/// third shape here and is now [`seq_slot_arg_hint`], its own kind: that gate asks about
/// the ELEMENT type and admits a callable as well as an entity, which is a different
/// question from §8.2's classification and did not belong in a function named for it.
///
/// ITS POPULATION ON EXISTING CODE IS EMPTY, which is the soundness argument and is
/// measurable rather than asserted: before this ticket a slot declared with a variant type
/// was UNSATISFIABLE — every constructor application typed at the parent, so the program
/// did not load — so no loading program has such a slot for the hint to reach.
///
/// **THE SECOND HALF OF THAT ARGUMENT — "so it can only turn a refusal into an acceptance,
/// never the reverse" — IS RETIRED**, and this is where it stood. It was true of this hint
/// ALONE and is false of it beside WI-20260826-7JDWY's element check. MEASURED:
/// `takeReds(l: List[T = Colour.red])` applied to `[r, c]` with `r: Colour.red` and
/// `c: Colour` is refused now (`list.element 2: expected red, got Colour`) and LOADED
/// before, because with no hint the literal's element type was element ONE's and element
/// two was never looked at. The new verdict is the correct one; what is gone is the
/// ARGUMENT, so a future widening of this gate is not justified by a claim that stopped
/// being true — its flip-set has not been measured and would have to be. The row is
/// `wi_7jdwy_hinted_literal_elements_test::the_restored_argument_hint_also_turns_an_-
/// acceptance_into_a_refusal`.
///
/// IT SEES ONLY THE DECLARED TYPE, which is a real limit rather than a simplification:
/// `entity box(v: T)` declares a type VAR, so a variant arriving through the parameter
/// (`Box[T = Colour.red]`) is invisible here and needs the expected type substituted in
/// first. [`variant_field_expected_from_ctor`] is that second reading, consulted after
/// this one declines.
pub(super) fn variant_slot_arg_hint(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    param_type: Option<&Value>,
) -> Option<Value> {
    let pt = param_type?;
    // Cheapest gate first: only these two argument
    // shapes can change reading here. The TUPLE test runs FIRST — see
    // [`arg_is_tuple_literal`] for why the constructor test would otherwise swallow it.
    // A LIST/SET literal has its own hint kind beside this one ([`seq_slot_arg_hint`]);
    // it lived here while the variant case was the only one that needed it.
    if arg_is_tuple_literal(kb, arg) {
        return type_mentions_an_entity(kb, pt).then(|| pt.clone());
    }
    if arg_is_constructor_application(kb, arg) {
        return type_head_names_an_entity(kb, pt).then(|| pt.clone());
    }
    None
}

/// WI-20260826-JSFHG: is this argument a CONSTRUCTOR APPLICATION — the two surface forms
/// [`check_constructor_iter`] itself handles? The explicit `Expr::Constructor` (a field-
/// named build, `red(v: 1)`) and an `Expr::Apply` whose functor is a registered
/// constructor (the implicit form `check_apply_iter` routes there), and a BARE 0-ary
/// reference, which [`check_bare_ref`] routes there with no arguments at all.
///
/// EACH ARM BORROWS ITS OWN DESTINATION'S PREDICATE rather than picking one for all three,
/// because the two destinations do not ask the same question and this gate must agree with
/// whichever one the argument actually reaches: the applied forms are keyed on
/// [`KnowledgeBase::entity_field_types`], which is what `check_constructor_iter` reads to
/// decide it has a constructor, and the bare form on
/// [`KnowledgeBase::is_constructor_symbol`], which is what `check_bare_ref` reads. They
/// differ exactly where it matters — a FIELDLESS `entity red` has no field-types entry, so
/// the field-types predicate answers `false` for §8.2's own worked example. Measured: with
/// one predicate at all three arms, `takeRed(red)` on a fieldless enum was still refused.
///
/// ALL THREE BARE SPELLINGS, and `VarRef` is the one that actually arrives — measured, a
/// bare `red` in an argument loads as `Expr::VarRef`, so a `Ref | Ident` arm alone left the
/// gate answering `false` on the very shape it was added for. A bare name's Expr variant
/// is not decided by whether it turns out to name a constructor.
pub(super) fn arg_is_constructor_application(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    match &arg.kind {
        NodeKind::Expr {
            expr: Expr::Constructor { .. },
            ..
        } => true,
        NodeKind::Expr {
            expr: Expr::Apply { functor, .. },
            ..
        } => kb.entity_field_types(*functor).is_some(),
        // A BARE 0-ARY REFERENCE (`takeRed(red)`), which [`check_bare_ref`] routes to
        // `check_constructor_iter` with no arguments — so it IS an application here even
        // though nothing is applied at the surface. Found by /code-review, and it is §8.2's
        // OWN worked example (`sort Color { entity red; entity green; entity blue }`): the
        // field-carrying spellings were the only ones the first cut reached, which made
        // the fieldless enum — the shape the spec illustrates the feature with — the one
        // shape still unable to inhabit its own variant type.
        //
        // A LOCAL BINDING OF THE SAME NAME COSTS NOTHING: `check_bare_ref` resolves
        // `env.lookup_var` FIRST and returns the variable's type without reading
        // `expected` at all, so a hint pushed at a shadowed name is inert.
        NodeKind::Expr {
            expr: Expr::Ref(sym) | Expr::Ident(sym) | Expr::VarRef { name: sym },
            ..
        } => kb.is_constructor_symbol(*sym),
        _ => false,
    }
}

/// WI-20260911-VNQTR — is `arg` a function value WRITTEN AS ONE — a lambda, or a bare
/// operation name, which eta-lifts — the two shapes a function-typed field types at the
/// instance its construction states ([`arrow_field_expected_from_ctor`])?
pub(super) fn arg_is_function_value_literal(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    matches!(
        &arg.kind,
        NodeKind::Expr {
            expr: Expr::Lambda { .. },
            ..
        }
    ) || arg_is_bare_operation_name(kb, arg)
}

/// Does `arg` hold a function value written where it stands — a lambda or an operation name,
/// alone or as a field or element of a construction or a literal (`some(tyOf)`, `[tyOf]`,
/// `h(f: lambda (x) -> tyOf(x))`)? Such a value is typed at the instance the call gives its
/// slot, so a sibling that fixes that instance is typed first ([`op_tp_pinning_params`]) and
/// the argument is hinted at the call's instantiation ([`one_arg_hint`]) — the requirement of
/// the operation it calls is built there, at load (proposal 073 §6.3).
pub(super) fn arg_holds_function_value(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    if arg_is_function_value_literal(kb, arg) {
        return true;
    }
    match &arg.kind {
        NodeKind::Expr {
            expr: Expr::ListLit(es) | Expr::SetLit(es),
            ..
        } => es.iter().any(|e| arg_holds_function_value(kb, e)),
        NodeKind::Expr {
            expr: Expr::TupleLit { positional, named },
            ..
        } => positional
            .iter()
            .chain(named.iter().map(|(_, a)| a))
            .any(|a| arg_holds_function_value(kb, a)),
        NodeKind::Expr {
            expr:
                Expr::Constructor {
                    pos_args,
                    named_args,
                    ..
                },
            ..
        } => pos_args
            .iter()
            .chain(named_args.iter().map(|(_, a)| a))
            .any(|a| arg_holds_function_value(kb, a)),
        NodeKind::Expr {
            expr:
                Expr::Apply {
                    functor,
                    pos_args,
                    named_args,
                    ..
                },
            ..
        } if kb.entity_field_types(*functor).is_some() => pos_args
            .iter()
            .chain(named_args.iter().map(|(_, a)| a))
            .any(|a| arg_holds_function_value(kb, a)),
        _ => false,
    }
}

/// WI-20260828-8Q0Q5: is `arg` a BARE OPERATION NAME — the spelling that eta-lifts?
///
/// An `Expr::Apply` is excluded: `inc` is a name the reader may lift to a function value;
/// `inc(x)` is a call and already carries its own type.
///
/// A BARE name, so read as one is (kernel-language §4.4): a type face is the type, not the
/// function ([`KnowledgeBase::is_type_value_head`]), and the plain symbol of a sort beside
/// a same-named operation is the operation, in a data context (WI-20261022-7EXEY). It
/// asked for the keyword written first, which lifted the pair in one order only (WI-974).
///
/// A member named on its sort without parentheses (`Sp.t`) is the same spelling: an
/// application with no arguments and no parentheses, read as the one-segment name
/// ([`paren_less_member_as_function`]).
pub(super) fn arg_is_bare_operation_name(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    let paren_less_member = || match arg.as_expr() {
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) if arg.is_paren_less() && pos_args.is_empty() && named_args.is_empty() => Some(*functor),
        _ => None,
    };
    leaf_var_ref(arg).or_else(paren_less_member).is_some_and(|head| {
        kb.has_kind(head, crate::intern::SymbolKind::Operation) && !kb.is_type_value_head(head)
    })
}

/// WI-20260828-8Q0Q5: the hint an ARROW-typed constructor FIELD pushes down to a bare
/// operation-name argument, so the name eta-lifts against the DECLARED arrow and the
/// arrow's EFFECT ROW binds.
///
/// A HINT KIND OF ITS OWN. Without it the argument was typed with NO expected type at all:
/// the surrounding arm looks `entity_field_types` up only when some argument is a call, a
/// tuple or a constructor application, and a bare name is none of those. So
/// [`check_bare_ref`] had no arrow to lift against, the operation's declared row never met
/// the field's row PARAMETER, and the row escaped the construction unbound — surfacing at
/// the constructing operation as `undeclared effect ?_`.
///
/// MEASURED, and each row isolates one axis (`wi_8q0q5_arrow_field_eta_row_test`): the same
/// eta-lifted operation into an OPERATION-PARAMETER arrow slot with the same row parameter
/// was already clean — that path pushes its declared param type down — so this is the FIELD
/// path and not eta-lift; an inline `lambda` in the same FIELD slot was already clean, so it
/// is the bare-NAME reading and not the arrow.
///
/// GATED ON THE FIELD BEING CALLABLE BY HEAD, not on the argument alone: pushing an
/// expected type where none was pushed before can only change a reading, so the hint is
/// confined to the slot whose reading it is for. [`type_head_is_callable`] is the same
/// question `validate_callback_effect_row` asks when it routes a slot, so the two cannot
/// drift on what a callable is.
pub(super) fn arrow_slot_arg_hint(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    field_type: Option<&Value>,
) -> Option<Value> {
    let ft = field_type?;
    if !arg_is_bare_operation_name(kb, arg) {
        return None;
    }
    if type_head_is_callable(kb, ft) {
        Some(ft.clone())
    } else {
        None
    }
}

/// WI-462: the expected type a TUPLE-LITERAL constructor field value should receive — the
/// `expected → field-value` push the constructor BUILD already performs via unify, surfaced
/// here as a top-down hint. A tuple literal carries no constructor of its own, so the
/// constructor's expected-seed binds its component vars only AFTER it is typed (too late to
/// shape the built tuple type). Here we replay that seed in a SCRATCH subst — unify the
/// parent sort type against the constructor's `expected`, then walk the field's declared
/// type through it — to derive the field value's expected (`some(...)` whose declared field
/// is `value: T` and whose expected is `Option[T = (xs.T, …)]` yields `(xs.T, …)`). `None`
/// unless `expected` is a parameterized type of the constructor's parent sort and the walk
/// SPECIALIZES the field type to a `named_tuple` (the only shape a tuple literal threads).
///
/// WI-946 left the STRICT accessor here, alone among the belongs-to readers, because
/// no probe made the difference observable: an eponymous parametric `sort Box { sort
/// T = ?; entity Box(v: T) }` gets no hint (strict answers `None`), yet both the
/// direct build `Box((a, b))` against `Box[T = (Int64, Int64)]` and the WI-462-shaped
/// path-dependent `Box((h, t))` off a `case cons(h, t)` destructure load clean either
/// way — the components type bottom-up to the same thing the hint would have pushed.
/// Recorded rather than converted: the ticket's bar is a test that FAILS before the
/// change, and there is none. Converting is still the right move the moment one exists.
pub(super) fn tuple_field_expected_from_ctor(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    expected: &Option<Value>,
) -> Option<Value> {
    let walked = ctor_field_expected(kb, ctor_sym, field_sym, expected)?;
    // Only a useful hint if the walk produced a concrete tuple type (a still-abstract
    // field param, or a non-tuple field, leaves a tuple literal nothing to thread).
    matches!(extract_type(kb, &walked), TypeExtractor::NamedTuple(_)).then_some(walked)
}

/// One constructor field's declared type, INSTANTIATED by unifying the constructor's
/// parent sort against `expected` — `Box`'s `v: T` read as `Colour.red` when the slot
/// awaits a `Box[T = Colour.red]`.
///
/// Extracted from [`tuple_field_expected_from_ctor`], which was the only caller and kept
/// only the tuple-typed answers. [`variant_field_expected_from_ctor`] wants the same walk
/// and a different filter, and doing the unify twice in two spellings is how the two
/// readings of one field would drift.
pub(super) fn ctor_field_expected(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    expected: &Option<Value>,
) -> Option<Value> {
    let exp = expected.as_ref()?;
    let (_, field_decl) = kb
        .entity_field_types(ctor_sym)?
        .iter()
        .find(|(s, _)| *s == field_sym)?
        .clone();
    // WI-20260828-5NSZY: the TOTAL belongs-to. WI-946 left `strict_parent_sort` here alone
    // among the belongs-to readers, recording that converting was "the right move the moment
    // a failing test exists" — for an EPONYMOUS parametric sort (`sort Wrap { sort T = ?;
    // entity Wrap(v: T) }`) strict answers `None`, so no hint was pushed, and every probe it
    // had typed bottom-up to the same thing anyway. WI-20260828-2TMB5 supplied that test by
    // making a missing hint a REFUSAL rather than a worse inference: `apply_it(Wrap(inc),
    // 41)` was a hard load error while the `Option`/`some` spelling of the identical program
    // returned 42, and a lambda in the same slot returned 41. Same author-written arrow,
    // three verdicts by spelling.
    let parent_sym = kb.sort_of_constructor(ctor_sym)?;
    // The sort AT ITS OWN PARAMETERS, whose variables the field's declared type names: the
    // bare name binds nothing (WI-20261001-80ZV8, stage (e) — it used to, through the
    // unifier's canonical channel).
    let own = own_application(kb, parent_sym);
    let mut subst = Substitution::new();
    if !unify_types(kb, &mut subst, &TermIdView(own), exp) {
        return None;
    }
    Some(walk_type_deep_value(kb, &subst, &field_decl))
}

/// [`variant_slot_arg_hint`] for a field whose VARIANT type arrives through a type
/// parameter — the one-level-nested case its own gate cannot see.
///
/// `variant_slot_arg_hint` asks [`type_head_names_an_entity`] of the field's DECLARED
/// type. For `entity box(v: T)` that is the type var `T`, which names no entity, so no
/// hint reached the argument and `box(v: red(v: 1))` classified `red(…)` at `Colour` —
/// making `Box[T = Colour.red]` uninhabitable exactly as §8.2's own variant types were
/// before WI-20260826-JSFHG, one level down. Driven: `mk() -> Box[T = Colour.red] =
/// box(v: red(v: 1))` reported *"expected Box[T = red], got Box[T = Colour]"*. Found by
/// `/code-review`.
///
/// SAME CONFINEMENT AS ITS SIBLING, and it is what keeps this from widening anything:
/// gated on the argument being a constructor application, and consulted only AFTER the
/// declared-type hint has declined — so a slot that already had a hint keeps it, and the
/// only arguments whose reading changes are those that had none.
pub(super) fn variant_field_expected_from_ctor(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    expected: &Option<Value>,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    if !arg_is_constructor_application(kb, arg) {
        return None;
    }
    let walked = ctor_field_expected(kb, ctor_sym, field_sym, expected)?;
    type_head_names_an_entity(kb, &walked).then_some(walked)
}

/// WI-20261013-M32C2 — [`seq_slot_arg_hint`] for a field whose element type is a parameter
/// of the constructor's sort: the peer of [`variant_field_expected_from_ctor`], walking
/// through the same [`ctor_field_expected`].
///
/// A constructor is a call (§8.1), so the declaration rule is the call's, read at `fixed` —
/// the instance the construction's own bracket and receiver bind. A slot whose element type
/// the construction instantiates declares nothing, and the literal joins: `box(xs: [car(n:
/// 1), van(n: 2)])` over `entity box(xs: List[T = V])` is refused, `Car ⊔ Van` having no
/// join, at a declared `Box[V = Sp]` too — the arguments instantiate `V`, and the literal's
/// join is this one's contribution — as `cnt([…])` is at a declared return. Where the
/// construction fixes `V` itself the slot is `List[T = Sp]` and declares: `Box.box[V =
/// Sp](xs: […])` and `Box[V = Sp].box(xs: […])` load, as `cnt[A = Sp]([…])` does.
///
/// The checking-direction shapes ([`element_is_read_by_the_checking_direction`]) are read
/// at `instance`, the expectation included, as the variant peer reads them: `-> Bag[V =
/// Colour.red] = bag(xs: [red(v: 1)])` classifies the element at `red`, as `-> Box[V =
/// Colour.red] = box(x: red(v: 1))` does.
pub(super) fn seq_field_expected_from_ctor(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    fixed: &Option<Value>,
    instance: &Option<Value>,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    let kind = seq_literal_kind(kb, arg)?;
    if let Some(hint) = ctor_field_expected(kb, ctor_sym, field_sym, fixed).and_then(|walked| {
        seq_slot_arg_hint(kb, arg, Some(&walked), SlotOwner::Construction(ctor_sym))
    }) {
        return Some(hint);
    }
    let walked = ctor_field_expected(kb, ctor_sym, field_sym, instance)?;
    let element = declared_element_type(kb, kind, Some(&walked))?;
    element_is_read_by_the_checking_direction(kb, &element).then_some(walked)
}

/// WI-20260828-5NSZY — [`arrow_slot_arg_hint`] for a field whose ARROW arrives through a
/// type PARAMETER, the one-level-nested case its own gate cannot see. The exact peer of
/// [`variant_field_expected_from_ctor`], walking through the same [`ctor_field_expected`],
/// and gated on the WALKED type rather than the declared one.
///
/// `arrow_slot_arg_hint` asks [`type_head_is_callable`] of the field's DECLARED type. For
/// `entity some(value: T)` that is the type var `T`, which is not callable, so no hint
/// reached the argument. Since WI-20260828-2TMB5 that is not merely a worse message: a bare
/// operation name with no arrow to lift against is REFUSED, because such a value cannot be
/// minted — [`attach_eta_dispatch_dict`] reads the expected arrow to pin both the
/// requirement dictionary and the argument-spread labels, and has nothing to read without
/// one. So the author who wrote `o: Option[T = Function[…]]` had pinned an arrow that never
/// reached the name.
///
/// IT TAKES BOTH HALVES, and this one alone was measured to fire NOWHERE: the walk needs
/// the CONSTRUCTOR's own `expected`, and an op-call argument that is a constructor
/// application was given none unless its parameter type named an ENTITY
/// ([`variant_slot_arg_hint`]'s gate) — `Option[T = …]` names a SORT. See
/// [`ctor_arg_unlocks_a_field_hint`], which supplies it.
///
/// AND A LAMBDA, AHEAD OF THE DECLARED FIELD TYPE (WI-20260911-VNQTR). A function value in a
/// field is typed at the instance the construction states, as a callback is at the callee's
/// σ: `h[A = Int64](f: tyOf)` and `h(f: lambda (x) -> tyOf(x))` expected at `H[A = Int64]`
/// give `tyOf` an `Int64` to read. At the declared `(x: A) -> Type` the lambda's `x` was
/// nothing and `tyOf(x)` was refused "unconstrained", and the operation's dictionary was
/// minted at no type (MEASURED). The declared type stays the answer where the instance says
/// nothing ([`arrow_slot_arg_hint`]). Those two shapes and no other: a bare name of a local
/// or a parameter is a value with a type of its own, and the walk asked for every one of
/// them cost a construction-heavy load a tenth of its time (MEASURED).
pub(super) fn arrow_field_expected_from_ctor(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    expected: &Option<Value>,
    arg: &Rc<NodeOccurrence>,
) -> Option<Value> {
    if !arg_is_function_value_literal(kb, arg) {
        return None;
    }
    let walked = function_field_expected(kb, ctor_sym, field_sym, expected)?;
    type_head_is_callable(kb, &walked).then_some(walked)
}

/// [`ctor_field_expected`], of a function value in the field. What the instance leaves open is
/// the construction's to choose, and not a parameter that the function type leaves out
/// ([`function_takes_less`]): at `Strm[T = List[T = ?]]`, `strm(t: [1], fn: len)` takes
/// `len(x: List[T = Int64])` for its `fn: (x: T) -> Int64`.
pub(super) fn function_field_expected(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    field_sym: Symbol,
    instance: &Option<Value>,
) -> Option<Value> {
    let instance = instance.as_ref().map(|e| expand_sorts_where_it_stands(kb, e, SlotVar::Flexible));
    ctor_field_expected(kb, ctor_sym, field_sym, &instance)
}

/// WI-20260828-5NSZY — the OTHER half: may a call's declared parameter type be pushed into
/// a CONSTRUCTOR-APPLICATION argument, because doing so unlocks a field hint the declared
/// field type alone does not give — an ARROW for a bare operation name, and (WI-20261013-
/// M32C2) a VARIANT for a construction or for a literal's elements, the §8.2 readings
/// [`variant_field_expected_from_ctor`] and [`seq_field_expected_from_ctor`] make at the
/// instance the construction is expected at?
///
/// The variant arms close §8.2 one level down: `takeBox(box(x: red(v: 1)))` over
/// `takeBox(b: Box[V = Colour.red])` was refused `expected Box[V = red], got Box[V =
/// Colour]` — the construction typed with no expectation, its `red` classified at the
/// parent — where `-> Box[V = Colour.red] = box(x: red(v: 1))` loads. A literal's DECLARED
/// element type is not among them: a construction's parameter is its arguments' to
/// instantiate, and an expectation does not fix it (§4.6).
///
/// THE GATE IS THE WHOLE ANSWER, not a formality. Pushing an expected type where none was
/// pushed before is not neutral for a constructor: `check_constructor_iter` reads it for the
/// §8.2 classification decision (`expected_names_an_entity`, WI-20260826-JSFHG) and seeds it
/// into the build after the field loops (WI-384/WI-270). So this does not push whenever the
/// argument is a constructor, nor whenever it carries a bare name — it performs the walk
/// the field hint would perform and pushes only when that walk actually reaches a CALLABLE
/// for a field whose argument IS a bare operation name, an ENTITY for one that is a
/// construction, or an entity or callable ELEMENT for one that is a literal — each where the
/// declared field type does not already. The hint therefore fires exactly where it changes
/// the reading it exists to change, and the census of what newly receives one is that set.
pub(super) fn ctor_arg_unlocks_a_field_hint(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    pt: &Value,
) -> bool {
    if instance_types_a_function_value_in(kb, arg, pt) {
        return true;
    }
    let NodeKind::Expr {
        expr:
            Expr::Constructor {
                name,
                pos_args,
                named_args,
                ..
            },
        ..
    } = &arg.kind
    else {
        return false;
    };
    let (ctor, pos_args, named_args) = (*name, pos_args.clone(), named_args.clone());
    // The cheap predicate FIRST: this runs for every constructor-shaped argument of every
    // call that reaches the hint chain, and `entity_field_types(..).to_vec()` allocates.
    // Nothing below can fire unless some argument has a shape a field hint reads.
    let reads_a_field_hint = |kb: &KnowledgeBase, a: &Rc<NodeOccurrence>| {
        arg_is_function_value_literal(kb, a) || arg_is_constructor_application(kb, a)
    };
    if !pos_args
        .iter()
        .chain(named_args.iter().map(|(_, a)| a))
        .any(|a| reads_a_field_hint(kb, a))
    {
        return false;
    }
    let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
        return false;
    };
    let exp = Some(pt.clone());
    // THE WALK MUST UNLOCK SOMETHING. A field whose DECLARED type is already callable is
    // [`arrow_slot_arg_hint`]'s (WI-20260828-8Q0Q5), which reads the declaration and needs
    // no `expected` at all — firing here for one of those would push an expected type into a
    // constructor purely to re-derive a hint that already exists, widening what
    // `check_constructor_iter` sees for no reading. MEASURED: without this condition the
    // hint fires on four stdlib call sites (`Stream.splitFirst`, `Iterable.iterator`,
    // `FiniteCollection.collect`) plus `wi8q0q5`'s arrow-field carrier, every one of them an
    // already-arrow field; with it, on nothing but the nested-through-a-parameter shape.
    //
    // The same holds of the variant arms: a field whose declared type already names an
    // entity is [`variant_slot_arg_hint`]'s, and a literal whose declared element type is
    // already read is [`seq_slot_arg_hint`]'s. A literal is asked first, being a
    // constructor application too.
    let unlocks =
        |kb: &mut KnowledgeBase, field: Symbol, declared: &Value, a: &Rc<NodeOccurrence>| {
            let Some(walked) = ctor_field_expected(kb, ctor, field, &exp) else {
                return false;
            };
            if let Some(kind) = seq_literal_kind(kb, a) {
                let read = |kb: &KnowledgeBase, t: &Value| {
                    declared_element_type(kb, kind, Some(t))
                        .is_some_and(|e| element_is_read_by_the_checking_direction(kb, &e))
                };
                !read(kb, declared) && read(kb, &walked)
            } else if arg_is_function_value_literal(kb, a) {
                // A function value is typed at the instance the construction states, which
                // its own requirement is built at (proposal 073 §6.3): `h(f: tyOf)` expected
                // at `H[A = Int64]` gives the declared `(x: A) -> Type` its `A`. A declared
                // arrow the walk leaves as it was gains nothing from the expected type.
                type_head_is_callable(kb, &walked)
                    && (!type_head_is_callable(kb, declared)
                        || !crate::kb::term_view::views_structurally_equal(kb, declared, &walked))
            } else if arg_is_constructor_application(kb, a) {
                !type_head_names_an_entity(kb, declared) && type_head_names_an_entity(kb, &walked)
            } else {
                false
            }
        };
    // WI-20260827-1F0QP: the field a positional ARGUMENT takes is the same
    // rank-among-NOT-named rule the constructor's build will use
    // (`positional_to_named_plan`), so a MIXED `mk(f, other: 1)` asks about the field
    // `f` will actually land in. Indexing `fields` by slot asked about the wrong
    // declaration whenever a named argument came earlier in the field order.
    let named_syms: SmallVec<[Symbol; 2]> = named_args.iter().map(|(s, _)| *s).collect();
    let decl_syms: SmallVec<[Symbol; 4]> = fields.iter().map(|(s, _)| *s).collect();
    let pos_fields = match KnowledgeBase::rank_positional_among_unnamed(
        &decl_syms,
        |fs| named_syms.contains(&fs),
        pos_args.len(),
    ) {
        PositionalPlan::Assign(f) => Some(f),
        // Over-arity is refused elsewhere; `Skip` cannot arise (this is the explicit
        // field list). Either way there is no ranking to apply — fall back to the slot.
        _ => None,
    };
    for (i, a) in pos_args.iter().enumerate() {
        if reads_a_field_hint(kb, a) {
            let field = match &pos_fields {
                Some(pf) => fields.iter().find(|(fs, _)| *fs == pf[i]).cloned(),
                None => fields.get(i).cloned(),
            };
            if let Some((fs, decl)) = field {
                if unlocks(kb, fs, &decl, a) {
                    return true;
                }
            }
        }
    }
    for (fname, a) in named_args.iter() {
        if !reads_a_field_hint(kb, a) {
            continue;
        }
        let Some((_, decl)) = fields.iter().find(|(s, _)| s == fname).cloned() else {
            continue;
        };
        if unlocks(kb, *fname, &decl, a) {
            return true;
        }
    }
    false
}

/// What a construction or a tuple literal is written with, in the forms an operation body and
/// a rule body write one: its constructor, `None` for a tuple literal, which declares no
/// fields, and its arguments.
#[allow(clippy::type_complexity)]
pub(super) fn construction_parts<'a>(
    kb: &KnowledgeBase,
    arg: &'a Rc<NodeOccurrence>,
) -> Option<(Option<Symbol>, &'a [Rc<NodeOccurrence>], &'a [(Symbol, Rc<NodeOccurrence>)])> {
    match arg.as_expr()? {
        Expr::TupleLit { positional, named } => Some((None, positional, named)),
        Expr::Constructor { name, pos_args, named_args, .. } => {
            Some(((!arg_is_tuple_literal(kb, arg)).then_some(*name), pos_args, named_args))
        }
        Expr::Apply { functor, pos_args, named_args, .. }
            if kb.entity_field_types(*functor).is_some() =>
        {
            Some((Some(*functor), pos_args, named_args))
        }
        _ => None,
    }
}

/// The type of the component `label` of the tuple type `tuple`.
pub(super) fn tuple_component_type(kb: &KnowledgeBase, tuple: &Value, label: &str) -> Option<Value> {
    named_tuple_fields(kb, tuple)
        .into_iter()
        .find(|(s, _)| kb.local_name_of(*s) == label)
        .map(|(_, t)| t)
}

/// WI-20261020-JV9J6 — does a slot of type `at` give an ARROW to a function value written in
/// `arg`, at any depth: in a field of a construction, a component of a tuple, an element of a
/// literal, or a construction in one of these?
///
/// The gate asked it one construction deep, so `apply(h(f: lambda (x) -> tyOf(x)))` was typed at
/// the `H[A = Int64]` it stands at, and the same `h(…)` one construction further in at nothing:
/// over `applyB(b: Box[V = H[A = Int64]])` the lambda's binder in `applyB(box(h(f: lambda (x) ->
/// …)))` was a type nothing said, so a call in it of an operation that requires a spec at that
/// type was refused "expected a type for 'B', got unconstrained", `tyOf(x)` answered `?` for the
/// `Int64` the slot says (077 S3b reads a type nothing says so), and `applyB(box(h(f: tyOf)))`
/// loaded and died at the call (MEASURED).
///
/// A BRANCH IS NOT ASKED: `apply(if c then h(f: lambda …) else …)` is typed as before. A
/// construction given an expectation answers the type its fields built; an `if` or a `match`
/// answers the expectation itself, so a parameter's type still holding the callee's variables
/// would stand for what the branches are.
fn slot_types_a_function_value_in(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    at: &Value,
) -> bool {
    if arg_is_function_value_literal(kb, arg) {
        return type_head_is_callable(kb, at);
    }
    if !arg_holds_function_value(kb, arg) {
        return false;
    }
    held_at_slots(kb, arg, Some(at)).iter().any(|held| {
        let at = held.at.as_ref();
        at.is_some_and(|at| slot_types_a_function_value_in(kb, &held.value, at))
    })
}

/// A value that a construction, a tuple or a literal holds, and the type of the slot it is held at.
struct HeldAt {
    /// Its place among what holds it, positional before named.
    index: usize,
    value: Rc<NodeOccurrence>,
    /// As the construction's field declares it: `None` for a component or an element.
    declared: Option<Value>,
    /// At the instance the whole stands at, where that says one.
    at: Option<Value>,
}

/// What `arg` holds where it stands at a slot of type `at`: the fields of a construction, the
/// components of a tuple, the elements of a literal. Empty for anything else.
fn held_at_slots(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    at: Option<&Value>,
) -> Vec<HeldAt> {
    // A `[…]` / `{…}` declares no element fields; a `cons` / `nil` spine declares `head` and
    // `tail`, and is read below as the construction it is.
    let elements: Option<&[Rc<NodeOccurrence>]> = match arg.as_expr() {
        Some(Expr::ListLit(es) | Expr::SetLit(es)) => Some(es),
        Some(
            Expr::Constructor { name, pos_args, .. }
            | Expr::Apply {
                functor: name,
                pos_args,
                ..
            },
        ) if SeqLiteral::of_constructor(kb, *name).is_some() => Some(pos_args),
        _ => None,
    };
    if let Some(elements) = elements {
        let element = seq_literal_kind(kb, arg).and_then(|k| declared_element_type(kb, k, at));
        return elements
            .iter()
            .enumerate()
            .map(|(index, e)| HeldAt {
                index,
                value: Rc::clone(e),
                declared: None,
                at: element.clone(),
            })
            .collect();
    }
    let Some((ctor, pos_args, named_args)) = construction_parts(kb, arg) else {
        return Vec::new();
    };
    let Some(ctor) = ctor else {
        let labelled = pos_args
            .iter()
            .enumerate()
            .map(|(i, a)| (positional_label(i), a))
            .chain(
                named_args
                    .iter()
                    .map(|(l, a)| (kb.local_name_of(*l).to_string(), a)),
            );
        let labelled: Vec<_> = labelled.collect();
        return labelled
            .into_iter()
            .enumerate()
            .map(|(index, (label, a))| HeldAt {
                index,
                value: Rc::clone(a),
                declared: None,
                at: at.and_then(|at| tuple_component_type(kb, at, &label)),
            })
            .collect();
    };
    let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
        return Vec::new();
    };
    let at = at.cloned();
    let pos_fields = positional_param_indices(kb, &fields, pos_args.len(), named_args);
    let positional = pos_args
        .iter()
        .zip(pos_fields)
        .map(|(a, field)| Some((a, fields.get(field?)?)));
    let named = named_args
        .iter()
        .map(|(label, a)| Some((a, fields.iter().find(|(f, _)| f == label)?)));
    let slots = positional.chain(named).enumerate();
    slots
        .filter_map(|(index, slot)| {
            let (a, (field, declared)) = slot?;
            Some(HeldAt {
                index,
                value: Rc::clone(a),
                declared: Some(declared.clone()),
                at: ctor_field_expected(kb, ctor, *field, &at),
            })
        })
        .collect()
}

/// What the call `call` is given, each argument at the type its parameter has where the call's
/// result is a value of type `at`: at a `Bk[E = Option[T = String]]`, the `a: A` of `same[A](a: A)
/// -> A` is one. Empty where the result says nothing of the parameters.
fn given_for_result(kb: &mut KnowledgeBase, call: &Rc<NodeOccurrence>, at: &Value) -> Vec<HeldAt> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = call.as_expr()
    else {
        return Vec::new();
    };
    let Some(op) = lookup_operation_info_full(kb, *functor) else {
        return Vec::new();
    };
    let mut fixed = Substitution::new();
    if !unify_types(kb, &mut fixed, &op.return_type, at) || fixed.is_empty() {
        return Vec::new();
    }
    arguments_at_their_parameters(kb, &op.params, pos_args, named_args)
        .into_iter()
        .map(|(index, argument, (_, declared))| HeldAt {
            index,
            value: Rc::clone(argument),
            declared: Some(declared.clone()),
            at: Some(resolve_type_deep_value(kb, &fixed, declared)),
        })
        .collect()
}

/// [`held_at_slots`], and what a call is given ([`given_for_result`]): the slots that the type `at`
/// of the slot `node` fills says the types of.
fn slots_within(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    at: Option<&Value>,
) -> Vec<HeldAt> {
    let held = held_at_slots(kb, node, at);
    match at {
        Some(at) if held.is_empty() => given_for_result(kb, node, at),
        _ => held,
    }
}

/// WI-20261227-0H77H — `slot`, the type of the slot that the construction, literal or call `arg`
/// fills, where it says that a value `arg` holds, at any depth, is the payload of its `Option`
/// field: `opt(1)` in `bx(v: opt(1))`, over `bx(v: Option[T = E])`, at a `Bx[E = Option[T =
/// String]]`. Read by its fields alone, that construction was a `Bx[E = String]`, refused where it
/// stands (MEASURED). `None` for any other: a construction handed a type it does not need is read by it
/// in ways its fields decide ([`ctor_arg_unlocks_a_field_hint`]).
pub(super) fn option_payload_hint(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    slot: &Value,
) -> Option<Value> {
    let slot = option_payload_slot(kb, arg, slot)?;
    Some(unfixed_as_not_known(kb, slot))
}

/// `ty` with WHAT NOTHING HAS FIXED YET SAID AS NOT KNOWN (`?_`), and not as the variable it is: that
/// is the callee's, for the argument to fix. Over `phf[A, B](x: Ph[E = A, G = B])` and a `G` that no
/// field mentions, `phf(ph(v: opt(1)))` came out at the callee's own `B`, which then fixed nothing:
/// refused "expected a type for 'B', got unconstrained", where a `ph(…)` handed no hint loads
/// (MEASURED).
///
/// A FUNCTION'S TYPE IS LEFT AS IT IS: a lambda takes its parameter's type from it, and one not known
/// passes for one the lambda gives. Over `he[A, B](x: Tw[E = A, G = (x: B) -> B])`, `he(tw(v: opt(1),
/// g: lambda z -> z))` loaded, where nothing says what `B` is, and the `+` of `lambda z -> z + 1` was
/// refused; and both at a `G = Function[A = B, B = B]` (MEASURED).
fn unfixed_as_not_known(kb: &mut KnowledgeBase, ty: Value) -> Value {
    rewrite_type_leaves(kb, &ty, &|kb, leaf| match type_head(kb, leaf) {
        TypeHead::FlexVar(_) => Some(fresh_type_var(kb)),
        TypeHead::PolyType => Some(leaf.clone()),
        _ => type_head_is_callable(kb, leaf).then(|| leaf.clone()),
    })
    .unwrap_or(ty)
}

/// [`option_payload_hint`], with the variables nothing has fixed as they are.
fn option_payload_slot(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    slot: &Value,
) -> Option<Value> {
    // Few slots do, and the walk is made for those.
    if !is_applied_over_an_option(kb, slot) {
        return None;
    }
    // What is given without its `some(…)` stands at what the option holds.
    let written_option = crate::kb::load::is_written_option(kb, &Value::Node(Rc::clone(arg)));
    let slot = match is_option_type(kb, slot) && !written_option {
        true => extract_type_param(kb, slot, "T")?,
        false => slot.clone(),
    };
    let says = slots_within(kb, arg, Some(&slot)).into_iter().any(|held| {
        let Some(at) = held.at else { return false };
        let fixed_here = held.declared.as_ref().is_some_and(|declared| {
            is_option_type(kb, declared) && !holds_options_of_options(kb, declared)
        });
        fixed_here && holds_options_of_options(kb, &at)
            || option_payload_slot(kb, &held.value, &at).is_some()
    });
    says.then_some(slot)
}

/// [`option_payload_slot`] for each argument, component or element of `node`, with its place,
/// positional before named. `node` is typed where a value of type `expected` stands, and each is
/// asked at the type its slot has there, or as a construction's field is declared where that says
/// nothing.
pub(super) fn option_payload_slots(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    expected: Option<&Value>,
) -> Vec<(usize, Value)> {
    // Asked of every application, and few have such a slot.
    let expected = expected.filter(|at| is_applied_over_an_option(kb, at));
    let declares_one = || {
        let ctor = construction_parts(kb, node).and_then(|(ctor, ..)| ctor)?;
        let fields = kb.entity_field_types(ctor)?;
        fields
            .iter()
            .find(|(_, ty)| is_applied_over_an_option(kb, ty))
            .map(drop)
    };
    if expected.is_none() && declares_one().is_none() {
        return Vec::new();
    }
    slots_within(kb, node, expected)
        .into_iter()
        .filter_map(|held| {
            let slot = held.at.or(held.declared)?;
            Some((held.index, option_payload_slot(kb, &held.value, &slot)?))
        })
        .collect()
}

/// The slot of a payload an argument holds ([`option_payload_slots`]), put in the argument's hint.
/// WHAT THE CALL'S OTHER ARGUMENTS FIXED IS IN THAT HINT AND STAYS: `h(3, tw(v: some(opt(1)), g:
/// lambda z -> z + 1))` over `h[A, B](y: B, x: Tw[E = A, G = (B) -> B])` was refused at the `+`,
/// `z` having lost the `Int64` that `3` says (MEASURED).
pub(super) fn put_payload_slot(kb: &mut KnowledgeBase, hint: &mut Option<Value>, slot: Value) {
    let both = hint.as_ref().and_then(|hint| {
        // What either says as not known, the other may say.
        let hint = open_literal_type_vars(kb, hint);
        let slot = open_literal_type_vars(kb, &slot);
        let mut said = Substitution::new();
        unify_types(kb, &mut said, &hint, &slot).then(|| resolve_type_deep_value(kb, &said, &slot))
    });
    *hint = Some(unfixed_as_not_known(kb, both.unwrap_or(slot)));
}

/// [`option_payload_slots`], each put in its argument's hint ([`put_payload_slot`]).
pub(super) fn put_option_payload_hints(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    expected: Option<&Value>,
    pos_hints: &mut [Option<Value>],
    named_hints: &mut [Option<Value>],
) {
    for (index, slot) in option_payload_slots(kb, node, expected) {
        let hint = match index.checked_sub(pos_hints.len()) {
            None => &mut pos_hints[index],
            Some(named) => &mut named_hints[named],
        };
        put_payload_slot(kb, hint, slot);
    }
}

/// WI-20261020-JV9J6 — [`ctor_arg_unlocks_a_field_hint`] for the function values written
/// further in: does the slot's type `pt` give one of them, through a field of the construction
/// or a component of the tuple `arg`, an arrow that the field's declared type does not? A field
/// whose declared type `pt` leaves as it was gains nothing from it.
///
/// A literal is not asked, nor the `cons` / `nil` spine it is lowered to: its expectation
/// declares its element type, and [`seq_slot_arg_hint`] says where a slot may.
///
/// CENSUS (MEASURED 2026-12-27, the gate before and after side by side): no stdlib site newly
/// receives a hint and none loses one.
fn instance_types_a_function_value_in(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    pt: &Value,
) -> bool {
    if seq_literal_kind(kb, arg).is_some()
        || arg_is_function_value_literal(kb, arg)
        || !arg_holds_function_value(kb, arg)
    {
        return false;
    }
    let Some((ctor, pos_args, named_args)) = construction_parts(kb, arg) else {
        return false;
    };
    let Some(ctor) = ctor else {
        return slot_types_a_function_value_in(kb, arg, pt);
    };
    let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
        return false;
    };
    let pt = Some(pt.clone());
    let pos_fields = positional_param_indices(kb, &fields, pos_args.len(), named_args);
    pos_args
        .iter()
        .zip(pos_fields)
        .filter_map(|(a, slot)| Some((fields.get(slot?)?, a)))
        .chain(
            named_args
                .iter()
                .filter_map(|(label, a)| Some((fields.iter().find(|(f, _)| f == label)?, a))),
        )
        .any(|((field, declared), a)| {
            arg_holds_function_value(kb, a)
                && ctor_field_expected(kb, ctor, *field, &pt).is_some_and(|walked| {
                    !crate::kb::term_view::views_structurally_equal(kb, declared, &walked)
                        && slot_types_a_function_value_in(kb, a, &walked)
                })
        })
}

/// WI-20261020-JV9J6 — a slot whose type AT THE INSTANCE the construction round it is expected
/// at is `slot`, given `arg`, which holds a function value. The value itself takes the slot's
/// arrow as its hint, ahead of the declared one ([`arrow_field_expected_from_ctor`]'s reading,
/// WI-20260911-VNQTR); a construction, a tuple or a literal takes the slot on its visit's
/// environment ([`Env::typed_at`]), returned here, and keeps the expectation it had.
///
/// NOT AS ITS EXPECTATION. Pushed so, the instance declared the element type of a literal under
/// it, also one it reached through a `some(…)` or a `box(…)`: over `entity ls(g: List[T = (z:
/// Cell[V = Int64]) -> Int64 @ {E}])`, `let b: Lst[E = {Modify[q]}] = ls(g: [lambda (z) -> 2])`
/// loaded, where the same function at a field `g: (z: …) -> Int64 @ {E}` is refused — the
/// arguments say what `E` is (MEASURED, the first two cuts).
pub(super) fn function_value_typed_at(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    slot: Option<Value>,
    hint: &mut Option<Value>,
) -> Option<Value> {
    let slot = slot?;
    if !arg_is_function_value_literal(kb, arg) {
        return Some(slot);
    }
    if type_head_is_callable(kb, &slot) {
        *hint = Some(slot);
    }
    None
}

/// WI-20261020-JV9J6 — the hints a construction written in a RULE BODY gives the function
/// values in its fields, as an operation body's gives them: each at the field's type at
/// `instance`, else as the field is declared. A call written there is typed as an operation
/// body's is (068 §3), and a clause accepts no bracket on a constructor, so nothing else could
/// state the instance: `apply(h(f: lambda (x) -> tyOf(x)))` over `apply(v: H[A = Int64])` was
/// refused, its `tyOf(x)` "unconstrained", and `apply(h(f: tyOf))` for want of an arrow
/// (MEASURED). Only those fields: any other is a term the clause matches, and is typed as it was.
///
/// Answers what the visit of each field takes on its environment ([`function_value_typed_at`]),
/// positional then named.
#[allow(clippy::type_complexity)]
pub(super) fn function_value_field_hints(
    kb: &mut KnowledgeBase,
    ctor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    instance: &Option<Value>,
    pos_hints: &mut [Option<Value>],
    named_hints: &mut [Option<Value>],
) -> (Vec<Option<Value>>, Vec<Option<Value>>) {
    let mut pos_at = vec![None; pos_args.len()];
    let mut named_at = vec![None; named_args.len()];
    if !pos_args
        .iter()
        .chain(named_args.iter().map(|(_, a)| a))
        .any(|a| arg_holds_function_value(kb, a))
    {
        return (pos_at, named_at);
    }
    let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
        return (pos_at, named_at);
    };
    let mut typed = |kb: &mut KnowledgeBase,
                     (field, declared): &(Symbol, Value),
                     a: &Rc<NodeOccurrence>,
                     hint: &mut Option<Value>| {
        if !arg_holds_function_value(kb, a) {
            return None;
        }
        if hint.is_none() {
            *hint = if seq_literal_kind(kb, a).is_some() {
                seq_slot_arg_hint(kb, a, Some(declared), SlotOwner::Construction(ctor))
            } else {
                slot_types_a_function_value_in(kb, a, declared).then(|| declared.clone())
            };
        }
        let slot = ctor_field_expected(kb, ctor, *field, instance);
        function_value_typed_at(kb, a, slot, hint)
    };
    let pos_fields = positional_param_indices(kb, &fields, pos_args.len(), named_args);
    for (i, (a, slot)) in pos_args.iter().zip(pos_fields).enumerate() {
        if let Some(field) = slot.and_then(|f| fields.get(f)) {
            pos_at[i] = typed(kb, field, a, &mut pos_hints[i]);
        }
    }
    for (i, (label, a)) in named_args.iter().enumerate() {
        if let Some(field) = fields.iter().find(|(f, _)| f == label) {
            named_at[i] = typed(kb, field, a, &mut named_hints[i]);
        }
    }
    (pos_at, named_at)
}

/// Aggregate sibling errors into one `TypeError`. Flattens nested
/// `Multiple` so the result has a single-level error vec. Single-
/// error fast-path avoids the Vec allocation when one ill-typed
/// sibling is the typical case.
pub(super) fn aggregate_errors(errors: Vec<TypeError>) -> TypeError {
    if errors.len() == 1 && !matches!(errors[0], TypeError::Multiple { .. }) {
        return errors.into_iter().next().unwrap();
    }
    let flat: Vec<TypeError> = errors.into_iter().flat_map(TypeError::flatten).collect();
    if flat.len() == 1 {
        flat.into_iter().next().unwrap()
    } else {
        TypeError::Multiple { errors: flat }
    }
}

/// Aggregate any `Err` entries in `results` into a single `TypeError`.
/// Returns `Ok(())` when every result is `Ok` — callers then proceed
/// to use the sub-results with the invariant that they're all `Ok`.
pub(super) fn collect_arg_errors<'a>(
    results: impl IntoIterator<Item = &'a Result<TypeResult, TypeError>>,
) -> Result<(), TypeError> {
    let errors: Vec<TypeError> = results
        .into_iter()
        .filter_map(|r| r.as_ref().err().cloned())
        .collect();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(aggregate_errors(errors))
    }
}
