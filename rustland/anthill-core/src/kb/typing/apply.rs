//! `check_apply_iter` — typing an application — and the rewrite records it leaves.

use super::*;

/// One argument of an application of a function value against the component it meets
/// (Path 2 of [`check_apply_iter`]): a callable written there re-expressed at the slot
/// ([`callable_written_at_slot`], rule 6), the callback's row read as the slot reads it
/// ([`callback_at_slot`]) — both before the validation, whose relation binds a row variable too —
/// then the check ([`validate_arg_against_param`]) and, on `Ok` or a wrap, the unify that binds the
/// function type's own holes.
///
/// WI-20260904-50B2K — THE UNIFY BINDS THE ARROW'S OWN HOLES from the argument, exactly as Path 1's
/// argument loop does. The boolean is DISCARDED for the reason that site states: unify is EQUALITY
/// while the check is SUBTYPING plus three conversions, so a unify-false must not reject. What it
/// is FOR is the slot's variables — an un-annotated `lambda q -> q` has type `?v -> ?v`, and with
/// nothing binding `?v` the call `g(x)` returned `?v`. On `WrapSome` the argument is the
/// UN-COERCED value, and unifying it against the `Option[…]` slot could only fail and leave the
/// slot's `T` free exactly where the coercion has just determined it: it meets the option's
/// payload instead, as its wrapped twin does ([`some_coerced_slot`]), and so does the callback
/// reading above the check — `app(lambda (z) -> put(q, 5))` over `app`'s `o: Option[T = (k:
/// Cell[V = Int64]) -> Int64 @ {?}]` was refused for an undeclared `?_`, where `app(some(…))`
/// named `Modify[q]` (MEASURED).
#[allow(clippy::too_many_arguments)]
fn check_function_value_argument(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &mut Substitution,
    solving: Option<&mut WalkSolutions>,
    fn_sym: Symbol,
    slot: Symbol,
    slot_ty: &Value,
    arg_result: &TypeResult,
    span: Option<Span>,
) -> ArgValidation {
    // Taken ahead of the rule-6 step, whose unify binds this argument's variables too — and
    // only where a walk is told of them.
    let before = solving.is_some().then(|| subst.clone());
    let coerced = some_coerced_slot(kb, subst, slot_ty, &arg_result.ty);
    let meets = coerced.as_ref().unwrap_or(slot_ty);
    let own_ty = match callable_written_at_slot(kb, subst, arg_result, meets) {
        WrittenAtSlot::At(ty) => ty,
        WrittenAtSlot::Waits | WrittenAtSlot::NotWritten => arg_result.ty.clone(),
    };
    let at_slot = callback_at_slot(kb, env, subst, slot, meets, &own_ty);
    let verdict = validate_arg_against_param(
        kb,
        subst,
        &own_ty,
        slot_ty,
        span,
        TypeErrorContext::OperationArgument {
            op_name: fn_sym,
            param: slot,
        },
        Some(&arg_result.node),
    );
    let unifies = match verdict {
        ArgValidation::Ok => true,
        ArgValidation::WrapSome { .. } => coerced.is_some(),
        ArgValidation::Fail(_) => false,
    };
    if unifies {
        let refused_from = subst.occurs_refusals.len();
        let unified = unify_types(kb, subst, at_slot.as_ref().unwrap_or(&own_ty), meets);
        if let Err(err) = refuse_no_finite_type(kb, subst, unified, refused_from, fn_sym, slot, span) {
            return ArgValidation::Fail(err);
        }
        // WI-20260904-50B2K part (c) — REPORT FROM PATH 2 TOO: `let g = lambda x -> x  g(2)`
        // calls an ENV-BOUND ARROW, which is this path, and the walk learns the binder's use here.
        if let Some(before) = &before {
            let site = ShapeSite { fn_sym, param: None, span };
            if let Err(err) = report_walk_solutions(kb, solving, before, subst, unified, site) {
                return ArgValidation::Fail(err);
            }
        }
    }
    verdict
}

/// Type one call ([`check_apply_call`], whose parameters say what each is), and settle what the
/// spec operation's own row refused against whether a pin replaced it ([`SpecRowVerdict`],
/// WI-20260825-SKWTH).
pub(super) fn check_apply_iter(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
    span: Option<Span>,
    expected: Option<Value>,
    pos: NodePos,
    solving: Option<&mut WalkSolutions>,
    call_openings: &PathOpenings,
) -> Result<TypeResult, TypeError> {
    let mut spec_row = SpecRowVerdict::new(spec_op_parent_sort(kb, fn_sym).is_some());
    let result = check_apply_call(
        kb,
        env,
        flow,
        occ,
        fn_sym,
        pos_args,
        named_args,
        pos_results,
        named_results,
        span,
        expected,
        pos,
        solving,
        call_openings,
        &mut spec_row,
    );
    spec_row.settle(env, result)
}

fn check_apply_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    // WI-067 (proposal 048 §"Typer delta"): the local-interpretation Γ at the
    // call site, used to constructively refute a guarded effect's guard. Kept
    // distinct from `env` (a `TypingEnv`, types only) so the discharge reads the
    // logical fact channel the `if`/`match`/proof narrowing populates (050).
    flow: &FlowEnv,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
    span: Option<Span>,
    expected: Option<Value>,
    // WI-1104: WHERE this call is written ([`NodePos`]) — the GOAL-vs-VALUE distinction
    // the functional-relation arity + 1 is scoped by. It rides the work-stack frame, not
    // `env`: see [`NodePos`] for why a per-rule env flag separates nothing.
    pos: NodePos,
    // WI-20260904-50B2K part (c): the walk's inference state — where this call's solutions
    // are REPORTED (so a frame that minted a type BEFORE the call ran can read what the
    // call decided) and where an abstract dispatch on a lambda binder is DEFERRED.
    // `None` from the caller that is not on a written body's walk —
    // `build_relation_projection` types a SYNTHESIZED projection shape, so nothing
    // downstream would read what it solved.
    mut solving: Option<&mut WalkSolutions>,
    // This call's own record of what its readings opened ([`PathOpenings`]): a parameter's
    // path off an argument that is no path is one unknown for the hint, the parameter, the
    // return and the effects — the hint read it where the call was visited.
    call_openings: &PathOpenings,
    // WI-20260825-SKWTH: what the spec operation's own row refuses, held for the wrapper.
    spec_row: &mut SpecRowVerdict,
) -> Result<TypeResult, TypeError> {
    // Surface any sub-expression failure before continuing. Aggregate
    // sibling errors so a multi-arg call reports every ill-typed arg
    // in a single diagnostic rather than the first.
    collect_arg_errors(pos_results.iter().chain(named_results.iter()))?;

    // Proposal 074 §2 — `Dictionary.instance[S]()` is a built-in: its bracket is read by its
    // own rule (the positional entry binds `S`, a key names a provider), and the dictionary is
    // built here, at load. Above the bracket's ordinary reading, which would bind the key.
    if is_dictionary_instance_op(kb, fn_sym) {
        return dictionary_instance_call(
            kb,
            env,
            occ,
            pos_args,
            named_args,
            span,
            expected.as_ref(),
        );
    }

    // WI-839: only an OPERATION has a type-parameter list a call-site bracket could
    // bind, and `seed_op_type_args` — the one place a bracket is honoured — runs on
    // that path alone. So refuse the bracket for every other callee class HERE, ABOVE
    // the early returns rather than at each of them: this function returns early for a
    // constructor symbol, for the WI-714 applied rule citation, and further down for a
    // function VALUE, and MEASURED, guarding only the function-value path left an
    // applied rule citation (`p[Bogus = Int64](1)`, `p[Int64, Int64, Int64](1)`)
    // loading clean — the same silent drop one classification step over. The classes
    // are disjoint (`kind_of` gives a symbol ONE kind), so "not an operation" is
    // exactly "will not reach Path 1". The occurrence read comes first so a call
    // without a bracket — every call in practice — pays only a match, not a lookup.
    // 060.1 §2: a citation of a relation that declares type parameters has a list its
    // bracket binds ([`seed_rule_citation_bracket`]), in functional code, where the
    // citation arm below takes it.
    if call_type_args_of(occ).is_some()
        && lookup_operation_info_full(kb, fn_sym).is_none()
        && !(!env.in_rule_body() && kb.cites_a_relation(fn_sym) && relation_declares_type_params(kb, fn_sym))
    {
        return Err(TypeError::TypeArgsOnNonOperation {
            span,
            callee: fn_sym,
        });
    }

    // Materializer fallback: bare-functor constructor invocations land
    // in `Apply`; route them through the constructor checker so
    // type-param inference still fires.
    //
    // WI-1056 — the question is [`KnowledgeBase::is_entity_constructor`]'s, not
    // [`KnowledgeBase::is_constructor_symbol`]'s, and the difference is exactly this
    // arm's population. `is_constructor_symbol` answers "is a CONSTRUCTOR OF some
    // enclosing sort", which WI-926 deliberately made FALSE for an eponymous `sort E {
    // entity E(…) }` (it is not a constructor OF anything — it IS the sort) and which
    // was never true for a free-standing `entity E(…)`. `is_entity_constructor` is the
    // one owner of "does an APPLICATION of this functor construct an entity value", and
    // this site is applied position — the exact reading its doc reserves for callers
    // like this one.
    //
    // THE OTHER PRODUCER already answers it that way and this one is its twin, which is
    // why the two must not diverge: the loader's `ApplyOrConstructor` drain builds an
    // `Expr::Constructor` off `is_entity_constructor`, so every expression the LOADER
    // walks (an operation body) never reaches here at all. A RULE BODY does not take
    // that drain — `build_body_atom_occurrence` hands an entity-headed atom to
    // `materialize_from_handle`, which builds a structural `Expr::Apply` for EVERY
    // domain `Term::Fn` — so this gate is the only thing that classifies it, and with
    // the narrow predicate a sort-nested `Q(a: 1)` typed while the eponymous `P(a: 1)`
    // beside it died as `UnknownApplyFunctor`.
    //
    // MEASURED, not predicted (WI-1043's widening is what made a rule body ask): `?p =
    // P(a: 1)` on `sort P { entity P(a: Int64) }` reported "unknown apply functor: P"
    // where the same construction in an OPERATION body loads clean, and the corpus
    // carried two — `Vec3(x: …)` inside an `=` goal at
    // `examples/webots-modelling/lf1/safety_common.anthill:236` (eponymous, from
    // `stdlib/anthill/geometry.anthill`) and `Pose(position: …)` at `safety_gps.anthill:154`
    // (free-standing). Both are programs that load and run today.
    if kb.is_entity_constructor(fn_sym) {
        return check_constructor_iter(
            kb,
            env,
            flow,
            fn_sym,
            pos_args,
            named_args,
            pos_results,
            named_results,
            span,
            expected,
            occ,
            solving,
        );
    }

    // WI-759 — a desugared `field_access(receiver, "field")` used to need TWO early returns
    // HERE (`field_access_projection_type` re-deriving the field's type, and
    // `field_access_owning_ctor` re-checking WI-369 `internal` visibility), both keyed on
    // `field_access`'s own identity, because the reflect signature it was checked against
    // contradicted the node in all three positions: the receiver is an entity or named tuple
    // and `Term` is not a top type; the selector is a `String` constant, not a `Symbol`; the
    // result is the FIELD's type, not `Term`. It now takes ORDINARY op typing below, because
    // the signature no longer contradicts it — `field_access[R, Name](object: R, field:
    // String) -> FieldOf[T = R, Name = Name]` states the projection, and `FieldOf` reduces
    // at the same return-type normalization boundary `Concat` / `Without` reduce at. So the
    // rewrite is idempotent by construction rather than by a hatch that shadowed the
    // declaration. (The WI-506 effect re-key's own idempotency is in `stable_receiver_path`,
    // unchanged.)

    // WI-732 — a synthesized `project_run(r, <spec>)` PROJECTION call (the distribute-dot
    // `r.(f1, f2)`) used to need an early return HERE too, re-deriving its projected schema so
    // a re-visit would not widen to `project_run`'s nominal `-> Relation[T = r.T]`. It was the
    // LAST typer hatch keyed on a domain operation's identity (`fn_sym != project_run`), and
    // it existed only because the declared return named the UNPROJECTED schema. The signature
    // now states the projection — `project_run[Keep](r, spec) -> Relation[T = Project[T = r.T,
    // Keep = Keep], E = r.E]` — and `Project` reduces at the same return-type normalization
    // boundary `Concat` / `Without` / `FieldOf` reduce at, so the forward synthesis and a
    // later re-type are one decision procedure over one lookup ([`projection_columns`]) rather
    // than two that can drift.

    // WI-714 (proposal 052) — the APPLIED citation position: a rule NAME applied to
    // arguments (`queens(board)`, `queryTwoParams(x: 3)`) is a `Relation[T]` value
    // with the supplied columns bound (subtracted from the free columns → narrows T).
    // A rule is never an operation, so without this it would fall through Path 1 →
    // Path 3 and die as `UnknownApplyFunctor`. Eval re-derives it from the functor
    // (its `Expr::Apply` rule arm, `cites_a_relation`), the applied peer of `check_bare_ref`'s rule arm;
    // the value is pure to construct, so the apply's effects are its arguments' —
    // running the relation carries `{Error}` through the `provides` edge, not here.
    //
    // Gated to EXPRESSION context (`!in_rule_body`): inside a rule body a rule name
    // applied to arguments is a relational SUBGOAL (reached here only via
    // `dispatch_calls_in_occ` for a dot-bearing atom), never a `Relation` VALUE — the
    // value reading belongs to functional/operation code. In rule-body context this
    // falls through, preserving the pre-WI-714 behavior there.
    if !env.in_rule_body() && kb.cites_a_relation(fn_sym) {
        let ty = relation_reference_type_applied(
            kb,
            fn_sym,
            pos_args,
            named_args,
            pos_results,
            named_results,
            span,
            occ,
            CitationSite {
                env,
                expected: expected.as_ref(),
            },
        )?;
        let mut effects: Vec<Value> = Vec::new();
        for r in pos_results.iter().chain(named_results.iter()).flatten() {
            merge_effects_into(kb, &mut effects, &r.effects);
        }
        return Ok(TypeResult {
            ty,
            env: env.clone(),
            effects,
            node: Rc::clone(occ),
        });
    }

    // WI-898 — an EQUATION-INTRODUCED functor applied, which the arm above declined
    // because it owns no clauses (an equation's live under the `eq`/`unify`
    // connective). Reaching here at all means the `@[simp]` rewriter already declined
    // the call, which IS the diagnosis — so this is a refusal that says so, rather
    // than a fall-through to `UnknownApplyFunctor`'s much vaguer "unknown functor"
    // about a name that resolved perfectly well.
    //
    // Sits AFTER the relation arm, so a name its scope also gave a predicate clause
    // takes the relational reading it has really got. Shares the `!in_rule_body`
    // gate for the reason it exists there: in a rule body the application is a term
    // in a goal, not a citation in functional code.
    if !env.in_rule_body() && kb.has_kind(fn_sym, crate::intern::SymbolKind::EquationFunctor) {
        let census = crate::kb::simp_rewrite::equation_clause_census(kb, fn_sym);
        return Err(TypeError::UnreducedEquationFunctor {
            span,
            functor: fn_sym,
            census,
        });
    }

    // WI-1056 — the same question ASKED IN A RULE BODY, where the answer is the same
    // ("this is an equation functor, not a call to type") but its consequence is not.
    // The gate above says a rule body must not report it; it did not say what happens
    // instead, and what happened was a fall-through to Path 3, refusing the node anyway
    // under a vaguer name. So the gate withheld one diagnostic and let a worse one
    // through — invisible while rule bodies went unchecked.
    //
    // MEASURED on `bool.anthill`'s `ite`, whose two `@[simp]` equations ARE its whole
    // definition ("no operation is the only correct form" — an operation would have to
    // take thunks, since the untaken branch must never evaluate). `rule clamp(?x, ?r) :-
    // ?r = ite(gte(?x, 0), ?x, 0)` reported "`ite` is a member of sort Bool, not in
    // scope as a bare name here": a misdiagnosis twice over, since the program imports
    // it and importing cannot help — the real reason is "not an operation".
    // `ordered.anthill` writes the same bare call in a rule HEAD, which this walk never
    // visits, so one expression was legal on one side of `:-` and refused on the other.
    //
    // STILL AN `Err`, and deliberately, though the rule-body policy will not report it
    // ([`dispatch_calls_in_occ`]'s exemption): failing here is what stops the ENCLOSING
    // atom's type-check, which is the pre-WI-1056 behaviour and the correct one. The
    // first cut returned `Ok` with a fresh type var instead, on the reasoning that
    // "unconstrained is the truthful answer" — and it was truthful and WRONG: with the
    // `=` goal's right-hand type unknown, `PartialEq.eq`'s carrier no longer pinned and
    // the atom was refused for AMBIGUOUS DISPATCH across all 11 `PartialEq` instances.
    // A type this typer cannot know must not be offered to a dispatch that needs it.
    //
    // NARROWER THAN ITS TWIN by one clause: an operation reading, if the symbol has one,
    // WINS. `SymbolKind` is a SET, so one name can carry both, and in a rule body such a
    // symbol reaches Path 1 today — this must not take that away.
    if env.in_rule_body()
        && kb.has_kind(fn_sym, crate::intern::SymbolKind::EquationFunctor)
        && lookup_operation_info_full(kb, fn_sym).is_none()
    {
        let census = crate::kb::simp_rewrite::equation_clause_census(kb, fn_sym);
        return Err(TypeError::UnreducedEquationFunctor {
            span,
            functor: fn_sym,
            census,
        });
    }

    // Path 1: known operation — unify args with params to instantiate type params
    if let Some(mut op) = lookup_operation_info_full(kb, fn_sym) {
        // WI-20261011-CR6GD — A CALL OF AN OPERATION DEFINED BY CLAUSES ALONE HAS NOTHING
        // TO RUN. Clauses answer a goal; this is a call, and eval enters a body, a host
        // function or a builtin. See [`clause_defined_own_operation`].
        //
        // AN OPERATION BODY'S OBLIGATION, as the two below that ask `in_rule_body` are. A
        // rule body is relational: there the same spelling is a goal the clauses answer
        // (`Box.open(b, ?x)`), or a term kept as data — matched against a head, handed to
        // a predicate that calls it (`call1(Box.full(b))`) — and both answer today.
        // Measured with the gate on the node's position alone: those two programs, and a
        // lambda in a rule body, stopped loading.
        //
        // Above everything else in this path, as the refusals below are above the
        // classification blocks: nothing here returns a typed call before them, and a
        // call that cannot run owes no other verdict. After the `@[simp]` fire, which
        // the build frame tries first — an equation that defines the operation has
        // already replaced the call, and this never sees it.
        if !env.in_rule_body() && clause_defined_own_operation(kb, fn_sym) {
            return Err(TypeError::CallOfClauseDefinedOperation {
                span,
                op: fn_sym,
                arity: op.params.len(),
            });
        }
        // WI-374 (§8.1, site-scoped): expand bare/partial parametric sort
        // applications in the callee's signature to per-call fresh-var
        // applications, so two occurrences never alias and the sort's
        // canonical vars are not touched by this call's argument unification.
        // The callee's OWN sort is expanded as any other (WI-20261001-80ZV8,
        // stage (e)): the instance this call fixes is written `Self`.
        //
        // The expansion serves INFERENCE only: the WI-385 validation below
        // keeps checking each argument against the param type AS WRITTEN
        // (`written_params`) — an expanded param whose fresh var an
        // incompatible argument failed to bind is non-ground, and the
        // validation's groundness gate would silently skip the rejection
        // (`Function[Int64, Int64]` with open `E` vs a `String -> Bool`
        // argument must still be a loud mismatch).
        // The callee's SORT, computed ONCE and via [`impl_parent_sort_of_op`] (`has_kind`, not
        // `kind_of`, which reports only a symbol's first-declared category — WI-956): read
        // below by the receiver bracket's seeding, the sort-parameter join and the placement
        // of a sibling call.
        let callee_parent_sort = impl_parent_sort_of_op(kb, fn_sym);
        let written_params = op.params.clone();
        {
            for i in 0..op.params.len() {
                if let Some(exp) = expand_sort_application(kb, &op.params[i].1) {
                    op.params[i].1 = exp;
                }
            }
            // The RETURN is deliberately NOT expanded: a bare return is an
            // ERASED relationship (§5 — variables reconstruct nothing), and
            // carrying unbound fresh vars in `resolved_ret` would un-ground
            // the ARGUMENT side of a downstream WI-385 validation (silent
            // skip where bare was a loud mismatch) and stamp dangling vars
            // into annotated-let merges.
        }
        // Proposal 069 §1.1 — IN A RULE-BODY GOAL the result column may be NAMED, `result:`
        // (kernel-language §5.4 reserves the name for it). It is set aside here, before the
        // capture can fold it, and the call is read without it; it is the goal's result
        // column, checked against the return below and written after the parameters when
        // the call is completed.
        let result_split = (pos == NodePos::RuleBodyGoal)
            .then(|| split_result_column(kb, occ, named_args, named_results))
            .flatten();
        let (occ, named_args, named_results): (
            &Rc<NodeOccurrence>,
            &[(Symbol, Rc<NodeOccurrence>)],
            &[Result<TypeResult, TypeError>],
        ) = match &result_split {
            Some(r) => (&r.occ, &r.named_args, &r.named_results),
            None => (occ, named_args, named_results),
        };
        // WI-727 (proposal 056): fold any leftover named arguments into the `...args: R`
        // capture record, so everything below is the ORDINARY path — `args` matches the
        // capture parameter, `R` is inferred from the record's type, and the `Without`
        // reduction narrows the return schema. All three views are rewritten together (the
        // node's labels, the argument list, the typed results) so the node reorder for eval
        // stays consistent. `None` (no capture parameter, or an already-normalized call)
        // keeps the original borrows — the zero-cost common path.
        // WI-1100: the shape of the call AS WRITTEN, read before the rewrite below can
        // append its own argument. `capture_param` is the `...args` slot no caller names
        // and the rewrite fills; `source_args` is what the AUTHOR wrote. An arity
        // diagnostic must count in the source's currency: with the rewritten list,
        // `cap()` on `cap(x: Int64, ...rest: R)` reported "got 1 argument" about a call
        // with no arguments in it, against an "expected 2" the author can never write.
        let capture_param = kb.op_capture_param(fn_sym);
        let source_args = pos_args.len()
            + match capture_param {
                // The >99% path: no capture slot, so every label is the author's.
                None => named_args.len(),
                Some(c) => named_args
                    .iter()
                    .filter(|(label, _)| !same_label(kb, c, *label))
                    .count(),
            };
        let capture_rewrite = normalize_variadic_capture(
            kb,
            env,
            fn_sym,
            capture_param,
            &op.params,
            occ,
            pos_args,
            named_args,
            named_results,
        )?;
        let (occ, named_args, named_results): (
            &Rc<NodeOccurrence>,
            &[(Symbol, Rc<NodeOccurrence>)],
            &[Result<TypeResult, TypeError>],
        ) = match &capture_rewrite {
            Some(cr) => (&cr.occ, &cr.named_args, &cr.named_results),
            None => (occ, named_args, named_results),
        };
        let mut subst = Substitution::new();
        // Proposal 074 stage 8: the enclosing operation's own higher-kinded parameters are its
        // skolems at the call, as its other type parameters are in the types the call reads.
        // A constructor application is keyed by its parameter and reaches it through the
        // parameter's variable, which no rigidified type rewrites, so the call is handed the
        // binding: `lift2(x)` in `outer[G[T]]` meets `G[T = Int64]` at `outer`'s `G`. MEASURED
        // before: the two variables met free, and the call was refused, "expected a type for
        // 'F', got unconstrained". The enclosing SORT's are too, for a callee of another sort
        // (`lift2(x)` in `sort UseM[G[T]]`); a call of the sort's own operation is placed at its
        // instance by its own rules (`call_at_own_instance`, `sibling_at_another_instance`).
        let own_sort_call = callee_parent_sort.is_some_and(|c| {
            env.enclosing_sort().is_some_and(|e| same_sort_canonical(kb, c, e))
        });
        let seeded = if own_sort_call {
            &env.param_rigids()[env.sort_rigid_len..]
        } else {
            env.param_rigids()
        };
        for (vid, rigid) in seeded {
            if kb
                .type_param_of_canonical_var(*vid)
                .is_some_and(|p| is_higher_kinded_param(kb, p))
            {
                subst.bind_term(kb, *vid, *rigid);
            }
        }
        // WI-269 Phase D: explicit call-site `op[bindings]` bindings
        // seed the substitution first. Returns `NoSuchTypeParam` on
        // an unknown binding name.
        // WI-841: and returns what the bracket SELECTED (058 §4.2) — read below by
        // both dispatch routes, the spec-op one (`dispatch_spec_op_cached`) and the
        // Direct-call dictionary build (`build_concrete_dispatch_dict`).
        let selections = seed_op_type_args(kb, &mut subst, env, &op, occ, fn_sym, span)?;
        // WI-20260929-0RP29: the operation's type parameters the bracket wrote — a dispatched
        // override's own parameter aligned with one takes it ([`override_at_call`]).
        let bracket_params: SmallVec<[VarId; 2]> = op
            .type_params
            .iter()
            .filter_map(|(_, v)| match v {
                Var::Global(vid) if subst.resolve_as_value(*vid).is_some() => Some(*vid),
                _ => None,
            })
            .collect();
        // WI-20260911-RS2G4 (058 rule 1, the SORT half of the BINDING) — and the
        // receiver bracket, which writes the SAME channel. See
        // [`seed_receiver_type_args`] for why it is here and not at the W6JH0 result arm
        // below: form (3) has to read as the callee bracket, including its diagnostics.
        seed_receiver_type_args(kb, &mut subst, env, occ, callee_parent_sort, fn_sym, span)?;
        // WI-20261001-80ZV8 (proposal 070 §3, stage c) — NO SAME-SORT FILL HERE. A sibling
        // call inside a member used to have the callee's sort parameters seeded at this
        // point with the body's rigids, before its arguments were read (WI-424): the
        // call-side half of the self tie. With a receiver written `Self` it refused a
        // sibling call at ANOTHER instance — `List.mapElems` calling `reverse(xs: Self)` at
        // `Dst`: `expected List[T = ?T], got List[T = ?Dst]` (MEASURED) — which is why it
        // goes with the migration. A sort's parameters are type parameters of each of its
        // operations (§1.1) and are fixed per call like any other: by the bracket above, by
        // the arguments, by the expected type. What they leave open is decided AFTER them
        // ([`place_sibling_call_at_callers_instance`], below the `expected` seeding), and
        // what a spec's member needs of ITS OWN instance before that — to read an argument
        // against — is written in the callee's signature and read off the receiver:
        // `iterator(c: C) -> Stream[c.Element, c.E]`, [`this_instance_member`].
        // WI-367: a self-receiver spec op consumed on a CONCRETE carrier takes
        // its element type-params from that carrier — the receiver argument is
        // the ground truth for the element. Bind them BEFORE the WI-270
        // expected-seeding below. Otherwise a caller's wrong return claim
        // (`drain(xs: List[Int]) -> List[String] = collect(xs)`) would let
        // `unify_types(op.return_type, expected)` pre-seed `Stream.T := String`,
        // after which the carrier pass (which only fills empty slots) skips and
        // the unsound element survives — `collect` over a `List[Int]` is
        // `List[Int]`, not the caller's `List[String]`. Binding from the carrier
        // first pins `Stream.T := Int`; the expected-seeding `unify_types` then
        // fails silently against the carrier-pinned slot for a differing claim
        // (it binds nothing and its boolean is already discarded) and only fills
        // the still-free params. `resolved_ret` therefore carries the carrier
        // element, and the outer return-type check rejects the differing
        // declared return. `carrier_bound` is reused below to gate the WI-357
        // effect-close, which the early bind would otherwise steal.
        // WI-20260827-1F0QP: the parameter each POSITIONAL argument fills, from the one owner
        // ([`positional_param_indices`]) that `bind_call_arguments` and
        // `reorder_named_args_in_apply` also read — computed once here and handed to every
        // reader of an argument by parameter (WI-20260929-0RP29: they each used to rank it
        // again). The identity for a call with no labels, which is nearly every call; what it
        // changes is the MIXED one, whose positional arguments rank among the parameters the
        // labels did not take — reading `params.get(i)` there checked an argument against one
        // parameter while the runtime bound it to another. `op.params` is the
        // inference-expanded list and `written_params` its clone, so ONE index serves both.
        let pos_call_params = positional_param_indices(kb, &op.params, pos_args.len(), named_args);
        // WI-376/398: only ops whose signature actually carries a projection pay for the
        // per-call elimination — the >99% that don't skip the param_to_arg_type clones
        // and the rewrite walk entirely. WI-398 adds the PARAMETER positions: a param
        // whose type projects another param (`check(s: State, k: s.provider.K)`).
        let params_have_projection = op
            .params
            .iter()
            .any(|(_, t)| value_contains_projection(kb, t));
        let op_has_projection = params_have_projection
            || value_contains_projection(kb, &op.return_type)
            || op.effects.iter().any(|e| value_contains_projection(kb, e));
        // WI-20260909-S8CBV — the REQUIRES chain is a fourth projection-bearing position,
        // and it was not in the gate above. `operation pick(x: Box) requires Desc[T = x.E]`
        // carries no projection in a param, the return or an effect, so `op_has_projection`
        // is FALSE for it and `param_to_arg_type` stayed EMPTY — leaving
        // [`build_op_scoped_dicts`] unable to tell a projection that GROUNDS at this call
        // from one that does not, which is the whole of the verdict it now makes.
        //
        // A SEPARATE FLAG, not a widening of `op_has_projection`, because that one gates a
        // SECOND thing: it SKIPS the ordinary argument/parameter unification for a
        // projection-bearing PARAMETER (the argument loops' branch below). A requires-only
        // projection must not move that branch — the parameters are ordinary and must unify
        // as they always did.
        // READ OFF THE NORMALIZED CHAIN, not `op.requires`, because the CONSUMER does.
        // `build_op_scoped_dicts` δ-grounds `op_dict_entries(...).op_entries()`, whose
        // spec is the normalized form; asking the DECLARED clause list here let the two
        // disagree, and the disagreement is not symmetric — a projection present only in
        // the normalized entry leaves this map EMPTY, δ is skipped, the projection
        // survives, and the new refusal fires on a program that should load. One list,
        // both readers: the WI-1033 discipline `build_op_scoped_dicts`' own header cites.
        // Found by `/code-review`.
        let requires_have_projection = op_dict_entries(kb, fn_sym)
            .op_entries()
            .iter()
            .any(|e| value_contains_projection(kb, &e.spec));
        // WI-20261130-PNDTK — A CONSTRUCTED argument that binds a type parameter a parameter reads
        // a projection off binds it with the slots its construction leaves free as variables of
        // this call ([`CallOpening`]): `push(nil, 5)` over `push[P](c: P, v: P.Val) requires
        // Store[C = P]` binds `P` to `Stk[T = ?t]`, and `P.Val` reads `?t`, which `5` fixes — as
        // the spec's own call `Store.put(nil, 5)` reads `Val`. Bound to the bare `Stk`, the
        // grounding walk had no argument for the provision's `T` and minted none, and the call
        // was refused "`P.Val` does not read at this call". Opened here, before the first binder
        // below that reads an argument's type; read by the binders alone.
        //
        // NOT IN A RULE BODY: its variables are typed by the clause walk, which reads the call at
        // the arguments as typed — `?s <=> addp(snil, 5)` left `?s`'s element free for a later
        // goal to fix at another type, and the clause loaded and failed at run time (MEASURED,
        // review of this change). There the call reads its arguments as written, as it did.
        let opening = (params_have_projection && !env.in_rule_body())
            .then(|| {
                CallOpening::of(
                    kb,
                    &subst,
                    &written_params,
                    &pos_call_params,
                    pos_results,
                    named_args,
                    named_results,
                    callee_parent_sort,
                )
            })
            .flatten();
        // What the binders read: each argument's type, a constructed one as opened.
        let (bind_pos, bind_named): (&[Result<TypeResult, TypeError>], &[Result<TypeResult, TypeError>]) =
            match &opening {
                Some(o) => (&o.pos, &o.named),
                None => (pos_results, named_results),
            };
        let call_vars: Vec<VarId> = opening.as_ref().map(CallOpening::minted_vars).unwrap_or_default();
        let self_recv_spec = self_receiver_spec_sort(kb, &op, fn_sym);
        // A receiver naming a provider of a spec its providers ARE (`List.isEmpty(xs)`, the
        // call `Stream.isEmpty` at `List`): the arguments the spec types by itself are the
        // provider's ([`pin_provider_receiver_arguments`]).
        if let Some(spec) = self_recv_spec {
            pin_provider_receiver_arguments(kb, &mut subst, occ, spec, &op, fn_sym, span, &|kb, i| {
                supplied_arg_type(
                    kb,
                    &op.params,
                    &pos_call_params,
                    i,
                    pos_results,
                    named_args,
                    named_results,
                )
            })?;
        }
        // WI-383 B: capture the CARRIER-PARAM provision (the `Iterable.find(c: C)` shape —
        // receiver typed by the spec's own carrier param, not the spec sort) so the LATE
        // ground-value bind below can reuse its `view` without re-scanning the provider
        // facts. Only when there is no self-receiver (the two shapes are mutually exclusive).
        let carrier_param_info = if self_recv_spec.is_some() {
            None
        } else {
            carrier_param_receiver(
                kb,
                &op.params,
                fn_sym,
                pos_args,
                &pos_call_params,
                named_args,
                &|i, _| {
                    supplied_arg_type(
                        kb,
                        &op.params,
                        &pos_call_params,
                        i,
                        pos_results,
                        named_args,
                        named_results,
                    )
                },
            )
        };
        // Two providers at the receiver's carrier that fix a parameter the call leaves open
        // apart ([`providers_apart_at_carrier`]): the call names neither, and is refused here,
        // before the carrier's provision is read for that parameter below — which reads the
        // first. Not where a bracket, a selection or a requirement in scope names the instance.
        let at_carrier = carrier_param_info
            .as_ref()
            .map(|(spec_sort, carrier_sym, _, _, pvid, ..)| {
                provisions_at_carrier(kb, *spec_sort, *pvid, *carrier_sym)
            })
            .unwrap_or_default();
        if let Some((spec_sort, carrier_sym, _, _, carrier_pvid, ..)) =
            carrier_param_info.as_ref().filter(|_| at_carrier.len() > 1)
        {
            let (spec_sort, carrier_sym, carrier_pvid) = (*spec_sort, *carrier_sym, *carrier_pvid);
            let mut open: SmallVec<[Symbol; 2]> = SmallVec::new();
            for (param, _) in sort_type_params_as_pairs(kb, spec_sort).iter().copied() {
                let Some(vid) = type_param_vid_in_sort(kb, spec_sort, param) else {
                    continue;
                };
                // Written, or read through a projection off an argument (`get(c: C) -> c.T`):
                // the witnesses covering that argument are held to agree on it where the
                // projection is read.
                let name = short_name_of(kb.local_name_of(param)).to_owned();
                let mentioned = op
                    .params
                    .iter()
                    .map(|(_, t)| t)
                    .chain(std::iter::once(&op.return_type))
                    .chain(op.effects.iter())
                    .any(|t| {
                        type_mentions_spec_param(kb, t, &[param], &[vid])
                            || projections_in(kb, t)
                                .iter()
                                .any(|(_, member)| short_name_of(kb.local_name_of(*member)) == name)
                    });
                if !mentioned && spec_param_binding(kb, &subst, vid).is_none() {
                    open.push(param);
                }
            }
            let covered = || {
                pinned_witness_for(kb, &selections, spec_sort).is_some()
                    || env.enclosing_requires().iter().any(|r| {
                        same_sort_canonical(kb, r.required_sort, spec_sort)
                            && view_binds_param_to_sort(
                                kb,
                                spec_sort,
                                carrier_pvid,
                                carrier_sym,
                                &spec_view_bindings_value(kb, &r.spec),
                            )
                    })
            };
            if !open.is_empty() && !covered() && !op_requires_covers_call(kb, env, &subst, spec_sort) {
                let apart = providers_apart_at_carrier(kb, spec_sort, carrier_pvid, &at_carrier, &|p| {
                    open.contains(&p)
                });
                if apart.len() > 1 {
                    // The arguments are not unified with the parameters yet, so the carrier is
                    // all the suggestion knows.
                    let view = &carrier_param_info.as_ref().expect("filtered above").3;
                    let call = CarrierCall {
                        spec_sort,
                        carrier_sym,
                        carrier_pvid,
                        view,
                        at_carrier: &at_carrier,
                        selections: &selections,
                        expected: expected.as_ref(),
                        result: &op.return_type,
                        fn_sym,
                        span,
                    };
                    return Err(parameter_named_apart(kb, env, &call, &open, apart));
                }
            }
        }
        // WI-20261005-KSSA4 — a value typed at a spec, where this operation receives on its
        // spec's carrier parameter, is refused where it is written
        // ([`spec_typed_value_at_carrier_error`]). Before any reading of the receiver: the
        // legs that took such a value for a carrier are gone, and what is left would fix
        // the carrier parameter at the spec's own name.
        if self_recv_spec.is_none() {
            // Of an operation of a sort that HAS a carrier parameter: a data sort's
            // parameter is its element, and a sort that receives on itself takes its
            // parameters as arguments (`Set.insert(s: Self, x: T)`). Asked only where a
            // parameter is typed by one of the sort's, and of the memoized readers — this
            // runs on every call of an operation of a parametric sort.
            let receiving = spec_carrier_param_candidates(kb, &op.params, fn_sym)
                .filter(|(_, candidates)| !candidates.is_empty())
                .and_then(|(spec_sort, candidates)| {
                    let carrier_param = spec_carrier_param(kb, spec_sort)
                        .filter(|_| spec_has_carrier_param(kb, spec_sort))?;
                    let carrier_vid = type_param_vid_in_sort(kb, spec_sort, carrier_param)?;
                    Some((spec_sort, carrier_param, carrier_vid, candidates))
                });
            if let Some((spec_sort, _, _, candidates)) = receiving {
                // WI-20261122-CXR5B (decision 1) — at every type-var the operation takes a value
                // of, not the single carrier parameter alone: `Sp.tag(w)` over `tag(x: B)` with
                // `w: Sp` was refused "missing `requires Sp[A = …]`" with `A` declared first, and
                // as the value typed at the spec it is with `B` first.
                for (i, pname, pvid) in candidates {
                    let Some(carrier_param) = sort_type_params_as_pairs(kb, spec_sort)
                        .iter()
                        .map(|(p, _)| *p)
                        .find(|p| type_param_vid_in_sort(kb, spec_sort, *p) == Some(pvid))
                    else {
                        continue;
                    };
                    let Some(recv_ty) = supplied_arg_type(
                        kb,
                        &op.params,
                        &pos_call_params,
                        i,
                        pos_results,
                        named_args,
                        named_results,
                    ) else {
                        continue;
                    };
                    if let Some(err) = spec_typed_value_at_carrier_error(
                        kb,
                        spec_sort,
                        carrier_param,
                        &recv_ty,
                        span,
                        TypeErrorContext::OperationArgument {
                            op_name: fn_sym,
                            param: pname,
                        },
                    ) {
                        return Err(err);
                    }
                }
            }
        }
        // The typer's spelling of "this call dispatches on nothing": no self-receiver and no
        // carrier-param receiver. `self_recv_spec.is_some()` FORCES `carrier_param_info` to None
        // above, so testing that alone would read a carrier-param-typed parameter as the
        // receiver while dispatch runs on the SELF receiver.
        let dispatches_on_nothing = self_recv_spec.is_none() && carrier_param_info.is_none();
        // WI-590 — the ENCLOSING SORT's `requires` clause licensing this call, when the
        // carrier-param classification declined. ONE lookup: the binder below and both
        // refusal arms read this, so the licence and the binding cannot disagree, and the
        // scan runs at most once per call. Over `dispatches_on_nothing`, not the carrier-param
        // test alone, which would derive the licence while dispatch runs on the SELF receiver —
        // suppressing the diagnostic for a receiver the licence never examined (caught by
        // review).
        let enclosing_requires_clause = if dispatches_on_nothing {
            enclosing_requires_licensing_clause(
                kb,
                env,
                &op,
                fn_sym,
                &pos_call_params,
                named_args,
                pos_results,
                named_results,
            )
        } else {
            None
        };
        // WI-20260909-M8QWJ — A CALL NO PROVIDER CAN BE SELECTED FOR, of an operation with
        // nothing of its own to run. See [`unselectable_spec_operation_call`]. An operation
        // body's obligation, as the clause-defined refusal above is: in a rule body the
        // spelling is a goal or a term. Here, where the requirement licence is in hand and
        // before any classification reads the call as a dispatch to defer.
        if !env.in_rule_body() && dispatches_on_nothing && enclosing_requires_clause.is_none() {
            if let Some(Unselectable {
                spec,
                reached,
                clauses,
                result_only,
                provided,
            }) = unselectable_spec_operation_call(
                kb,
                env,
                fn_sym,
                call_type_args_of(occ).is_some() || call_recv_type_of(occ).is_some(),
                true,
            ) {
                return Err(TypeError::CallOfUnselectableSpecOperation {
                    span,
                    op: fn_sym,
                    spec,
                    reached,
                    clauses,
                    result_only,
                    provided,
                });
            }
        }
        // WI-1027 — the ONE projection of that 7-tuple's carrier field, read by every site
        // that asks for the receiver's carrier (the WI-598 abstract-spec deferral, both
        // `statically_pinned_carrier` calls, `carrier_the_call_binds`, `call_names_no_carrier`).
        // The tuple is positional and seven wide, so a `|(_, c, ..)|` pattern keeps compiling
        // with the WRONG element if a field is ever inserted before the carrier.
        let carrier_param_sym: Option<Symbol> = carrier_param_info.as_ref().map(|(_, c, ..)| *c);
        // WI-20261001-80ZV8 — a parameter of the callee's SORT that several arguments bind
        // takes their join ([`join_repeated_sort_params`]), BEFORE the receiver's carrier binds
        // it below: that binding fills only what is still free. Of a DATA sort only
        // ([`sort_params_join`]): a SPEC's parameters are a provision's, which the arms below
        // read off the receiver's carrier or off the enclosing `requires` clause. Asked only
        // of a call with more than one argument, since one argument has nothing to join with.
        if let Some(sort) = callee_parent_sort
            .filter(|s| pos_results.len() + named_results.len() > 1 && sort_params_join(kb, *s))
        {
            let arg_pairs = supplied_arg_pairs(kb, &op.params, &pos_call_params, bind_pos, named_args, bind_named);
            let refs: Vec<(Symbol, &Value, &Value)> = arg_pairs
                .iter()
                .filter(|(_, pty, _)| !value_contains_projection(kb, pty))
                .map(|(p, d, a)| (*p, d, a))
                .collect();
            join_repeated_sort_params(kb, &mut subst, sort, &refs);
        }
        let carrier_bound = match self_recv_spec {
            Some(spec_sort) => {
                match receiver_carrier(
                    kb,
                    &op,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                ) {
                    ReceiverCarrier::Concrete(recv) => bind_spec_params_from_carrier(
                        kb,
                        &mut subst,
                        &op,
                        spec_sort,
                        recv.sort,
                        &pos_call_params,
                        named_args,
                        pos_results,
                        named_results,
                    ),
                    _ => false,
                }
            }
            // WI-424: no spec-sort-typed receiver — try the CARRIER-PARAM shape
            // (`Iterable.find(c: C, …)`): ground the spec's params (`Element`,
            // the written `E` row) from the concrete carrier's provision, with
            // the same bind-before-expected-seeding rationale as the arm above.
            None => match &carrier_param_info {
                Some((
                    spec_sort,
                    carrier_sym,
                    recv_ty,
                    view,
                    carrier_pvid,
                    recv_arg_sym,
                )) => {
                    // WI-20261122-CXR5B (decision 1) — what the provisions standing at the carrier
                    // write apart is the call's to fix, by its arguments, and the selection's to
                    // refuse where they do not ([`select_provision_at_carrier`]). Bound here from
                    // the first of them, it was "fixed" before a lambda argument was typed:
                    // `Ap.run(lambda x -> 1, foo)` beside two providers at `R = Foo` that bind
                    // `F` apart ran the first, and `Ap.run(lambda (x: String) -> 7, foo)` was
                    // refused against its `F` though the other's answers.
                    let view = written_alike_at_carrier(kb, *spec_sort, *carrier_pvid, view, &at_carrier);
                    bind_spec_params_from_carrier_param(
                        kb,
                        &mut subst,
                        *spec_sort,
                        *carrier_sym,
                        *carrier_pvid,
                        recv_ty,
                        view,
                        *recv_arg_sym,
                    )
                }
                // WI-590: no carrier to read a provision from — the receiver is an
                // abstract sort PARAM (bare, or a spec view over one). Its members come
                // from the enclosing sort's own `requires Spec[C = P, …]` instead.
                None => bind_spec_params_from_enclosing_requires(
                    kb,
                    &mut subst,
                    enclosing_requires_clause
                        .as_ref()
                        .map(|clause| clause.bindings.as_slice()),
                ),
            },
        };

        // WI-20260829-70XVH — the CALLEE's OWN type parameters, from the CALLEE's own
        // op-level `requires`. A DIFFERENT question from the three arms above and so an
        // unconditional pass rather than a fourth arm: those ask "what does the receiver's
        // carrier bind THE SPEC's parameters to" for a call that dispatches on a spec, and
        // are mutually exclusive by which shape the receiver has. This one asks what the
        // callee's clause determines about the callee's OWN parameters, which no spec-op
        // classification is about — the operation need not be a spec op, need not sit in a
        // parametric sort, and its clause names a spec nothing else here mentions.
        //
        // Placed HERE for WI-367's reason: above the `expected` seeding (a caller's return
        // claim is not evidence about the carrier) and below `seed_op_type_args` (a written
        // bracket outranks the clause). It reports NOTHING — unlike `carrier_bound`, nothing
        // downstream is gated on whether a clause supplied anything; the parameters it leaves
        // free reach `first_unconstrained_type_param` exactly as before.
        //
        // GATED on the callee declaring both, so the >99% of calls whose callee has neither
        // pay one pair of `is_empty()` reads and never build the argument-type table.
        if !op.type_params.is_empty() && !op.requires.is_empty() {
            // MATERIALIZED rather than passed as a closure, because the pass takes `&mut kb`
            // while [`supplied_arg_type`] reads it — and only here, so the >99% of calls the
            // gate above turns away never build it.
            //
            // A BINDER, so a constructed argument as opened ([`CallOpening`]): read as typed,
            // `Store[C = P, Val = V]` bound `V` to `box(v: 1)`'s placeholder `F` while the
            // arguments fixed the opened `F` apart, and `pv(box(v: 1), "a", 5)` loaded and failed
            // at run time (MEASURED, review of WI-20261130-PNDTK). The sort's clauses below alike.
            let arg_tys: Vec<Option<Value>> = op
                .params
                .iter()
                .enumerate()
                .map(|(i, _)| {
                    supplied_arg_type(kb, &op.params, &pos_call_params, i, bind_pos, named_args, bind_named)
                })
                .collect();
            bind_op_type_params_from_op_requires(kb, &mut subst, env, &op, fn_sym, &arg_tys, &call_vars);
        }
        // WI-20261005-KSSA4 — and the callee's SORT's parameters, from the sort's own
        // clauses, where no receiver of this call read a provision of that sort (the three
        // arms above, which own a spec operation's reading of its spec).
        if let Some(sort) = callee_parent_sort.filter(|_| !carrier_bound) {
            bind_sort_params_from_sort_requires(
                kb,
                &mut subst,
                env,
                &op,
                sort,
                &|kb, i| supplied_arg_type(kb, &op.params, &pos_call_params, i, bind_pos, named_args, bind_named),
                &call_vars,
            );
        }
        // WI-20260929-7XNSK — a parameter of a sort the join above does not instantiate (a
        // spec's) takes, in a slot one argument leaves open, what a later one says
        // ([`fill_open_spec_params`]); after the three binders above, so it fills only what
        // they left free. Only a sort with parameters, and a call with more than one argument.
        if let Some(sort) = callee_parent_sort.filter(|s| {
            pos_results.len() + named_results.len() > 1
                && !sort_params_join(kb, *s)
                && !sort_type_params_as_pairs(kb, *s).is_empty()
        }) {
            let arg_pairs = supplied_arg_pairs(kb, &op.params, &pos_call_params, bind_pos, named_args, bind_named);
            let refs: Vec<(Symbol, &Value, &Value)> = arg_pairs
                .iter()
                .filter(|(_, pty, _)| !value_contains_projection(kb, pty))
                .map(|(p, d, a)| (*p, d, a))
                .collect();
            fill_open_spec_params(kb, &mut subst, sort, &refs);
        }

        // WI-379: synthesize from the ARGUMENTS first (the two loops below);
        // the caller-side `expected` is consulted only AFTER (moved below the
        // arg loops), so it fills still-free type params without overriding any
        // that an argument pinned.
        let mut arg_effects: Vec<Value> = Vec::new();
        // WI-506 / WI-20260823-4GBQV: each argument by the parameter it binds, as [`arg_place`]
        // classifies it ([`ArgPlaces`]) — a VARIABLE (read by the return-type and value-in-type
        // re-keys too), a field path's or a nullary constructor's HEAD (the EFFECT re-key only:
        // `Modify[c.rep]` is covered by `Modify[c]`, proposal 037), or NO PLACE, which the effect
        // re-key skips and [`placeless_modify`] judges.
        let mut places = ArgPlaces::default();
        // WI-20260921-EE0EP — AND A PARAM-DERIVED SLOT, for the same reason S8CBV added the
        // chain: this map IS the channel. A `FromParam` slot is filled by READING the
        // argument's type ([`param_slot_witness`]), so an empty map here is not a slower
        // path, it is no supply at all — and an unsupplied slot that still CONSTRUCTS is
        // the silent rival WI-1094 refused. Measured as exactly that: the subject program
        // loaded and answered `false` at BOTH rival orderings before this flag existed.
        let needs_param_arg_types =
            op_has_projection || requires_have_projection || op_has_param_derived_slot(kb, fn_sym);
        // WI-714 / WI-727: does the RETURN type write a type constructor (`Concat`,
        // join's schema merge; `Without`, fix's schema drop)? A per-op gate (over the
        // declared signature, like `op_has_projection`) — ONE traversal for both — so only a
        // signature that actually reduces a schema pays for the reduction at each call.
        let op_return_ctors = return_reducible_ctors(kb, &op.return_type);
        // Each param symbol → the inferred type of the argument bound to it, so a
        // projection `param.M` in the return / effects / a LATER param can read the
        // receiver's actual per-call type (the synthesis-time discharge point).
        // Populated only when the op has a projection.
        let mut param_to_arg_type: HashMap<Symbol, Value> = HashMap::new();
        // WI-329: (callback parameter, its declared type, actual argument type) per callable
        // parameter — the input to `infer_discharged_row_tails`, which runs after BOTH
        // arg loops because a row tail's lower bound is the UNION over every parameter
        // naming it. Empty for an op with no type parameters (the gate at each push).
        let mut callback_pairs: Vec<(Symbol, Value, Value)> = Vec::new();
        // WI-20261124-H31PJ: (declared, actual) per argument of an operation with a
        // higher-kinded parameter, for naming an argument no constructor of it is an
        // application of ([`no_constructor_the_call_fits`]). Kept only for such an operation.
        let constructor_param = op.type_params.iter().any(|(_, v)| match v {
            Var::Global(vid) => kb
                .type_param_of_canonical_var(*vid)
                .is_some_and(|p| is_higher_kinded_param(kb, p)),
            _ => false,
        });
        let mut constructor_args: Vec<(Value, Value)> = Vec::new();
        // WI-20260926-NEKR0: a type parameter several arguments bind takes their JOIN, bound
        // here BEFORE the loops below unify in parameter order — which is what made the first
        // argument decide it. A projection-bearing parameter is deferred there and here alike.
        if !op.type_params.is_empty() {
            let mut arg_pairs = supplied_arg_pairs(kb, &op.params, &pos_call_params, bind_pos, named_args, bind_named);
            arg_pairs.retain(|(_, pty, _)| !(op_has_projection && value_contains_projection(kb, pty)));
            let refs: Vec<(Symbol, &Value, &Value)> = arg_pairs.iter().map(|(p, d, a)| (*p, d, a)).collect();
            if let Err(no_join) = join_repeated_type_params(kb, &mut subst, JoinCandidates::TypeParams(&op.type_params), &refs) {
                return Err(no_join.into_call_error(kb, fn_sym, span));
            }
        }

        // The callee's sort when the call has NO receiver binding its parameters — the only call
        // whose own sort parameters its arguments decide ([`unify_arg_with_param`]). Not a sort
        // something PROVIDES: a spec's parameters are a provision's, which the dispatch reads
        // from all the arguments together — bound to each argument's variable apart, the
        // rule-body call `Conv.conv(?x, ?u, ?r)` judged each parameter alone, and `Same provides
        // Conv[A = X, B = X]` served `toN(3, "km")` (MEASURED: review 9's fix pass,
        // `wi_prva2_pre_existing_defects_test`).
        let receiverless_sort =
            callee_parent_sort.filter(|s| dispatches_on_nothing && !spec_has_any_providers(kb, *s));
        // Rule 6 (kernel-language §4.4): a callable written at a slot, re-expressed at it —
        // indexed as `some_wraps` is, positional then named — and the ones whose slot `A` was
        // still a variable when their turn came, met after every other argument.
        let mut written_at: Vec<Option<Value>> = vec![None; pos_args.len() + named_args.len()];
        let mut waiting: Vec<(usize, Symbol, Value)> = Vec::new();
        for (i, arg_occ) in pos_args.iter().enumerate() {
            let call_param = pos_call_params[i].and_then(|p| op.params.get(p));
            if let Some((param_sym, _)) = call_param {
                // WI-506 / WI-20260823-4GBQV: a variable re-keys everything; a field path's
                // head or a nullary-constructor place only the effects; a placeless argument
                // nothing, and the EFFECT re-key must not mint a label the DECLARATION cannot
                // spell. [`ArgPlaces`] decides, of the argument as the call's typing left it.
                places.record(kb, *param_sym, typed_arg(arg_occ, pos_results[i].as_ref().ok()));
            }
            if let Ok(ref arg_result) = pos_results[i] {
                // WI-341 Stage A: the param type is `Value` (`Value::TermView`),
                // unified carrier-agnostically — no `TermIdView` wrap.
                if let Some((param_sym, param_type)) = call_param {
                    // WI-398: a param whose declared type IS / CONTAINS a projection
                    // (`k: s.cell.T`) cannot be unified against its raw `ExprCarried` —
                    // the receiver param's type-args are not yet projected, and an
                    // unbound arg-var must never bind to a projection. Defer it to the
                    // post-synthesis elimination pass below; the argument type is still
                    // recorded so a LATER param projecting THIS one can read it.
                    let deferred = op_has_projection && value_contains_projection(kb, param_type);
                    // A value the `some` coercion wraps meets the option's payload, as its wrapped
                    // twin does ([`some_coerced_slot`]); the check below reads the whole slot.
                    let coerced = (!deferred)
                        .then(|| some_coerced_slot(kb, &subst, param_type, &arg_result.ty))
                        .flatten();
                    let param_type = coerced.as_ref().unwrap_or(param_type);
                    // Rule 6: a callable written at the slot meets it by label or by position
                    // ([`callable_written_at_slot`]); one whose slot `A` is still a variable
                    // waits for the other arguments. Its own unify binds this argument's
                    // variables as the one below does, so the walk is told of both
                    // (`before` is taken ahead of it, where a walk is told).
                    let before = (!deferred && solving.is_some()).then(|| subst.clone());
                    let written = if deferred {
                        WrittenAtSlot::NotWritten
                    } else {
                        callable_written_at_slot(kb, &mut subst, arg_result, param_type)
                    };
                    let waits = matches!(written, WrittenAtSlot::Waits);
                    if waits {
                        waiting.push((i, *param_sym, param_type.clone()));
                    }
                    if let WrittenAtSlot::At(ty) = written {
                        written_at[i] = Some(ty);
                    }
                    let own_ty = written_at[i].as_ref().unwrap_or(&arg_result.ty).clone();
                    // A callback as its slot reads it: its own parameters in the slot's
                    // names, and none of them a label the slot's row variable takes.
                    let at_slot = if deferred || waits {
                        None
                    } else {
                        callback_at_slot(kb, env, &mut subst, *param_sym, param_type, &own_ty)
                            .or_else(|| written_at[i].clone())
                    };
                    if !deferred && !waits {
                        // A constructed argument binds at its opened type ([`CallOpening`]).
                        let arg_ty = at_slot.as_ref().unwrap_or(&arg_result.ty);
                        let arg_ty = match (&at_slot, &bind_pos[i]) {
                            (None, Ok(bound)) => &bound.ty,
                            _ => arg_ty,
                        };
                        // A callback slot whose row tail the discharge inference solves is
                        // unified at the argument's own row: the row is that pass's, which
                        // reads every argument naming the tail.
                        let slot =
                            slot_at_argument_row(kb, &subst, &op, *param_sym, param_type, arg_ty);
                        let refused_from = subst.occurs_refusals.len();
                        let unified = unify_arg_with_param(
                            kb,
                            &mut subst,
                            arg_ty,
                            slot.as_ref().unwrap_or(param_type),
                            receiverless_sort,
                        );
                        refuse_no_finite_type(kb, &subst, unified, refused_from, fn_sym, *param_sym, span)?;
                        // WI-20260904-50B2K part (c) — REPORT HERE, not at a return.
                        // `check_apply_iter` has 22 exits and an argument's solving is
                        // complete the moment its unification is: reporting at one exit
                        // measured EMPTY at the reader, because `twice(v)` leaves by a
                        // different one. This is also the exact site the probe saw
                        // `?param` bound at, so it is where the population lives rather
                        // than merely where a `defer` would have run.
                        if let Some(before) = &before {
                            report_walk_solutions(kb, solving.as_deref_mut(), before, &mut subst, unified, ShapeSite { fn_sym, param: Some(*param_sym), span })?;
                        }
                    }
                    if needs_param_arg_types {
                        param_to_arg_type.insert(*param_sym, arg_result.ty.clone());
                    }
                    if constructor_param {
                        constructor_args.push((param_type.clone(), arg_result.ty.clone()));
                    }
                    // WI-329: the (declared, actual) pairs the discharge inference reads
                    // after BOTH loops ([`callback_pair_recorded`]).
                    if callback_pair_recorded(kb, &op, param_type) {
                        callback_pairs.push((
                            *param_sym,
                            param_type.clone(),
                            at_slot.unwrap_or_else(|| arg_result.ty.clone()),
                        ));
                    }
                }
                merge_effects_into(kb, &mut arg_effects, &arg_result.effects);
            }
        }

        for (i, (arg_name, arg_occ)) in named_args.iter().enumerate() {
            // WI-426: match the label to its param by name, then key the per-call
            // maps by the PARAM symbol (not the use-site label symbol) so the
            // positional loop above, the projection eliminator, and `places`
            // all agree on one key.
            let matched =
                match_named_arg_param(kb, &op.params, *arg_name).map(|(s, t)| (*s, t.clone()));
            if let Some((param_sym, _)) = &matched {
                // See the positional loop.
                places.record(kb, *param_sym, typed_arg(arg_occ, named_results[i].as_ref().ok()));
            }
            if let Ok(ref arg_result) = named_results[i] {
                if let Some((param_sym, param_type)) = &matched {
                    // WI-398: defer a projection param's unify (see the positional loop).
                    let deferred = op_has_projection && value_contains_projection(kb, param_type);
                    // See the positional loop.
                    let coerced = (!deferred)
                        .then(|| some_coerced_slot(kb, &subst, param_type, &arg_result.ty))
                        .flatten();
                    let param_type = coerced.as_ref().unwrap_or(param_type);
                    let before = (!deferred && solving.is_some()).then(|| subst.clone());
                    let written = if deferred {
                        WrittenAtSlot::NotWritten
                    } else {
                        callable_written_at_slot(kb, &mut subst, arg_result, param_type)
                    };
                    let waits = matches!(written, WrittenAtSlot::Waits);
                    let at = pos_args.len() + i;
                    if waits {
                        waiting.push((at, *param_sym, (*param_type).clone()));
                    }
                    if let WrittenAtSlot::At(ty) = written {
                        written_at[at] = Some(ty);
                    }
                    let own_ty = written_at[at].as_ref().unwrap_or(&arg_result.ty).clone();
                    let at_slot = if deferred || waits {
                        None
                    } else {
                        callback_at_slot(kb, env, &mut subst, *param_sym, param_type, &own_ty)
                            .or_else(|| written_at[at].clone())
                    };
                    if !deferred && !waits {
                        let arg_ty = at_slot.as_ref().unwrap_or(&arg_result.ty);
                        // See the positional loop.
                        let arg_ty = match (&at_slot, &bind_named[i]) {
                            (None, Ok(bound)) => &bound.ty,
                            _ => arg_ty,
                        };
                        let slot =
                            slot_at_argument_row(kb, &subst, &op, *param_sym, param_type, arg_ty);
                        let refused_from = subst.occurs_refusals.len();
                        let unified = unify_arg_with_param(
                            kb,
                            &mut subst,
                            arg_ty,
                            slot.as_ref().unwrap_or(param_type),
                            receiverless_sort,
                        );
                        refuse_no_finite_type(kb, &subst, unified, refused_from, fn_sym, *param_sym, span)?;
                        // WI-20260904-50B2K part (c) — REPORT HERE, not at a return.
                        // `check_apply_iter` has 22 exits and an argument's solving is
                        // complete the moment its unification is: reporting at one exit
                        // measured EMPTY at the reader, because `twice(v)` leaves by a
                        // different one. This is also the exact site the probe saw
                        // `?param` bound at, so it is where the population lives rather
                        // than merely where a `defer` would have run.
                        if let Some(before) = &before {
                            report_walk_solutions(kb, solving.as_deref_mut(), before, &mut subst, unified, ShapeSite { fn_sym, param: Some(*param_sym), span })?;
                        }
                    }
                    if needs_param_arg_types {
                        param_to_arg_type.insert(*param_sym, arg_result.ty.clone());
                    }
                    if constructor_param {
                        constructor_args.push((param_type.clone(), arg_result.ty.clone()));
                    }
                    // WI-329 — see the positional loop.
                    if callback_pair_recorded(kb, &op, param_type) {
                        callback_pairs.push((
                            *param_sym,
                            (*param_type).clone(),
                            at_slot.unwrap_or_else(|| arg_result.ty.clone()),
                        ));
                    }
                }
                merge_effects_into(kb, &mut arg_effects, &arg_result.effects);
            }
        }

        // The callables whose slot `A` waited: the other arguments have pinned what they pin.
        // A slot still undecided takes the callable's own tuple (`A := (a: Int64, b: Int64)`
        // for `two`), which is then the tuple it was minted at.
        for (at, param_sym, param_type) in waiting {
            let result = if at < pos_args.len() {
                &pos_results[at]
            } else {
                &named_results[at - pos_args.len()]
            };
            let Ok(arg_result) = result else { continue };
            let before = solving.is_some().then(|| subst.clone());
            let ty = match callable_written_at_slot(kb, &mut subst, arg_result, &param_type) {
                WrittenAtSlot::At(ty) => {
                    written_at[at] = Some(ty.clone());
                    ty
                }
                WrittenAtSlot::Waits | WrittenAtSlot::NotWritten => {
                    let own = function_param_tuple(kb, &arg_result.ty)
                        .map(|f| f.into_iter().map(|(l, _)| l).collect::<Rc<[Symbol]>>());
                    arg_result.node.set_eta_slot_labels(own);
                    arg_result.ty.clone()
                }
            };
            let at_slot = callback_at_slot(kb, env, &mut subst, param_sym, &param_type, &ty);
            let arg_ty = at_slot.as_ref().unwrap_or(&ty);
            // The argument loops recorded this callback's pair at its own type, its slot not yet
            // known (WI-329): the row places the discharge inference aligns are the slot's, so
            // the pair takes the type the callback has there.
            if let Some(pair) = callback_pairs.iter_mut().find(|(p, _, _)| *p == param_sym) {
                pair.2 = arg_ty.clone();
            }
            let slot = slot_at_argument_row(kb, &subst, &op, param_sym, &param_type, arg_ty);
            let refused_from = subst.occurs_refusals.len();
            let unified = unify_arg_with_param(
                kb,
                &mut subst,
                arg_ty,
                slot.as_ref().unwrap_or(&param_type),
                receiverless_sort,
            );
            refuse_no_finite_type(kb, &subst, unified, refused_from, fn_sym, param_sym, span)?;
            if let Some(before) = &before {
                report_walk_solutions(kb, solving.as_deref_mut(), before, &mut subst, unified, ShapeSite { fn_sym, param: Some(param_sym), span })?;
            }
        }
        // From here on the call reads a callable written at its slot as the slot reads it.
        let rebound: Option<Vec<Result<TypeResult, TypeError>>> =
            written_at.iter().any(Option::is_some).then(|| {
                pos_results
                    .iter()
                    .chain(named_results.iter())
                    .zip(&written_at)
                    .map(|(r, w)| match (r, w) {
                        (Ok(tr), w) => Ok(TypeResult {
                            ty: w.clone().unwrap_or_else(|| tr.ty.clone()),
                            env: tr.env.clone(),
                            effects: tr.effects.clone(),
                            node: Rc::clone(&tr.node),
                        }),
                        (Err(e), _) => Err(e.clone()),
                    })
                    .collect()
            });
        let (pos_results, named_results) = match &rebound {
            Some(all) => all.split_at(pos_args.len()),
            None => (pos_results, named_results),
        };
        // WI-398: CROSS-PARAMETER projection. With every argument now synthesized
        // (`param_to_arg_type` fully populated above), discharge each projection-bearing
        // PARAMETER type by projecting the receiver param's argument type — the same
        // elimination the return / effects positions use (below). A projection reads the
        // receiver's ARGUMENT type (recorded above; a concrete value, hence ground), so
        // the discharge is order-independent here; a CYCLIC projection signature
        // (`f(a: b.T, b: a.T)`) has no synthesis order and is rejected at LOAD
        // (`check_operation_bodies`), so what reaches a call is always a DAG. The
        // resolved type is unified against the argument and recorded so the WI-385
        // VALIDATION below checks the argument against `String`, not the un-eliminated
        // `s.cell.T`. A projection that cannot resolve (abstract receiver, missing
        // member) is a loud error here, never a silent skip.
        // WI-374: eliminate from the WRITTEN params, not the expanded copies —
        // an expanded partial application's unbound fresh var would make the
        // eliminated type non-ground, and the WI-385 groundness gate below
        // would silently skip a mismatch the written form rejects loudly.
        // WI-506: the EFFECT re-key — the variables that name a place plus the heads
        // ([`ArgPlaces::eff_rekey`]). Built here, once the argument loops have filled `places`,
        // for the parameter types below and the call's own effects further down.
        let eff_rekey_map = places.eff_rekey();
        // The receivers a projection reads ([`projection_receivers`]): each parameter's argument
        // type, or the option the parameter receives for an argument the call wraps in
        // `some(…)` — computed once both argument loops have solved what they can, and read by
        // EVERY projection reader below (the dispatch readers key on the argument itself and
        // cannot differ: a wrapped argument's parameter is an option, which declares no slot
        // a dictionary is read from).
        let projection_receivers =
            projection_receivers(kb, &subst, &written_params, &param_to_arg_type, fn_sym);
        let call_receivers = Receivers::Call(Some(CallRecords {
            caller: env,
            call: call_openings,
        }));
        let mut effective_param_types: HashMap<Symbol, Value> = HashMap::new();
        // WI-20261001-80ZV8: a projection off a receiver whose type is one of the body's own
        // PARAMETERS has an instance to be read at, and the call knows which — the spec the
        // body is written in, for its own carrier ([`this_instance_member`]), or the
        // enclosing sort's `requires` clause about that parameter
        // ([`required_instance_member`]). Tried before the call's ordinary reading, in the
        // parameters and in the return alike.
        let own_spec = callee_parent_sort.filter(|callee| {
            env.enclosing_sort()
                .is_some_and(|enclosing| same_sort_canonical(kb, *callee, enclosing))
        });
        let this_instance =
            |kb: &mut KnowledgeBase, receiver: &Value, recv_ty: &Value, member: Symbol| {
                own_spec
                    .and_then(|spec| {
                        // The callee's parameter the receiver is, at the type it is declared:
                        // the argument stands at this instance in that slot alone.
                        let param = extract_sort_ref_sym(kb, receiver)?;
                        let (_, declared) = written_params.iter().find(|(p, _)| *p == param)?;
                        this_instance_member(kb, env, spec, Some(fn_sym), recv_ty, member, Some(declared))
                    })
                    .or_else(|| {
                        required_instance_member(
                            kb,
                            callee_parent_sort?,
                            enclosing_requires_clause.as_ref()?,
                            recv_ty,
                            member,
                        )
                    })
                    .or_else(|| {
                        call_slot_member(
                            kb,
                            callee_parent_sort?,
                            &written_params,
                            receiver,
                            recv_ty,
                            member,
                        )
                    })
            };
        // Each argument that is a VALUE PATH — a variable, a field path, a `let` alias read as
        // the path it names — by the parameter it binds: what a neutral projection off that
        // parameter is re-keyed to ([`rekeyed_neutral`]), so `k: s.provider.K` at `check(w.st,
        // j)` is `w.st.provider.K` and at `let t = s; check(t, j)` is `s.provider.K`. The
        // parameters, the return and the effects read the one map, so `check(t, get(t, j))`
        // passes `get`'s result where `check` names the same receiver. A parameter the call
        // hands `some(arg)` is reached through its payload field ([`wrapped_arg_params`]).
        let (arg_paths, wrapped): (HashMap<Symbol, Vec<Symbol>>, HashMap<Symbol, Symbol>) =
            if op_has_projection {
                (
                    call_arg_paths(
                        kb,
                        env.receiver_aliases(),
                        &op.params,
                        &pos_call_params,
                        pos_args,
                        named_args,
                    ),
                    wrapped_arg_params(kb, &projection_receivers, &param_to_arg_type),
                )
            } else {
                (HashMap::new(), HashMap::new())
            };
        // Did the opening close a slot the arguments left unfixed? The return is then read again
        // as the parameters are, where it is read below.
        let mut closed_unfixed = false;
        if params_have_projection {
            // WI-459: re-key a cross-param projection NEUTRAL to the caller's argument too —
            // by variables; a `denoted` beside it by the EFFECT re-key, in the same pass (see
            // the callback rows below).
            let arg_syms = (!places.vars.is_empty()).then_some(&places.vars);
            let denoted_syms = (!eff_rekey_map.is_empty()).then_some(&*eff_rekey_map);
            // Interned ONCE for the whole loop, not per parameter (review).
            let macro_pass = crate::kb::occurrence::macro_expand_pass(kb);
            // A projection-bearing parameter's type as the call reads it: its projections
            // eliminated and grounded, and refused where one does not read at this call.
            let read_param = |kb: &mut KnowledgeBase,
                              subst: &Substitution,
                              param_type: &Value|
             -> Result<Value, TypeError> {
                // Computed BEFORE the call: `eliminate_type_projections` takes `kb`
                // mutably, and only one of the two can hold it.
                let surface = surface_of_with(kb, macro_pass, occ, fn_sym);
                let ctx = TypeErrorContext::OperationReturn {
                    op_name: fn_sym,
                    surface,
                };
                let cx = Discharge {
                    arg_syms,
                    denoted_syms,
                    arg_paths: Some(&arg_paths),
                    wrapped: Some(&wrapped),
                    selections: &selections,
                    reading: Some(&this_instance),
                    ..Discharge::new(&projection_receivers, call_receivers, &ctx, span)
                };
                // A parameter is read off the spec's own signature whatever the call runs, so
                // an effect row resting on a rigid is read as the row it is where the plain
                // reading has none (WI-20261020-NNQ1S, [`RowReading::RigidsFixed`]); a
                // `f: … @ {s.E}` over `a: Car[V = Int64, EC = R]` was refused "type 'Car' has
                // no member 'E'". The refusal is the first reading's.
                let eff = match cx.eliminate(kb, param_type) {
                    Ok(eff) => eff,
                    Err(e) => Discharge {
                        rows: RowReading::RigidsFixed,
                        ..cx
                    }
                    .eliminate(kb, param_type)
                    .map_err(|_| e)?,
                };
                let eff = ground_param_projections(kb, subst, &eff);
                if let Some(why) = UnreadProjection::find(kb, subst, &eff)
                    .and_then(|unread| unread.why_unread(kb))
                {
                    return Err(projection_type_error(&ctx, span, &why));
                }
                Ok(eff)
            };
            for (i, (param_sym, param_type)) in written_params.iter().enumerate() {
                if !value_contains_projection(kb, param_type) {
                    continue;
                }
                let eff = read_param(kb, &subst, param_type)?;
                // `unify_types` borrows the arg type (it is `A: TermView`), so no clone.
                if let Some(arg_ty) = param_to_arg_type.get(param_sym) {
                    // WI-20260904-34J8Z: taken ahead of the rule-6 step, as in the argument loops.
                    let before = solving.is_some().then(|| subst.clone());
                    // The slot's row as this call reads it, before the argument meets it —
                    // see the argument loops.
                    let at_slot = bound_arg(kb, &op.params, &pos_call_params, i, named_args)
                        .and_then(|_| {
                            callback_at_slot(kb, env, &mut subst, *param_sym, &eff, arg_ty)
                        });
                    // WI-20261130-PNDTK — A BINDER, so a constructed argument meets the slot as
                    // opened ([`CallOpening`]). Read as typed, a `nil` here bound the call's `?t`
                    // to the bare `Stk`, which every instance conforms to: `kr3(nil, nil, cons(h:
                    // 1, t: nil))` over `kr3[P](x: P, s: P.Val, t: P.Val) -> P.Val` returned a bare
                    // `Stk`, taken as a `Stk[T = String]` and failing at run time; a `[]` first
                    // left the next parameter unread, so the verdict hung on the order (MEASURED,
                    // review of this change).
                    let opened = opening.as_ref().and_then(|_| {
                        supplied_arg_type(kb, &op.params, &pos_call_params, i, bind_pos, named_args, bind_named)
                    });
                    let arg_ty = at_slot.as_ref().or(opened.as_ref()).unwrap_or(arg_ty);
                    // The row is the discharge inference's, as in the argument loops.
                    let slot = slot_at_argument_row(kb, &subst, &op, *param_sym, &eff, arg_ty);
                    let refused_from = subst.occurs_refusals.len();
                    let unified = unify_types(kb, &mut subst, arg_ty, slot.as_ref().unwrap_or(&eff));
                    refuse_no_finite_type(kb, &subst, unified, refused_from, fn_sym, *param_sym, span)?;
                    // Reported as the argument loops report (WI-20261105-MHF0B): a binder met
                    // only here was never learned — `lambda x -> put(bx, x)` over `put(b: Box,
                    // x: b.T)` kept `x` untyped, and `g("a")` loaded where `put(bx, "a")` is
                    // refused.
                    if let Some(before) = &before {
                        let site = ShapeSite { fn_sym, param: Some(*param_sym), span };
                        report_walk_solutions(kb, solving.as_deref_mut(), before, &mut subst, unified, site)?;
                    }
                    // The discharge inference reads the callback as this slot reads it: the
                    // argument loops deferred this parameter, and recorded it as written.
                    let pair = callback_pairs.iter_mut().find(|(p, _, _)| p == param_sym);
                    if let (Some(at_slot), Some(pair)) = (at_slot, pair) {
                        pair.2 = at_slot;
                    }
                }
                effective_param_types.insert(*param_sym, eff);
            }
            // WI-20261130-PNDTK — the arguments have said what they say, every binder of the
            // opened slots with them: a slot left unfixed closes back to what the construction
            // wrote there ([`CallOpening::close_unfixed`]), and each projection is read again at
            // what the call now holds. Read while its variable was still open, a member counted
            // as read: "if nothing fixes it, the member does not read at the call"
            // (kernel-language §8.7) went unenforced, and `tri(nil, [])` in `tri`'s own sort kept
            // the callee's `P.Val`, the body's own, and loaded and failed at run time (MEASURED,
            // review of this change). The return is read so too, below.
            if let Some(opening) = &opening {
                let callee = callee_variables(kb, &op, callee_parent_sort);
                closed_unfixed = opening.close_unfixed(kb, &mut subst, &callee);
                if closed_unfixed {
                    for (_, param_type) in &written_params {
                        if value_contains_projection(kb, param_type) {
                            read_param(kb, &subst, param_type)?;
                        }
                    }
                }
            }
        }
        // WI-20260929-0RP29: a PARAMETER type naming another parameter by value — a callback
        // row `f: (u: Int64) -> Unit @ Modify[p]` — is validated in the CALLER's names, as the
        // elimination above re-keys one beside a projection. Keyed on the projection alone, the
        // same callback was refused for `Modify[q]` over `apply(h, q, λ)` and admitted once an
        // unrelated `u: h.T` appeared beside it (MEASURED). The row is an EFFECT position, so it
        // takes the call's effect re-key — a field path's head, no placeless argument — as the
        // call's own `Modify[p]` does: variables alone left `apply(h.cell, λ)` refusing the
        // lambda's `Modify[h]`. ONE substitution per type: a type the elimination rewrote took
        // this re-key there; re-keying it again renamed a self-recursive call's labels twice,
        // its caller variables being the callee's own parameters (MEASURED). Any carrier: the
        // `denoted` gate keeps it off the >99% path, and a type the re-key leaves as it was is
        // kept.
        if !eff_rekey_map.is_empty() {
            for (param_sym, param_type) in &written_params {
                if effective_param_types.contains_key(param_sym)
                    || !view_bears_denoted(kb, param_type)
                {
                    continue;
                }
                let rekeyed = substitute_ref_syms_value(kb, param_type, &eff_rekey_map);
                if !views_structurally_equal(kb, &rekeyed, param_type) {
                    effective_param_types.insert(*param_sym, rekeyed);
                }
            }
        }

        // WI-329 (proposal 045 §5.6): HANDLER DISCHARGE. Placed here for the same reason
        // WI-705 states below — `subst` now carries the FULL instantiation from every
        // argument, which is exactly what makes a shared row tail's lower bound the union
        // of its constraints rather than whichever argument reached it first. Above the
        // signature check so a discharged tail is part of the instantiation that check
        // reads, and above `first_unconstrained_type_param` so a tail this solves is no
        // longer reported unconstrained. No-op unless the callee declares type params and
        // one of them is still unbound. Each slot is read as the call reads it
        // (`effective_param_types`) where the call made it so.
        if let Err(no_common) =
            infer_discharged_row_tails(kb, &mut subst, &op, &callback_pairs, &effective_param_types)
        {
            return Err(no_common.into_call_error(kb, fn_sym, span, env.written_as_an_operation_body()));
        }
        open_pattern_slots(kb, &mut subst, &op);

        // WI-705: reject a call whose SIGNATURE — the op's own effect row or any
        // arrow-typed param row — an instantiation has made UNINHABITABLE (`{X, -X}`,
        // present AND absent the same label). Placed HERE, after the arg-unify loops,
        // so `subst` carries the FULL instantiation — explicit `[E = {…}]` AND
        // argument/context inference alike — and BEFORE the per-arg
        // `validate_callback_effect_row` below, which may then assume an inhabitable
        // declared row and own only actual-vs-declared conformance. Covering the op's
        // own row plus every param row, actual-agnostically, subsumes WI-700's
        // eta-scoped per-arg self-contradiction reject (removed) AND catches the two
        // shapes it missed (an op's own row; a lambda callback). No-op unless an
        // instantiation actually bound a row-bearing type param.
        check_signature_self_contradiction(kb, &subst, &op, &effective_param_types, fn_sym, span)?;
        // WI-385: VALIDATE each argument against its declared parameter type.
        // The unify loops above pin type-parameters for INFERENCE and DISCARD
        // their boolean — so before this check a caller could pass an argument
        // of any type and the typer stayed silent (`f(x: Int) -> Int` called as
        // `f("hello")` loaded clean). Now that the arguments are synthesized and
        // the type-params bound, subtype-check each argument against its param
        // type — the ARGUMENT direction, peer to the RETURN direction WI-379 made
        // authoritative. GATED on `resolved_type_is_ground` for BOTH the
        // (subst-walked) arg type and param type: a polymorphic position (`add(a:
        // T, b: T)`, an inference-`?_` arg) stays unchecked so the spec-op
        // dispatch / return-conformance path settles it — only a concrete arg
        // against a concrete param can fail here. A param a prior argument GROUND
        // by inference (`f[T](a: T, b: T)` with `a:Int`) is then checkable, so a
        // contradicting `b:"x"` is still caught. Bail on an ill-typed call
        // (aggregating sibling mismatches) rather than building its return type.
        let mut arg_type_errors: Vec<TypeError> = Vec::new();
        // WI-408: bare-`T`-vs-`Option[T]` args accepted via some-coercion —
        // (child-index, declared Option type), materialized after the loops.
        let mut some_wraps: Vec<(usize, Value)> = Vec::new();
        // The parameters whose argument it wraps, for the second look ([`recheck_arguments_left_open`]).
        let mut wrapped_params: Vec<Symbol> = Vec::new();
        for (i, _) in pos_args.iter().enumerate() {
            if let Ok(ref arg_result) = pos_results[i] {
                // WI-374: validate against the param AS WRITTEN, not the
                // inference-expanded copy (see `written_params` above).
                // WI-1100: a `None` here is a SURPLUS argument — one that fills no
                // declared slot. It stays skipped, because the thing to say about it is
                // not a type mismatch; [`call_arity_error`] below reports the count, and
                // did not exist when this `get` was the whole of what a surplus argument
                // met.
                // WI-1104: …except the one surplus that IS type-checkable — a relational
                // goal's RESULT column, whose declared type is the operation's RETURN
                // rather than any parameter. Checked below beside the arity verdict that
                // admits it ([`relational_result_column`]), not here, because this loop
                // pairs arguments to PARAMETERS and that column fills none.
                if let Some((param_sym, param_type)) =
                    pos_call_params[i].and_then(|p| written_params.get(p))
                {
                    // WI-398: validate against the ELIMINATED type for a projection param
                    // (`s.cell.T` → `String`); the raw type for a non-projection param.
                    let param_type = effective_param_types.get(param_sym).unwrap_or(param_type);
                    // WI-440: the lacks/closed-row CHECKING direction for an
                    // eta'd callback argument (binder-aligned row validation).
                    // Runs FIRST: when both it and the generic subtype check
                    // would reject (e.g. a ground `@ {}` arrow), this one names
                    // the offending effect label, where the generic mismatch
                    // prints two identically-displayed arrow types.
                    if let Some(err) = validate_callback_effect_row(
                        kb,
                        env,
                        &subst,
                        fn_sym,
                        *param_sym,
                        param_type,
                        &pos_args[i],
                        &arg_result.ty,
                        span,
                    ) {
                        arg_type_errors.push(err);
                    } else {
                        match validate_arg_against_param(
                            kb,
                            &mut subst,
                            &arg_result.ty,
                            param_type,
                            span,
                            TypeErrorContext::OperationArgument {
                                op_name: fn_sym,
                                param: *param_sym,
                            },
                            Some(&arg_result.node),
                        ) {
                            ArgValidation::Ok => {}
                            ArgValidation::WrapSome { declared } => {
                                some_wraps.push((i, declared));
                                wrapped_params.push(*param_sym);
                            }
                            ArgValidation::Fail(err) => arg_type_errors.push(err),
                        }
                    }
                }
            }
        }
        for (i, (arg_name, arg_occ)) in named_args.iter().enumerate() {
            if let Ok(ref arg_result) = named_results[i] {
                // WI-374: validate against the param AS WRITTEN (see above).
                // WI-426: match the label to its param by name (not symbol identity).
                if let Some((param_sym, param_type)) =
                    match_named_arg_param(kb, &written_params, *arg_name)
                {
                    // WI-398: validate against the eliminated projection type (above).
                    let param_type = effective_param_types.get(param_sym).unwrap_or(param_type);
                    // WI-440: callback row check first — see the positional loop.
                    if let Some(err) = validate_callback_effect_row(
                        kb,
                        env,
                        &subst,
                        fn_sym,
                        *param_sym,
                        param_type,
                        arg_occ,
                        &arg_result.ty,
                        span,
                    ) {
                        arg_type_errors.push(err);
                    } else {
                        match validate_arg_against_param(
                            kb,
                            &mut subst,
                            &arg_result.ty,
                            param_type,
                            span,
                            TypeErrorContext::OperationArgument {
                                op_name: fn_sym,
                                param: *param_sym,
                            },
                            Some(&arg_result.node),
                        ) {
                            ArgValidation::Ok => {}
                            ArgValidation::WrapSome { declared } => {
                                some_wraps.push((pos_args.len() + i, declared));
                                wrapped_params.push(*param_sym);
                            }
                            ArgValidation::Fail(err) => arg_type_errors.push(err),
                        }
                    }
                }
            }
        }
        // WI-20260929-0RP29: the call as a dispatched override receives it — the arguments
        // wrapped as `some_wraps` says, the bracket — for both paths that type the override (the
        // WI-606 fallback below, and the dispatch arms' `dispatched_impl_effects_of`).
        let call_view = CallToOverride {
            env,
            pos_args,
            named_args,
            pos_params: &pos_call_params,
            pos_results,
            named_results,
            some_wraps: &some_wraps,
            bracket: &bracket_params,
            expected: expected.as_ref(),
            openings: call_openings,
        };
        // WI-426: named-argument COVERAGE (see `bind_call_arguments`, which
        // WI-783 shares with the function-VALUE call path so the two cannot drift).
        // WI-1100: and the ARITY verdict the same binding decides — every declared slot
        // filled exactly once, nothing outside the list ([`call_arity_error`]). Both are
        // read off ONE pairing of arguments to slots rather than from a second count.
        let mut binding = bind_call_arguments(
            kb,
            &op.params,
            pos_args.len(),
            named_args,
            fn_sym,
            "this operation",
            span,
        );
        arg_type_errors.append(&mut binding.label_errors);
        arg_type_errors.extend(call_arity_error(
            kb,
            &op.params,
            &binding,
            source_args,
            capture_param,
            fn_sym,
            pos,
            span,
        ));
        // WI-1104, the tolerance's other half: the column `call_arity_error` just
        // ADMITTED is the operation's RESULT, so it is checked like any argument —
        // against the RETURN. Nothing else in the language does: the goal's shape is
        // decided at resolution (`functional_relation_arity` /
        // `dispatched_relation_arity`, kb/resolve.rs), which reads the arity and never the
        // declared return, so `Desc.describe(leaf(), "not an int")` against `-> Int64`
        // loaded clean and answered nothing — a dead goal indistinguishable from one with
        // no solutions, which is exactly the deferral WI-1100 exists to remove.
        //
        // DECIDED HERE, COMPARED LATER, and the split is not tidiness. Which argument is
        // the result column is the arity verdict's own question and is answered once,
        // beside it. WHAT it must match is the return the call actually produces, which
        // does not exist yet: a projection return (`get(b: Box) -> b.T`) is discharged
        // against the receiver's argument type ~150 lines below (`proj_return_type`,
        // WI-376/WI-606). Comparing against `op.return_type` here instead was
        // review-found and MEASURED — `rule r() :- box(v: 3).get(3)` on `box(v: T)`,
        // a correct program, was refused with `expected b.T, got Int64`, a diagnostic
        // naming a type the author never wrote.
        //
        // BOTH READS ARE TOTAL, so neither is written as a case to skip (loud over
        // silent): `surplus_positional == 1` says `pos_args.len() == params.len() + 1`,
        // which puts the column at the last positional index; and `collect_arg_errors` at
        // the top of this function returned early on any `Err` argument, so every result
        // here is `Ok`. A miss would be a broken invariant, not an input.
        let result_column_type: Option<Value> = relational_result_column(&op.params, &binding, pos)
            .map(|col| {
                pos_results[col]
                    .as_ref()
                    .expect("WI-1104: every argument result is `Ok` past `collect_arg_errors`")
                    .ty
                    .clone()
            })
            .or_else(|| result_split.as_ref().map(|r| r.column.ty.clone()));
        // Proposal 069 §1.1: a shorter goal is a call, which a `Bool` operation answers; on
        // any other its result needs a column.
        if pos == NodePos::RuleBodyGoal && result_column_type.is_none()
            && !binding.leaves_a_parameter_unfilled()
        {
            arg_type_errors.extend(short_goal_without_result(
                kb,
                fn_sym,
                &op.params,
                &op.return_type,
                pos_args,
                named_args,
                span,
            ));
        }
        if !arg_type_errors.is_empty() {
            return Err(aggregate_errors(arg_type_errors));
        }
        // What the argument check read, for its second look ([`recheck_arguments_left_open`]).
        let checked_subst = subst.clone();
        // WI-408: materialize the recorded some-coercions — wrap each flagged
        // argument's typed node in a synthesized `some(...)` and reassemble
        // this apply from the new children. MUST run before any annotation
        // write (`classify` below): the rebuilt
        // node starts with fresh annotation cells. The parent reassembles in
        // turn from `TypeResult.node` (WI-283), and the root reaches the
        // stored body via `set_op_body_node`.
        // WI-426: when the call has NAMED args, rebuild the node with them
        // reordered into the callee's parameter order (also applying any
        // some-wraps), so eval's positional binding is correct. Falls back to
        // the some-wrap-only rebuild for a non-`Apply` node or when there are no
        // named args.
        let rebuilt_occ;
        let occ = if !named_args.is_empty() {
            match reorder_named_args_in_apply(
                kb,
                occ,
                &written_params,
                pos_args.len(),
                &some_wraps,
                pos_results,
                named_results,
            ) {
                Some(r) => {
                    rebuilt_occ = r;
                    &rebuilt_occ
                }
                None if some_wraps.is_empty() => occ,
                None => {
                    rebuilt_occ =
                        wrap_some_children(kb, occ, &some_wraps, pos_results, named_results);
                    &rebuilt_occ
                }
            }
        } else if some_wraps.is_empty() {
            occ
        } else {
            rebuilt_occ = wrap_some_children(kb, occ, &some_wraps, pos_results, named_results);
            &rebuilt_occ
        };

        // WI-376: discharge expression-carried type projections (`s.T` / `s.Self`) in
        // the declared return type — and any effect rows that carry one — by projecting
        // the RECEIVER param's argument type, resolved here where the arguments are
        // synthesized. Concrete member → the projected type (`List[Int].T = Int`); a
        // member the receiver's sort does not declare, or one it declares but the
        // receiver left unbound (a bare / abstract receiver) → loud `TypeError`. Only
        // ops that actually carry a projection (`op_has_projection`) run the rewrite.
        // WI-396: EFFECT-POSITION projection `effects s.E` rides this same loop — it
        // lowers to an `ExprCarried` (`type_expr_to_value`, once `infer_effects_row_-
        // requires` stopped strict-resolving the dotted name) and `project_type_member`
        // reads the `E` member off the receiver's type, threading the observation effect
        // row. `l.E` on a sort with no effect member is the same loud missing-member
        // error — `E` is never silently defaulted to pure (design §5).
        // WI-1063: WHOSE declaration `proj_return_type` came from. Normally the callee's, but
        // the WI-606 fallback below threads a CONCRETE OVERRIDE's return instead, and the
        // existential opening has to ask the §3 self question of that operation's sort, not of
        // the spec op the call named.
        let mut return_owner = fn_sym;
        // WI-20260929-0RP29: the threaded override's parameters with the spec's at their
        // positions — the guard σ below is extended through them. Empty unless it threaded.
        let mut impl_to_spec: HashMap<Symbol, Symbol> = HashMap::new();
        // A RETURNED ARROW'S EFFECT ROW TAKES THE CALL'S EFFECT RE-KEY: the variables AND a field
        // path's head (WI-506), as the call's own `Modify[p]` and a parameter's callback row do —
        // where the rest of the return keeps its paths ([`ArgPlaces::heads`]). Keyed to variables
        // only, `mk(h.c)` returned a callback still writing `mk`'s `p`, and `run2(h.c, mk(h.c))`
        // was refused against `Modify[h]` where `let c = h.c` then `run2(c, mk(c))` ran
        // (MEASURED: review 9). `None` without a head: the variables alone then. ONE substitution
        // with the return's own re-key, below and in the elimination: a second pass renamed a
        // self-recursive call's row twice (see [`rekeyed_return`]).
        let returned_rows: Option<HashMap<Symbol, Symbol>> = (!places.heads.is_empty()).then(|| {
            places
                .vars
                .iter()
                .chain(places.heads.iter())
                .map(|(k, v)| (*k, *v))
                .collect()
        });
        let (proj_return_type, proj_effects): (Value, Vec<Value>) = if op_has_projection {
            let ret_ctx = TypeErrorContext::OperationReturn {
                op_name: fn_sym,
                surface: surface_of(kb, occ, fn_sym),
            };
            // WI-459: pass the formal→argument value-reference map so a projection NEUTRAL
            // formed off a formal param is RE-KEYED to the caller's actual receiver (see
            // `project_expr_carried`).
            let arg_syms = (!places.vars.is_empty()).then_some(&places.vars);
            // WI-606: a body-less self-receiver spec op whose RETURN (and observation
            // effect row) is WRITTEN with path-dependent projections on the receiver
            // (`Stream.splitFirst -> …[B = Stream[T = s.T, E = s.E]]`, `effects {s.E}`)
            // does NOT eliminate those projections against a CONCRETE provider receiver
            // that realizes the spec's members only INDIRECTLY (`Mapped provides Stream[E
            // = {ES, EF}]` — no direct `.E` member on `Mapped`). The call value-dispatches
            // to that provider's own override, whose return + effects are projection-FREE
            // (`Mapped.splitFirst -> …[B = Mapped[…]] effects {ES, EF}`); thread THOSE —
            // exactly what a qualified static `Mapped.splitFirst(m)` computes — so a
            // destructured tail carries the concrete carrier (`rest : Mapped[…]`, not the
            // erased `Stream[…]`) and a downstream dispatch on it (`collect(rest)`) grounds.
            // Return AND effects fall back together (self-contained: the effect row stays
            // sound even on a dispatch arm that does not re-derive `dispatched_impl_-
            // effects`), and EITHER failing arms the fallback — an override threads an
            // effects-only projection (`touch(s: Sp2) -> Option[T = V] effects {s.E}`) as it
            // does a return one. A clean elimination (abstract self-receiver, or a provider
            // with a direct member) is unchanged; a genuine projection failure with no
            // concrete override stays the loud error.
            let cx = Discharge {
                arg_syms,
                denoted_syms: arg_syms,
                row_syms: returned_rows.as_ref(),
                arg_paths: Some(&arg_paths),
                wrapped: Some(&wrapped),
                selections: &selections,
                reading: Some(&this_instance),
                ..Discharge::new(&projection_receivers, call_receivers, &ret_ctx, span)
            };
            let eliminated = cx.eliminate(kb, &op.return_type).and_then(|rt| {
                let effs = op
                    .effects
                    .iter()
                    .map(|e| cx.eliminate(kb, e))
                    .collect::<Result<Vec<Value>, TypeError>>()?;
                Ok((rt, effs))
            });
            match eliminated {
                Ok(eliminated) => {
                    // WI-20261130-PNDTK — where the opening closed a slot, the return is read
                    // again as the parameters were: a member the call left unfixed does not read
                    // at the call. Kept, the callee's own `P.Val` left the call — read in the
                    // callee's sort as the body's own (MEASURED, review of this change).
                    if closed_unfixed {
                        let rt = ground_param_projections(kb, &subst, &eliminated.0);
                        if let Some(why) = UnreadProjection::find(kb, &subst, &rt)
                            .and_then(|unread| unread.why_unread(kb))
                        {
                            return Err(projection_type_error(&ret_ctx, span, &why));
                        }
                    }
                    eliminated
                }
                Err(e) => match concrete_override_threaded(
                    kb,
                    &op,
                    fn_sym,
                    self_recv_spec,
                    &call_view,
                    &subst,
                    arg_syms,
                    &eff_rekey_map,
                    span,
                )? {
                    Some(threaded) => {
                        // The spec's own type parameters as the threaded return pins them: its
                        // return, projections masked, describes the same result — so a `W` the
                        // override took from the caller's expected type (C6) is the spec's `W`
                        // too, as it is the qualified call's. Where the two returns agree whole,
                        // the whole agreement; where they do not, PER PARAMETER — each one still
                        // free takes what the threaded return says of it, as the override's own
                        // are read off a probe ([`override_at_call`], step 4). The two differ
                        // wherever the override returns its carrier for the spec's `Sp` (the
                        // WI-606 shape itself) or the spec's return holds a row-slot projection
                        // the mask keeps (`E = s.E`): committed only whole, a `W` beside either
                        // was "unconstrained" under an annotation that fixed it (MEASURED).
                        let masked = mask_projections(kb, &op.return_type);
                        let mut probe = subst.clone();
                        if unify_types(kb, &mut probe, &masked, &threaded.ret) {
                            subst = probe;
                        } else {
                            for (_, v) in &op.type_params {
                                let Var::Global(vid) = v else {
                                    continue;
                                };
                                let var = Value::Var(Var::Global(*vid));
                                if resolved_var(kb, &walk_view(kb, &subst, &var)).is_none() {
                                    continue;
                                }
                                let pinned = walk_type_deep_value(kb, &probe, &var);
                                if kb.collect_vars(&pinned).is_empty()
                                    && first_genuine_conflict_on(kb, &probe, &[*vid]).is_none()
                                {
                                    subst.bind_value(kb, *vid, pinned);
                                }
                            }
                        }
                        return_owner = threaded.impl_op;
                        impl_to_spec = threaded.impl_to_spec;
                        (threaded.ret, threaded.effects)
                    }
                    // No override to read: the spec's own signature, an effect row resting on
                    // a rigid read as the row it is ([`RowReading::RigidsFixed`],
                    // WI-20261020-NNQ1S). Its refusal is the first reading's.
                    None => {
                        let fixed = Discharge {
                            rows: RowReading::RigidsFixed,
                            ..cx
                        };
                        let eliminated = fixed.eliminate(kb, &op.return_type).and_then(|rt| {
                            let effs = op
                                .effects
                                .iter()
                                .map(|e| fixed.eliminate(kb, e))
                                .collect::<Result<Vec<Value>, TypeError>>()?;
                            Ok((rt, effs))
                        });
                        match eliminated {
                            Ok(eliminated) => eliminated,
                            Err(_) => return Err(e),
                        }
                    }
                },
            }
        } else {
            (op.return_type.clone(), op.effects.clone())
        };

        // WI-481: a value-in-type (denoted) reference to a callee PARAMETER inside the
        // RETURN TYPE — `eff_stream(p) -> Strm[T = Int64, E = {Modify[p]}]`, where `p`
        // is the param and `Modify[p]` is a denoted value-in-type effect carried IN the
        // return type's `E` binding — must be re-keyed to the caller's actual argument,
        // exactly as a declared `effects Modify[c]` label is (`pre_substituted` below).
        // The effect re-keying only touches `op.effects`; a value-in-type embedded in the
        // return type was never re-keyed, so the result type — and any `s.E` projection a
        // consumer reads off it — carried the CALLEE's param symbol. A correctly-declared
        // `effects {Modify[p]}` consumer was then rejected as undeclared because the
        // declared and incurred `Modify[p]` named DIFFERENT `p` symbols (caller's vs
        // callee's).
        //
        // Gate on the RETURN's own projection: a return that holds one was run through
        // `eliminate_type_projections` above, whose `Denoted` arm re-keys the value-in-type
        // via this same `places.vars` (so a MIXED return `Strm[T = s.T, E =
        // {Modify[p]}]` re-keys the `Modify[p]` there, alongside the projection — and a
        // δ-reduced projection NEUTRAL's receiver is left to that arm's surgical,
        // WI-459-aware handling rather than corrupted by a blanket `Ref`-sub here). A return
        // that holds none is passed through by that walk untouched — also when the op
        // projects elsewhere (`remix2(s: Strm, k: s.T, p: Producer) -> Strm[…, E =
        // {Modify[p]}]`, a projection in a PARAMETER), which a gate on `op_has_projection`
        // left bearing the callee's `p` — so re-key it here. A return the WI-606 fallback
        // threaded was re-keyed there, against the override's own parameters. A returned
        // arrow's row takes `returned_rows` in the same substitution, on either path.
        let proj_return_type =
            if return_owner == fn_sym && !value_contains_projection(kb, &op.return_type) {
                rekeyed_return(kb, &proj_return_type, &places.vars, returned_rows.as_ref())
            } else {
                proj_return_type
            };

        // WI-714: EVALUATE the `Concat[A, B]` type constructor in the return type. Its
        // operands are the per-call schemas — but they reach here as the op type params
        // `L`/`R` (or `r1.T`/`r2.T` projections) BOUND IN `subst`, not yet substituted into
        // the type, so WALK the return through `subst` first (resolving `Concat[A = L, B =
        // R]` to `Concat[A = nt1, B = nt2]`), then reduce to the merged named tuple. A
        // non-named-tuple operand or a field-name collision is a loud error. Universal
        // (keyed on the `Concat` sort, not the op), gated per-op on the DECLARED return
        // type actually writing `Concat`.
        // WI-727: `Without` (fix's schema drop) reduces at the SAME boundary as `Concat`
        // (join's merge) and `s.T`. An op's return writes at most one, so share the single
        // `subst`-walk (which substitutes the bound type params — `Drop = R`, the captured
        // record — into the type before the operands are inspected), then apply whichever
        // reduction the signature actually wrote. Each is universal (keyed on the sort, not
        // the op) and gated per-op on the declared return type.
        let (proj_return_type, held, brought) = if op_return_ctors.iter().any(|f| *f) {
            let ret_ctx = TypeErrorContext::OperationReturn {
                op_name: fn_sym,
                surface: surface_of(kb, occ, fn_sym),
            };
            // Share the single `subst`-walk (which substitutes the bound type params —
            // `Drop = R`, the captured record — into the type before the operands are
            // inspected), then apply each ctor the signature actually wrote, in family
            // order. WI-734: folded over `TYPE_CTORS` rather than an if-chain per
            // constructor, so a new ctor reduces here by construction.
            // WI-759: the reduction SITE — `FieldOf` reads its enclosing sort to decide
            // whether an `internal` field is projectable here (WI-369); the structural
            // members ignore it.
            let site = CtorReduceSite {
                sp: occ.span,
                span,
                // WI-977: the OPERATION's scope where there is one — see
                // `TypingEnv::referencing_scope`. Was `enclosing_sort()`, one scope out.
                scope: written_scope(kb, env, occ),
            };
            // A FIXPOINT OVER THE FAMILY, not one pass in array order — WI-20260818-YQB1Y,
            // and the reason it had to change is a REGRESSION the one-pass version caused.
            //
            // THE PROBLEM ONE PASS HAS: a ctor whose operand is another family member DEFERS
            // (a sibling reads as "not yet known" — WI-734), so if that inner member sits
            // LATER in `TYPE_CTORS` it reduces afterwards and the OUTER one is left unreduced
            // over a now-concrete operand nothing revisits. Whichever order is chosen, the
            // nesting in the other direction is the one that strands.
            //
            // MEASURED, BOTH DIRECTIONS, four lines of ordinary source each:
            //   * `Concat[A = Without[T = (a, b), Drop = (b)], B = (c)]`
            //   * `Without[T = Concat[A = (a), B = (b)], Drop = (b)]`
            // With `Concat` first the second loads and the first stalls; with `Without` first
            // the first loads and the second stalls. This ticket FIRST tried reordering to
            // `Without`-first, because its own composition is the first shape — and that
            // REGRESSED the dual, which had loaded clean. A fix that recurred one coordinate
            // over, caught in review. The reorder was reverted: `TYPE_CTORS` keeps its
            // original order and the fixpoint reduces both, which no order can do.
            //
            // WHY THIS IS NOW THE RIGHT CHANGE, when it was previously declined: a fixpoint
            // was written and measured before, and its ONLY stated blocker was
            // `wi776_one_collapse_diagnostic_test::concat_over_a_collapsed_without_still_-
            // stalls`, a tripwire pinning kernel-language.md's "`Concat`/`Without` are not
            // inverses at arity one" as a weighed and declined limit of the 1-collapse. 052
            // OQ5 option A retired that decision, so the tripwire is gone and its successor
            // (`yqb1y_concat_and_without_are_inverses_at_arity_one`) requires the opposite.
            //
            // TERMINATION rests on a monotone measure: no reduction ever INTRODUCES a family
            // ctor, so the set of ctor kinds present can only shrink, and `flags` (recomputed
            // from the reduced type) can only lose entries. The loop ends when it is empty or
            // when a pass leaves it unchanged.
            //
            // THE STOP CONDITION IS AN APPROXIMATION, stated rather than glossed: unchanged
            // FLAGS mean "no ctor kind was eliminated", which is not quite "nothing changed"
            // — a pass could in principle remove some `Concat` nodes and leave others. In
            // that case this breaks one pass early and leaves a residual, which is exactly
            // the PRE-fixpoint behaviour and fails loudly downstream (the CAVEAT on
            // `reduce_type_ctor`), never a wrong answer. It is not reachable from any shape
            // measured here, because `reduce_type_ctor` descends into bindings before
            // evaluating, so same-ctor nesting collapses within a single call and only
            // CROSS-member deferral survives a pass — and eliminating the member deferred on
            // is what clears its flag.
            //
            // `MAX_PASSES` is a backstop for a reduction that neither reduces nor stabilizes,
            // which would be a bug in a `TypeCtor`. It is a LOUD error rather than a silent
            // truncation, because a silently-stranded residual is the failure mode this loop
            // exists to remove.
            //
            // ARRAY ORDER STILL MATTERS, just far less: it decides how many passes a given
            // nesting costs, not whether it reduces. `MEMBERSHIP_CTOR` stays LAST for its own
            // reason — a stranded PREDICATE loses its assertion silently rather than
            // producing an unusable type, so it must see every computing member's result.
            const MAX_PASSES: usize = 16;
            let mut reduced = walk_type_deep_value(kb, &subst, &proj_return_type);
            let unreduced = reduced.clone();
            let held = vars_the_arguments_put(
                kb,
                &subst,
                pos_results
                    .iter()
                    .chain(named_results.iter())
                    .filter_map(|r| r.as_ref().ok())
                    .map(|r| &r.ty),
            );
            let mut flags = op_return_ctors;
            let mut passes = 0;
            while flags.iter().any(|f| *f) {
                passes += 1;
                if passes > MAX_PASSES {
                    return Err(projection_type_error(
                        &ret_ctx,
                        span,
                        &format!(
                            "internal: type-constructor reduction did not reach a \
                             fixpoint in {MAX_PASSES} passes over `{}` — a `TypeCtor` \
                             that neither reduces its operands nor leaves the type \
                             unchanged. Please report it.",
                            type_display_name_value(kb, &reduced)
                        ),
                    ));
                }
                for (cfg, wrote) in TYPE_CTORS.iter().zip(flags.iter()) {
                    if *wrote {
                        reduced = reduce_type_ctor(kb, &reduced, &ret_ctx, &site, cfg)?;
                    }
                }
                // Which ctors SURVIVED this pass. Recomputed from the reduced type rather
                // than tracked, because that is the same question the per-op gate asks and
                // there is one answer to it (`return_reducible_ctors`). Unchanged flags mean
                // every remaining ctor is stuck on an operand that is not yet known, so the
                // next pass would do exactly what this one did.
                let next = return_reducible_ctors(kb, &reduced);
                if next == flags {
                    break;
                }
                flags = next;
            }
            let brought = vars_a_reduction_brought(kb, &unreduced, &reduced, &held);
            (reduced, held, brought)
        } else {
            (proj_return_type, HashSet::new(), Vec::new())
        };

        // WI-1104 — the RESULT COLUMN of a functional-relation goal, compared against the
        // return it receives. The column was chosen at the arity verdict above (one owner
        // for "which argument is the result"); this is the first point at which the other
        // side of the comparison exists in the form the call actually produces —
        // projections discharged against the receiver (`s.T`, WI-376/WI-606), value-in-type
        // references re-keyed to the caller's arguments (WI-481), and the `Concat` /
        // `Without` family reduced (WI-714/WI-727). Above this it is still `b.T`, and
        // comparing against that spelling refused `rule r() :- box(v: 3).get(3)` — a
        // correct program — with `expected b.T, got Int64` (review-found, measured).
        //
        // Raised as its own `Err`: the sibling argument mismatches were aggregated and
        // returned ~200 lines above, so there is no longer a batch to join.
        if let Some(column_type) = &result_column_type {
            if let Some(e) =
                result_column_error(kb, &mut subst, column_type, &proj_return_type, fn_sym, span)
            {
                return Err(e);
            }
        }

        // WI-383 B (Modify provider-fact GROUND value bind): bind a still-FREE spec
        // value-param from the carrier's GROUND provider-fact binding
        // (`fact Box[T = IntCell, V = Int64]` ⟹ `Box.V := Int64`, the entity-resource
        // Modify tie). Runs HERE — AFTER the argument loops (so a param threaded by an
        // argument, e.g. Iterable's `Element` via the predicate, is already bound and the
        // still-FREE gate skips it; binding it EARLY regresses WI-424/441 effect-row
        // threading) and BEFORE expected-seeding (so the resource's declared value type
        // wins over the caller's `-> String` claim — the value-untied soundness hole the
        // Modify model names). The REF-shaped binding (`V ↦ Cell.V`) is already threaded
        // by `bind_spec_params_from_carrier_param` above; this closes only the
        // GROUND-valued case it skips.
        //
        // WI-20261122-CXR5B — from the provision at the carrier the CALL selects, where several
        // stand there: the bracket's provider, what `σ` holds, the type expected at the call
        // ([`select_provision_at_carrier`]); refused where they still disagree on what it
        // leaves free. One provision binds as before, so its binding still wins over `expected`.
        if let Some((spec_sort, carrier_sym, _recv_ty, view, carrier_pvid, _recv_arg_sym)) =
            &carrier_param_info
        {
            let call = CarrierCall {
                spec_sort: *spec_sort,
                carrier_sym: *carrier_sym,
                carrier_pvid: *carrier_pvid,
                view,
                at_carrier: &at_carrier,
                selections: &selections,
                expected: expected.as_ref(),
                result: &proj_return_type,
                fn_sym,
                span,
            };
            let view = select_provision_at_carrier(kb, env, &subst, &call)?;
            bind_ground_value_params_from_provider(kb, &mut subst, *spec_sort, &view);
        } else if self_recv_spec.is_none() {
            // A call holding no sort carrier, one of whose type-vars is a tuple or an arrow:
            // what it leaves free is read off the provisions at what it fixes (decision 1).
            if let Some(spec_sort) = impl_parent_sort_of_op(kb, fn_sym)
                .filter(|&s| spec_asks_provisions(kb, s) && spec_has_any_providers(kb, s))
                .filter(|&s| pinned_witness_for(kb, &selections, s).is_none())
                .filter(|&s| !op_requires_covers_call(kb, env, &subst, s))
                .filter(|&s| !env.enclosing_requires().iter().any(|r| same_sort_canonical(kb, r.required_sort, s)))
            {
                read_provisions_at_former_call(kb, &mut subst, spec_sort, fn_sym, span)?;
            }
        }

        // WI-270 / WI-379: now that the arguments have been synthesized,
        // consult the caller-side `expected` type via `op.return_type`. Running
        // it AFTER argument inference (it used to run before) makes it fill only
        // STILL-FREE type params: a param an argument already pinned resists the
        // override — the `unify_types` against the pinned slot fails for a
        // differing claim and its boolean is discarded — so a wrong declared
        // return no longer masks a contradicting argument
        // (WI-379 soundness gap (a)). A genuinely free param
        // (`empty() -> List[Elem]`, `term_as_entity[E] -> Option[E]`) is still
        // filled from `expected` (WI-270's legitimate case). The synthesized
        // `resolved_ret` is then checked against `expected` at the use site
        // (`check_operation_bodies` return check / let conformance), which is
        // what actually rejects the wrong declared return.
        //
        // WI-20260904-60143 — "BINDING NOTHING" IS WHAT THIS USED TO SAY, AND IT WAS NEVER
        // TRUE OF A COMPOUND `expected`. What resists the override is the PINNED SLOT, and
        // only it: `unify_types` walks it to its value and compares, so no rebind happens
        // there. Its SIBLINGS are a separate question — a still-free param in the same type
        // IS filled from an `expected` the pinned slot has already contradicted, and it stays
        // filled, because the relation does not roll back (see its "what survives a `false`"
        // note). The paragraph's conclusion is unaffected: what rejects a wrong declared
        // return is the use-site check on `resolved_ret`, not this unify's discarded boolean,
        // and that check still sees the contradicting slot. What changed is that the sibling
        // fills are now the SAME set however the `expected` type's slots were spelled.
        // A slot `expected` leaves out is a variable of this call, as a `?` written there is
        // (§8.1): `let c: Car = Mk.make[E = R]()` lets the dispatch fix `Car`'s row by the
        // bracket. Fresh per call, so two calls meeting one expected type are not tied.
        if let Some(exp) = &expected {
            let exp = expand_sorts_deep(kb, exp, SlotVar::Flexible);
            unify_types(kb, &mut subst, &proj_return_type, &exp);
        }

        // WI-20261001-80ZV8 — a SIBLING call the bracket, the arguments and `expected` left
        // at no other instance is at this one. BEFORE the clause-driven fill just below,
        // which declines a call that pinned any parameter: while WI-424 seeded a sibling
        // call first that fill never saw one open, and it still does not.
        place_sibling_call_at_callers_instance(kb, &mut subst, env, callee_parent_sort);

        // What is STILL free after the bracket, the arguments and `expected` is not decided by
        // a `requires` in scope: a receiver-less call that fixes none of its sort's parameters
        // is refused, naming the bracket ([`receiver_less_call_names_no_instance`]).
        if let Some(err) =
            receiver_less_call_names_no_instance(kb, env, &subst, fn_sym, &selections, span)
        {
            return Err(err);
        }

        // WI-1063 — OPEN the callee's existential return. A RETURN's unwritten sort
        // parameter is in POSITIVE position and is EXISTENTIALLY quantified: `operation
        // widen(…) -> Stream[T = Int64]` declares `∃E. Stream[T = Int64, E]`. The body PACKS
        // a witness (which is why `widen` loads, and why the mirror-image rewrite is NOT in
        // `check_operation_bodies` — see the block comment there), and EVERY USE OPENS: this
        // call's result is `Stream[T = Int64, E = ρ]` for a fresh rigid ρ, so a consumer that
        // demanded `E = {}` is refused HERE rather than at `widen`'s declaration.
        //
        // FRESHNESS PER OPENING IS THE SOUNDNESS, not an implementation detail — two calls
        // may genuinely return different rows, so one shared constant would relate them.
        // `UnwrittenFill::Anonymous` mints per slot per call and nothing names a ρ, which is
        // the correct reading of an UNNAMED existential: `docs/design/type-parameter-
        // scoping.md` §5's "erased" ("no consumer-side mechanism can soundly recover `l`'s
        // element or effect") is this opening said without the word.
        //
        // THE SAME WALK AS THE PARAMETER SIDE, under the other polarity, which is why it is
        // that function and not a second one: a parameter's unwritten slot is negative-
        // position and UNIVERSAL, so WI-1059/WI-1061 rigidify it in the BODY and leave it
        // flexible at a call; a return's is existential, so it stays as written in the body
        // and is rigidified at the CALL. One rule, two polarities — and the two sites now
        // differ only in [`SlotPosition`] and in the filler.
        //
        // AFTER the `expected` seeding above, deliberately. A slot the return leaves out —
        // a `?` written there is one (§8.1) — is width-ignored by `unify_parameterized_view`,
        // so seeding binds nothing there for the opening to discard. What forces the order is
        // that running the opening first would hand `unify_types` a rigid against the caller's
        // concrete demand, and a FAILED unify may leave `subst` marked contradictory for every
        // reader below.
        //
        // `return_owner`, not `fn_sym`: see its declaration above.
        //
        //
        // A RETURN A TYPE CONSTRUCTOR REDUCED (`FieldOf`, `Concat`, `Without`) keeps every
        // variable the ARGUMENTS put into it (`held`): `field_access(q, "l")` reduces to `q`'s
        // field type, and a variable there is the caller's, not an existential of the callee's.
        // Opened, `Pair.mk(1).l` read a list of a fresh rigid whatever the receiver's slot held,
        // so no annotation could say what it was (MEASURED: review 9 — every field read of an
        // open slot was rigid). A field DECLARED with a slot left out (`s: Stream[T = Int64]`)
        // or written `?` is still an existential, and is opened.
        //
        // WI-20261003-P1PVT — A FIELD READ OFF A STABLE VALUE PATH opens it to the path's own
        // projections (`h.s` is a `Strm[T = Int64, E = h.s.E]`), the path as the receiver
        // projections name it — a `let` alias read as what it names ([`open_existentials`]).
        // A field read's return is a `FieldOf` the reduction above computed, so a call whose
        // return no constructor reduced is no read and asks nothing more. The read is kept in
        // the body's record, off the receiver's type ([`PathOpenings`]): a slot nested in the
        // field's type is the one rigid every reading of the path takes.
        let read_path = (op_return_ctors.iter().any(|f| *f)
            && kb.try_resolve_symbol(dt::qualified(dt::FIELD_ACCESS)) == Some(fn_sym))
        .then(|| stable_receiver_path(kb, occ))
        .flatten()
        .map(|path| env.canonicalize_receiver_path(path));
        let read_holder = read_path.as_ref().map(|_| {
            pos_results
                .first()
                .and_then(|r| r.as_ref().ok())
                .map(|r| r.ty.clone())
                .expect("a field read's receiver is its first argument, typed (the errors returned above)")
        });
        let read_record = read_path.as_deref().and_then(ValuePath::of).zip(read_holder.as_ref());
        let proj_return_type = match open_existential_return(
            kb,
            return_owner,
            &proj_return_type,
            &held,
            &brought,
            read_path.as_deref().and_then(ValuePath::of),
            read_record.map(|(path, holder)| Recorded {
                openings: env.path_openings(),
                path,
                holder,
            }),
            occ.span,
            occ.owner,
        ) {
            Some(opened) => opened,
            None => proj_return_type,
        };

        // WI-20260829-W6JH0 — proposal 035 FORM (3): `Map[K = String, V = Int64].empty()`.
        // The receiver's bindings ARE this call's result type. 035 states it as "method
        // dispatch on it produces values typed at those bindings", and lists form (3)
        // beside form (1)'s `let m: Map[…] = Map.empty()` annotation and form (2)'s
        // inference as three spellings of one thing — so this is the annotation's rule,
        // reached from the receiver instead of from a binding occurrence.
        //
        // IT HAS TO BE THE RESULT AND NOT THE SUBSTITUTION, which is what the ticket's own
        // proposed fix ("unify the receiver's bindings against the sort's params for the
        // call") would have been, and it is why that fix was not taken. Binding the sort's
        // params in `subst` is ALREADY what the callee bracket does — `call_bracket_scopes`
        // includes the parent sort's params, so `Map.empty[K = Bool, V = Bool]()` reaches
        // `seed_op_type_args` and binds them — and it changes nothing, because `empty()
        // -> Map` returns the sort BARE and WI-1082 deliberately leaves a constructor's
        // self-sort return untied ("NO SELF PARAMETER, NO TIE"). MEASURED: that spelling
        // still accepts a `String` key. The binding has nowhere to land.
        //
        // GATED ON THE DECLARED RETURN BEING THE RECEIVER'S OWN SORT, so it speaks only
        // where the receiver is describing the value that comes back. `Map[K = …].size(m)
        // -> Int64` is untouched: its bracket is still checked for parameter NAMES at the
        // loader, but it makes no claim this arm can honour, and inventing one would be
        // reading `Map[…]` as the type of an `Int64`.
        //
        // AFTER the existential opening, so an opened rigid is what the receiver refines
        // rather than the other way round.
        //
        // IT MERGES, IT DOES NOT REPLACE, and a first cut got this wrong in a way worth
        // recording because the wrong version LOOKS right on the ticket's own row. Taking
        // the receiver's type verbatim discards every slot it does not write, and for a
        // callee whose return IS parameterized those slots hold what the ARGUMENTS just
        // determined: `Map.put(m, key, value) -> Map[K = K, V = V]` (WI-1082's self-tie)
        // has `V` pinned to `Int64` by the `1` in `put(Map.empty(), "a", 1)`, and a
        // receiver writing only `Map[K = String]` — a TRUE claim — deleted it, silencing a
        // real error one call out. MEASURED: `size(put(Map[K = String].put(Map.empty(),
        // "a", 1), "b", true))` went from 1 error to 0. A written type that is CORRECT
        // must never remove a check. So the receiver is unified INTO the declared return
        // and the resolved declared return is what comes back; the receiver's own type is
        // the result only where the declared return has no slots to carry (a bare
        // `SortRef`, which is `empty()` and the case this ticket is about).
        //
        // AND THE VERDICT IS READ. A receiver that CONTRADICTS what the call determined
        // (`Map[V = Bool].put(Map.empty(), "a", 1)`) is a fault the author wrote, and
        // discarding the failed unify made it load clean — the same measurement, other
        // polarity. It is reported here, at the receiver, because that is where the wrong
        // claim is; the arguments are not at fault and reporting against them would send
        // the author to the wrong line.
        //
        // A RECEIVER THAT NAMES THE CALLEE'S OWN SORT NAMES THE INSTANCE THE CALL IS AT, AND
        // SAYS NOTHING MORE OF THE RESULT. It has bound that sort's parameters for the call
        // already ([`seed_receiver_type_args`]), so a return that names them (`-> Self`) is
        // at the receiver's instance with nothing left to compare, and a return that does
        // not is the operation's own statement: `ints() -> Cell[V = Int64]` is a cell of
        // `Int64` at whatever instance it is called, and `empty() -> Cell` is some cell,
        // the operation's to choose. `Cell[V = String].ints()` and `Cell[V = Int64].empty()`
        // are then the calls `Cell.ints[V = String]()` and `Cell.empty[V = Int64]()` make.
        // Compared with such a return the receiver refused the call at its own return,
        // whatever used the result. An operation's OWN parameter in the return
        // (`make[A]() -> Opt[T = A]`) is not the sort's and the receiver does not fix it:
        // the arguments, the callee's bracket or the expected type do, as at any call.
        let proj_return_type = match call_recv_type_of(occ) {
            Some(rt)
                if matches!(
                    (type_head(kb, &proj_return_type), type_head(kb, rt)),
                    (TypeHead::SortRef(a), TypeHead::Parameterized { base: b })
                        | (TypeHead::Parameterized { base: a }, TypeHead::Parameterized { base: b })
                        if same_sort_canonical(kb, a, b)
                ) =>
            {
                // WI-20261001-89WZR: in the body's own terms, as the bracket's entries were
                // when they were bound ([`bracket_value_to_bind`]) — walked through this
                // call's σ as written, a parameter the receiver names would be read as the
                // CALLEE's, which the entries just bound.
                let rt = written_type_at_body_rigids(kb, env, rt);
                let declared_carries_slots = matches!(
                    type_head(kb, &proj_return_type),
                    TypeHead::Parameterized { .. }
                );
                let receiver_bound_the_call = match (type_head(kb, &rt), callee_parent_sort) {
                    (TypeHead::Parameterized { base }, Some(parent)) => {
                        same_sort_canonical(kb, base, parent)
                    }
                    _ => false,
                };
                let compared = !(declared_carries_slots && receiver_bound_the_call);
                if compared && !unify_types(kb, &mut subst, &proj_return_type, &rt) {
                    let actual = walk_type_deep_value(kb, &subst, &proj_return_type);
                    let surface = surface_of(kb, occ, fn_sym);
                    return Err(TypeError::TypeMismatch {
                        site: TypeError::here(),
                        span,
                        context: TypeErrorContext::OperationReturn {
                            op_name: fn_sym,
                            surface,
                        },
                        expected: rt,
                        // A DECLARED projection return against a declared receiver return:
                        // two signatures, no expression between them to denote anything.
                        quoted: None,
                        actual,
                    });
                }
                let merged = if declared_carries_slots {
                    &proj_return_type
                } else {
                    &rt
                };
                walk_type_deep_value(kb, &subst, merged)
            }
            _ => proj_return_type,
        };

        // Proposal 069 §2 steps 4–5 — a type parameter the bracket, the arguments, the
        // expected result and the receiver left unbound takes its declared default HERE,
        // where that inference is done and before anything below reads the parameter: the
        // effect row, a named requirement slot inferred at it, the return type and WI-270's
        // check, which then refuses only a parameter with no default. In a rule body too
        // (user, 2026-10-24).
        install_type_param_defaults(kb, &mut subst, &op);
        // 077 S3b, one `TypeValue` — and in an operation body, a type a `TypeValue` is needed
        // of, which nothing said, is `?`, the type not known ([`open_types_a_type_value_needs`]).
        let supplied = supplied_arg_pairs(kb, &written_params, &pos_call_params, pos_results, named_args, named_results);
        if !env.in_rule_body() {
            open_types_a_type_value_needs(kb, &mut subst, &op, callee_parent_sort, &proj_return_type, &supplied);
        }
        let left_open = supplied
            .into_iter()
            .map(|(p, declared, actual)| (p, effective_param_types.get(&p).cloned().unwrap_or(declared), actual))
            .collect();
        let refused = recheck_arguments_left_open(
            kb,
            &mut subst,
            &checked_subst,
            fn_sym,
            left_open,
            &wrapped_params,
            span,
        );
        if !refused.is_empty() {
            return Err(aggregate_errors(refused));
        }

        // Proposal 069 §1.1 / §3 — and a parameter the call leaves out takes its value
        // default, typed here, at the instance the call has fixed: the call is complete
        // before anything below reads it, so the dispatch, the requirement dictionaries and
        // eval see it at the declared arity.
        // Every reader of the call's arguments below reads the completed call: its
        // arguments in parameter order, a default's beside the written ones.
        let completed;
        let completed_params: SmallVec<[Option<usize>; 4]>;
        let (occ, pos_args, named_args, pos_results, named_results, pos_call_params): (
            &Rc<NodeOccurrence>,
            &[Rc<NodeOccurrence>],
            &[(Symbol, Rc<NodeOccurrence>)],
            &[Result<TypeResult, TypeError>],
            &[Result<TypeResult, TypeError>],
            &[Option<usize>],
        ) = match complete_defaulted_arguments(
            kb,
            env,
            occ,
            fn_sym,
            &op.params,
            &subst,
            (pos_results, named_args, named_results),
            result_split.as_ref().map(|r| &r.column),
            span,
        )? {
            Some(call) => {
                merge_effects_into(kb, &mut arg_effects, &call.effects);
                completed = call;
                completed_params = (0..completed.args.len())
                    .map(|i| (i < op.params.len()).then_some(i))
                    .collect();
                (
                    &completed.node,
                    &completed.args,
                    &[],
                    &completed.results,
                    &[],
                    &completed_params,
                )
            }
            None => (occ, pos_args, named_args, pos_results, named_results, &pos_call_params),
        };

        // An operation taken as a function value at a slot that held one of this call's
        // variables where it was typed is the lambda that calls it at the instance the call
        // has now fixed (kernel-language §5.4): its dictionaries are built at that slot as σ
        // reads it ([`attach_held_arguments`]).
        if let Some(w) = solving.as_deref_mut() {
            attach_held_arguments(kb, w, &subst, [pos_results, named_results])?;
        }

        // Proposal 073 §2 — the parameters as this call's σ reads them, now complete: what the
        // instance pass converts each argument to (`List.append(cars, [s])` with `s: Sp` puts
        // each `Car` of `cars` at `Sp`).
        let call_params: Vec<(Symbol, Value)> = op
            .params
            .iter()
            .map(|(name, ty)| (*name, resolve_type_deep_value(kb, &subst, ty)))
            .collect();
        // An argument whose call left a slot of its result open is said by the parameter it
        // meets ([`HeldCall`]): as this call's σ reads it, and as the call's other arguments
        // alone read it — the open value bound the parameter's variable first where it came
        // first (`foldLeft(rows, Map.empty(), add)`, whose `Acc` the function's type says).
        if let Some(w) = solving.as_deref_mut().filter(|w| w.holds_calls()) {
            let mut args: Vec<(&TypeResult, &Value)> = Vec::new();
            for (i, r) in pos_results.iter().enumerate() {
                if let (Ok(r), Some((_, declared))) =
                    (r, pos_call_params.get(i).copied().flatten().and_then(|p| op.params.get(p)))
                {
                    args.push((r, declared));
                }
            }
            for ((name, _), r) in named_args.iter().zip(named_results) {
                if let (Ok(r), Some((_, declared))) = (r, match_named_arg_param(kb, &op.params, *name)) {
                    args.push((r, declared));
                }
            }
            let waits = holds_a_call_within;
            // Each argument that does not wait, unified with its parameter. The boolean is not
            // read: an arrow argument's unify answers `false` on its binders' names
            // (`add(acc, name)` at `(acc: Acc, x: T) -> Acc`) where its bindings say `Acc`. A
            // type this misreads is held to the call typed again at it, which refuses it.
            let mut others = Substitution::new();
            for (r, declared) in &args {
                if !waits(w, &r.node) {
                    unify_types(kb, &mut others, *declared, &r.ty);
                }
            }
            let mut said: Vec<(Rc<NodeOccurrence>, Vec<Value>)> = Vec::new();
            for (r, declared) in &args {
                if waits(w, &r.node) {
                    let at = vec![
                        resolve_type_deep_value(kb, &subst, declared),
                        resolve_type_deep_value(kb, &others, declared),
                    ];
                    said.push((Rc::clone(&r.node), at));
                }
            }
            say_held_in_tails(kb, w, &said)?;
        }
        occ.set_call_params(call_params.into());

        // Apply param-name substitution to op.effects (WI-209), then
        // walk each through `walk_type_deep` so type-var bindings from
        // arg-unification propagate into nested positions in the effect
        // (e.g. `Stream.head`'s `effects E` → `Error` once `vid_E` is
        // bound by the receiver's argument). Skip the
        // param-name walk when no var_ref args were seen.
        let pre_substituted: Vec<Value> = if eff_rekey_map.is_empty() {
            proj_effects.clone()
        } else {
            proj_effects
                .iter()
                .map(|e| {
                    // WI-459: a PROJECTION-bearing effect (`s.E`) was already eliminated
                    // AND re-keyed surgically by `eliminate_type_projections` (its Neutral
                    // branch re-forms the projection off the CALLER's argument). A blanket
                    // `Ref`-substitution here would WRONGLY re-key a δ-REDUCED projection
                    // receiver: the self-recursive `count(rest)` grounds `s.E` to the
                    // enclosing `count.s.E`, whose receiver IS the callee formal `s` — so
                    // the blanket map (`s ↦ rest`) would corrupt it to `rest.E` (exactly the
                    // ticket's "undeclared effect: s.E, body's s.E = rest.E"). Re-key only
                    // the GROUND effect labels (`Modify[c]` → `Modify[s]`, WI-209), which
                    // carry no projection and which the surgical pass never touches.
                    if value_contains_projection(kb, e) {
                        e.clone()
                    } else {
                        substitute_ref_syms_value(kb, e, &eff_rekey_map)
                    }
                })
                .collect()
        };
        // Walk each effect through `walk_type_deep` so arg-unification bindings
        // propagate, then FLATTEN any element that resolved to a concrete effect-
        // ROW wrapper. WI-375: `effects E` with E bound to a WRITTEN
        // `effects_rows(…)` — from a producer's `Stream[E = {…}]` return threaded
        // into a `Stream` parameter's row slot by argument unification —
        // resolves to the row WRAPPER as a single effect element. Decompose it to
        // its present labels (+ open tail) so the effect machinery (propagation,
        // the pure-context check in `check_operation_bodies`, the WI-365 close
        // below) sees flat labels, not the wrapper as one opaque effect (which
        // rendered as a spurious `undeclared effect: {empty_row}`). A bare label
        // (`Modify[c]`) or an unbound row var (the WI-365 concrete-carrier path,
        // closed below) is not an `EffectsRows` head and passes through unchanged.
        // WI-539 (proposal 050 "operation call" modification rule, `requires`
        // half): check the callee's VALUE preconditions against Γ at the call
        // site. A `requires` value-goal (`neq(b, 0)`) is an OBLIGATION — it must
        // be positively PROVED from Γ + ground evaluation + KB via the same
        // `prove_from_gamma` bridge guard discharge uses, but at the OPPOSITE
        // polarity: a guard DROPS on a refutation, a precondition must be PROVED,
        // and an unproved one (incl. one that flounders over a symbolic argument)
        // is undischarged — a loud error, never a silent pass (048 §"Discharge is
        // constructive refutation"; the obligation sits on the safe side). Only
        // VALUE goals are checked here — spec/typeclass requires (`Spec[C=T]`,
        // `EffectsRuntime[…]`) have a `Sort` head and are dispatched / coverage-
        // checked elsewhere (WI-343 / WI-325), never proved from Γ.
        //
        // WI-557 / WI-602: the precondition check is primarily an OP-BODY call-site
        // obligation. A rule body is SLD/relational — no call-site Γ and no
        // imperative Hoare semantics — so a precondition over a SYMBOLIC rule-body
        // variable legitimately FLOATS (an unconstrained Γ over a symbolic arg) and
        // must NOT raise: pre-WI-557 it raised a spurious `UnsatisfiedPrecondition`
        // that `dispatch_calls_in_occ`'s `Err(_)` arm swallowed, leaving the dot
        // UNDISPATCHED. But a GROUND-REFUTED precondition in a rule body
        // (`guarded(_, 0)` ⇒ `neq(0, 0)` false) is a DEFINITE violation, not a
        // float, and IS raised exactly as an op body would — the rule-body gate is
        // refutation-aware (WI-602), not the unconditional skip WI-557 first shipped
        // (the WI-067/WI-292 polarity: act on a DECIDED obligation, never on an
        // UNDETERMINED one). Op-body checking (`in_rule_body()` false) raises on ANY
        // unproved precondition, unchanged.
        // WI-862 — SPLIT FIRST, CLASSIFY SECOND. `is_value_precondition_clause` reads a
        // clause's HEAD, and the loader lowers several comma-separated goals on ONE
        // clause as a single `conjunction(g1, …, gn)` (`convert_written_clauses`). So a
        // MIXED clause — `requires neq(a, 0), lo: Ord[T = Int64]`, the shape WI-840's
        // overloaded list makes ordinary — presents the head `conjunction`, which is not
        // a `Sort`, and the whole thing was classified a value precondition and PROVED
        // as one goal. That proves the spec half from Γ, which the comment above says
        // never happens ("spec/typeclass requires … are dispatched / coverage-checked
        // elsewhere, never proved from Γ").
        //
        // IT PASSED ONLY BY ACCIDENT, and 058 §4 removed the accident: `fact Ord[T =
        // Int64]` put a raw `Ord[T = Int64]` in the RULE INDEX, so the spec conjunct
        // resolved as an ordinary SLD goal and the conjunction proved. Migrating that row
        // to `provides` — which files a provision and no fact — left the same conjunction
        // unprovable, and a TRUE precondition (`neq(7, 0)`) started reporting
        // `UnsatisfiedPrecondition`. MEASURED: `anthill query 'Ord[T = Int64]'` answers 1
        // solution under the `fact` spelling and NO SOLUTIONS under `provides`, while
        // `neq(7, 0)` answers 1 under both.
        //
        // `clause_conjuncts` is the existing owner of the split and its doc already
        // names this hazard from the other side; it was simply not reached here.
        let value_reqs: Vec<Value> = op
            .requires
            .iter()
            .flat_map(|c| clause_conjuncts(kb, c))
            .filter(|c| is_value_precondition_clause(kb, c))
            .collect();
        // WI-20261126-7BJGQ: a host that vouches for this call's value preconditions has
        // decided them on the values it passes (`Interpreter::call_assuming_requires`), so the
        // call is typed as if each were established — a caller outside the language takes
        // them on itself, where a body establishes them by a guard, a prior `ensures` or a
        // fact. Nothing else is skipped: a requirement over a spec is no value goal. Which
        // calls that reaches — the operation the host names and the defaults spliced into
        // its call, not one a rewrite reaches — is the field's doc
        // ([`TypingEnv::vouch_for_preconditions_of`]).
        if !value_reqs.is_empty() && !env.vouches_for_preconditions_of(kb, fn_sym, occ) {
            let req_sigma =
                build_call_guard_sigma(kb, &op.params, &pos_call_params, pos_args, named_args);
            let in_rule_body = env.in_rule_body();
            for clause in &value_reqs {
                // WI-9PGCM — σ_TYPE BEFORE Γ. A `requires` clause may name a variable
                // bound in the callee's PARAMETER TYPE, not among its value parameters:
                // `send(body: Text[L = ?l]) requires flows_to(?l, Public)`. The call
                // decides that variable by TYPE UNIFICATION — `send(fetch())` with
                // `fetch() -> Text[L = Untrusted]` binds `?l := Untrusted` in `subst`
                // — and `req_sigma` cannot carry it: σ maps a param SYMBOL to an
                // argument term, and `?l` is no parameter (1FKR2 subtracts the
                // `requires` source from the bound-variable set for exactly that
                // reason, so the clause's own variables are the empty set there — the
                // binding lives in the argument's type and nowhere else).
                //
                // LEAVING IT UNBOUND DID NOT MERELY MISS THE LABEL — IT PROVED THE
                // OBLIGATION. `prove_from_gamma` RESOLVES the goal, so a free `?l`
                // is witnessed EXISTENTIALLY: `flows_to(?l, Public)` succeeds with
                // `?l := Public` off the unrelated `flows_to(Public, Public)` fact,
                // discharging the clause at EVERY call regardless of the argument.
                // MEASURED at `e8efefa9` (`docs/measurements/guardians/d2c_callsite.
                // anthill` loaded clean with `flows_to(Untrusted, Public)` absent, and
                // DELETING `flows_to(Public, Public)` made the CONTROL call fail too —
                // proof that the discharge never depended on the argument at all).
                //
                // The same `subst` walk the declared EFFECTS take a few lines below
                // (`walk_type_deep_value` on each `pre_substituted` element): a
                // `requires` goal is likewise a term whose type-level variables the
                // call has decided, and this is their one substitution owner.
                let clause = walk_type_deep_value(kb, &subst, clause);
                // UNDETERMINED ⇒ FLOAT (WI-067 / WI-292: act on a DECIDED obligation,
                // never on an undetermined one). A FLEX variable surviving σ_type is one
                // no caller has bound and no later pass has solved, and deciding it here
                // by absence would be a verdict about the fact table rather than about
                // this call.
                //
                // A RIGID ONE IS NOT UNDETERMINED — WI-K88TN, and it is the reversal of
                // what this block first shipped. The comment here used to justify the
                // float by "deciding it here by absence would refuse every label-
                // polymorphic wrapper (`relay(t: Text[L = ?m]) = send(t)`)", and that
                // OVERSTATED ITS POPULATION: under the rigid reading the refusal reaches
                // only a polymorphic operation that calls a CONSTRAINED one without
                // declaring the constraint. `?m` is universally quantified in this body
                // (`rigidify_unwritten_sort_params`: "Inside the body it is therefore
                // rigid; at a CALL it is flexible again"), so `flows_to(?m, Public)` here
                // is `∀m. flows_to(m, Public)` — decided, and false — and the repair is
                // the one `requires` line the declaration owes. That obligation still
                // belongs on the ENCLOSING operation's contract; what changed is that the
                // contract must be WRITTEN rather than silently dropped.
                //
                // Γ IS WHAT DISCHARGES THE WRITTEN ONE, and it is why the seed below the
                // gate is not optional: `relay`'s own `requires flows_to(?m, Public)` is
                // an ASSUMPTION inside its body (proposal 050's Hoare reading), assumed
                // into Γ₀ by `op_requires_gamma` under the same `op.rigidify` this clause
                // was walked through, so producer and consumer name the same skolem. The
                // ordering trap the ticket named is real and is what this block's shape
                // answers: the `continue` runs BEFORE `precondition_proved`, so a Γ₀ seed
                // ALONE would change nothing — the rigid clause has to reach the prover,
                // and splitting the gate is what lets it.
                //
                // ASKED BEFORE σ_value, DELIBERATELY: at this point the only variables
                // present are the CALLEE's own, so a CALLER-introduced symbolic
                // argument — WI-539's "flounders ⇒ unproved ⇒ error" case, and WI-602's
                // rule-body float — is untouched by this gate and keeps its own rule
                // below. A value parameter is `var_ref(name: Ref(p))` (WI-552), a
                // functor and not a variable, so an ordinary `requires neq(b, 0)` never
                // reaches this `continue`.
                //
                // A MIXED CONJUNCT FLOATS WHOLE, and that is the answer rather than an
                // oversight. `clause_conjuncts` splits the comma list, but ONE goal may
                // name both an undecided type variable and a value parameter —
                // `requires in_range(?l, b)` — and there is no half of an atom to judge
                // separately: with `?l` undecided the atom is undecided, whatever `b`
                // is. Nor is a guarantee being given up. Before this change the same
                // goal went to the resolver with `?l` free, so it PASSED whenever any
                // label at all had a witness and raised only when none did — a verdict
                // about the fact table, not about this call. Floating it says the one
                // true thing. What a decided-VIOLATED mixed conjunct would deserve is a
                // constructive refutation under a free variable, which `refute_guard`
                // does not do and which WI-K88TN did NOT change: it split the gate on
                // rigid-vs-flex, so a conjunct still carrying a FLEX var floats exactly
                // as before. A mixed conjunct whose only variables are RIGID is now
                // decided, which is the same rule as the unmixed case and needs no
                // separate reading — `∀m` binds every occurrence of `?m` in the atom.
                if value_carries_undecided_var(kb, &clause) {
                    continue;
                }
                if precondition_proved(kb, flow, &req_sigma, fn_sym, &clause) {
                    continue;
                }
                // Unproved. In an op body that alone is the WI-539 violation. In a
                // rule body only a ground REFUTATION is (a float is skipped — WI-602).
                if !in_rule_body || precondition_refuted(kb, flow, fn_sym, &req_sigma, &clause) {
                    // REPORT THE CLAUSE AS JUDGED — both substitutions, in the order
                    // the check applied them — so the diagnostic names the bindings
                    // that refuted it rather than the declaration's variables:
                    // `flows_to(Untrusted[], Public[])`, not `flows_to(?l, Public[])`,
                    // which says only that some label failed. σ_value goes on top of the
                    // σ_type walk already done above; a parameter with no clean
                    // argument twin survives it, and the diagnostic quotes it in SOURCE
                    // spelling (`TermPrinter::quoting_source`), as the `c` its author
                    // wrote rather than the loader's `var_ref` wrapper.
                    let judged = substitute_ref_terms(kb, &clause, &req_sigma.terms);
                    // WI-K88TN: a surviving RIGID is what says a DECLARATION is owed
                    // rather than a fact at this call — the same question the gate above
                    // asked, read at the other end. Asked on `judged` and not on the
                    // pre-σ_value clause because σ_value cannot introduce or remove a
                    // rigid (it maps value params to argument terms), so the two agree
                    // and this is the one already in hand.
                    //
                    // WHICH rigid decides WHICH repair, and a missing enclosing operation
                    // falls to the witness case rather than to a fallback: with no
                    // signature in scope there is likewise nothing to declare it on, so
                    // that message is the true one there too.
                    let kind = match clause_rigid_kind(kb, env, &judged) {
                        None => PreconditionFailure::AtCallSite,
                        Some(ClauseRigids::HasWitness) => {
                            PreconditionFailure::UndischargeableWitness
                        }
                        Some(ClauseRigids::AllParams) => match env.enclosing_op() {
                            Some(enclosing) => {
                                PreconditionFailure::UndeclaredInWrapper { enclosing }
                            }
                            None => PreconditionFailure::UndischargeableWitness,
                        },
                    };
                    let err = TypeError::UnsatisfiedPrecondition {
                        span,
                        op: fn_sym,
                        clause: judged,
                        kind,
                    };
                    // WI-20260830-JM7A8: RECORDED, NOT RAISED, wherever a drainer is
                    // installed — see [`TypingEnv::deferred_preconditions`]. Raising
                    // aborts this call before its effect row is built, and the op
                    // boundary then reports the precondition INSTEAD OF an undeclared
                    // effect the same call incurs, not beside it. The two are
                    // independent — a proof obligation over the KB and a row the body
                    // incurs — so both are owed. The remaining clauses are NOT judged
                    // (`break`, exactly where the `return` stood): a call reported one
                    // unsatisfied precondition before this change and reports one now.
                    match env.defer_precondition(err) {
                        None => break,
                        Some(err) => return Err(err),
                    }
                }
            }
        }
        // WI-067 (proposal 048 §"Typer delta" / 050 consumer 2): does the callee
        // carry any guarded effect element `L :- G`? Computed once so the >99% of
        // calls whose callee declares no guarded effect pay nothing — neither the
        // call substitution σ nor the per-atom refutation runs.
        // Scan under the REAL `subst` (not an empty one): a guarded atom can sit
        // behind a row-tail var that arg-unification bound to a guarded row
        // (WI-375 threaded-row path), and is revealed only through `subst` — the
        // same `subst` the per-effect discharge below walks with.
        let op_has_guarded = pre_substituted
            .iter()
            .any(|e| !collect_guarded_atoms(kb, &subst, e).is_empty());
        // The call substitution σ: callee param ↦ the actual argument's goal-term
        // twin (a literal `5`, a threaded `Ref(b)`). Applied to a guard before
        // refutation, so `div(a, 5)`'s `eq(b, 0)` becomes the ground `eq(5, 0)`.
        // (Every argument, a threaded variable as much as a literal: a guard's operands
        // are binder references, `var_ref(name: b)`, which the parameter rename upstream
        // does not touch. σ is applied to a copy for the refutation only, so an atom the
        // call keeps still names the callee's own parameters — why a function value's row
        // carries its label and not the atom (`make_arrow_value`). An argument with no
        // clean twin is absent — its param stays symbolic and the guard flounders,
        // conservatively kept.)
        let guard_sigma: CallSigma = if op_has_guarded {
            let mut sigma =
                build_call_guard_sigma(kb, &op.params, &pos_call_params, pos_args, named_args);
            // WI-20260929-0RP29: effects the WI-606 fallback threaded are the OVERRIDE's, and a
            // guard's operands are binder references (`var_ref(name: d)`) the parameter rename
            // does not touch — so the override's parameters, aligned with the spec's by
            // position, take the spec parameters' σ entries. Without them an override's guard
            // was never refuted and the call was refused an effect it does not incur.
            for (impl_p, spec_p) in &impl_to_spec {
                sigma.alias(*impl_p, *spec_p);
            }
            sigma
        } else {
            CallSigma::default()
        };
        let mut substituted_op_effects: Vec<Value> = Vec::new();
        // WI-20260823-4GBQV: the first `Modify` this call incurs over a parameter whose
        // argument names no place ([`placeless_modify`]) — read off the callee's OWN atom
        // (`proj_effects`, before the re-key) and only where the guard discharge below kept it.
        let mut leak: Option<PlacelessModify> = None;
        let keys = if places.placeless.is_empty() { None } else { ModifyKeys::new(kb) };
        // One element per declared atom, in order: the pairing below reads `pre_substituted`
        // as the re-keyed twin of `proj_effects`.
        debug_assert_eq!(pre_substituted.len(), proj_effects.len());
        for (e, own) in pre_substituted.iter().zip(&proj_effects) {
            // Deep-walk to propagate arg-unification bindings into nested effect
            // positions, then `walk_value_to_resolved` to SURFACE a top-level var
            // bound to a `Value::Node` — the term-deep walk stops at non-`Term`
            // bindings (walk_type keeps the var; its doc names `walk_term_to_
            // resolved` as the surfacing helper), so a written row threaded via
            // `bind_value` (WI-375, the `E = {Modify[c]}` path) would otherwise
            // leak as `?_`. The compose keeps the deep walk (for nested term vars)
            // and adds the recursive Node surface (chained var→…→Node bindings).
            //
            // GROUNDED (`resolve_type_deep_value`, the reading `resolved_ret` takes): an
            // `ExprCarried` (`effects s.E`, WI-396) was eliminated when `proj_effects` was
            // built above, but a type-parameter `RigidProjection` (`effects {P.E}` under
            // `requires Strm[C = P]`) is read here, off the carrier the arguments fill `P`
            // with — `g(mem)` incurs the `E = {Error}` of `Mem`'s provision
            // (WI-20261103-JGW88). Read through pure σ it stayed `P.E`, the callee's
            // own name, and every caller was refused "undeclared effect: P.E" (MEASURED).
            // A `P` only a later step fixes (a self-receiver spec op's carrier binding,
            // below) is not read here: such a call is charged its override's row
            // ([`effects_of_pinned_call`]).
            let deep = resolve_type_deep_value(kb, &subst, e);
            // One the carrier's provisions do not read is refused as a parameter's is,
            // naming the requirement to write it in — not left in the caller's row under the
            // callee's name ("undeclared effect: P.E" in a caller that has no `P`).
            if let Some(why) =
                UnreadProjection::find(kb, &subst, &deep).and_then(|unread| unread.why_unread(kb))
            {
                return Err(projection_type_error(
                    &TypeErrorContext::OperationEffects { op_name: fn_sym },
                    span,
                    &why,
                ));
            }
            let walked = walk_value_to_resolved(kb, &subst, deep);
            // WI-329 (handler discharge): the callee's declared element may itself be a
            // ROW rather than a label. A handler's result row is written `effects {Rho}`
            // — a bare row VARIABLE — and this call site is exactly where arg-unification
            // BOUND that tail to the residual (`{Modify[Res], Clock}` after `Error` is
            // dropped). The walk above therefore resolves the element to a BARE
            // `EffectExpression` (`merge(present(…), …)`), which carries no
            // `effects_rows(…)` wrapper and so missed the flatten below and was pushed
            // WHOLE as a single "label". That malformed atom is invisible at the op
            // boundary — `explode_incurred_effect_row` re-explodes it there (WI-441) — and
            // the LAMBDA arrow builder now reads its elements the same way, but it used
            // to wrap each one in `present(label = …)`, minting `present(label = merge(…))`.
            // That is what made a NESTED handler fail: the inner discharge's residual became
            // one opaque label in the enclosing lambda's row, and the outer handler's
            // callback-row check rejected it. Flatten the bare form here, at the
            // producer, so every reader of this flat atom list sees atoms.
            // The bare form is read through the view on whatever carrier the walk left it
            // — an entity spine where a tail is bound to an occurrence row among them
            // ([`wrap_bare_effect_expr_as_row`]'s doc). The pre-CTD6D `.flatten()` here
            // declassified any other carrier back to a plain atom, silently undoing this
            // very flatten.
            let before = substituted_op_effects.len();
            // A guard is a clause of the operation whose row this is — the override the WI-606
            // fallback threads, where it threads one — and is refuted as typed in its signature.
            let incurred = push_effect_with_guard_discharge(
                kb,
                flow,
                &subst,
                return_owner,
                &guard_sigma,
                op_has_guarded,
                walked,
                &mut substituted_op_effects,
            );
            hold_call_to_guarded_row(
                kb,
                env,
                flow,
                &guard_sigma.terms,
                &substituted_op_effects[before..],
                fn_sym,
                span,
                spec_row.guarded_refusals(),
            )?;
            if let (true, None, Some(keys)) = (incurred, &leak, &keys) {
                leak = placeless_modify(kb, keys, &op.params, own, &places.placeless);
            }
        }
        // WI-20260823-4GBQV: a `Modify` over a parameter whose argument names no place has
        // nothing to be re-keyed onto — refuse here, against the caller's own expression,
        // rather than letting the callee's parameter name travel into the caller's row.
        // AFTER the guard discharge deliberately: an atom the guard drops was never incurred,
        // so refusing it earlier would refuse a correct program (measured — `touch(mk(),
        // false)` under a refuted `{Modify[c] :- eq(flag, true)}` loads clean). Held, as the
        // guarded-row verdict above is, where a pin may replace the row ([`SpecRowVerdict`]).
        if let Some(leak) = leak {
            spec_row.hold_placeless(placeless_modify_refusal(kb, fn_sym, &leak, span))?;
        }
        // `mut`: a concretely-dispatched self-receiver spec op closes its
        // polymorphic effect row at the carrier below (WI-357).
        let mut effects = merge_effects(kb, &substituted_op_effects, &arg_effects);

        // WI-1094 (058 §3.4) — a NAMED requirement slot nobody bound is INFERRED, into
        // the substitution and therefore into `resolved_ret` below, so the choice rides
        // in the constructed value's type and every later bracket-less call reads it
        // back through σ. ABOVE the walk deliberately, and above
        // `selections_from_slot_bindings` too: this call's OWN dictionary build then
        // sees the inferred binding as an ordinary tier-1 pin, which is what makes the
        // answer compose instead of being re-derived per call. Its other half refuses
        // the ERASED slot, so it must also sit above every early return below — the
        // discipline WI-839 recorded for `check_selection_bindings`.
        infer_named_slot_bindings(
            kb,
            &mut subst,
            &op,
            fn_sym,
            &env.enclosing_dict_chain().clone(),
            env.param_rigids(),
            &selections,
            env.enclosing_op(),
            span,
        )?;

        // Resolve return type deeply so `Option[T = Var(vid_T)]`
        // collapses to `Option[T = Term]` once `vid_T` is bound. WI-341:
        // carrier-agnostic walk (the return type is a `Value`). `mut`: a
        // concretely-dispatched self-receiver spec op re-walks it below once
        // the carrier pins the spec's element params (WI-357).
        // WI-20261001-80ZV8: …and a parameter of the callee's sort the call left unfixed
        // fills no slot of that sort ([`leave_unfixed_slots_open`]); the two re-walks
        // below read the result the same way.
        let result_type = |kb: &mut KnowledgeBase, subst: &Substitution, declared: &Value| {
            let resolved = resolve_type_deep_value(kb, subst, declared);
            leave_unfixed_slots_open(kb, subst, callee_parent_sort, resolved)
        };
        let mut resolved_ret = result_type(kb, &subst, &proj_return_type);

        // WI-270: every declared op type-parameter must be pinned by
        // some combination of: explicit `[bindings]`, caller-side
        // `expected`, or argument unification. If a type-param's Var
        // is still unbound after all that, the call would silently
        // produce a `Var(?T)`-bearing return type; surface this as a
        // named diagnostic so the user can fix it by writing
        // `op[T = …](…)` — or, for a parameter the member sugar minted,
        // which no bracket names, by what the message says of it
        // (`unconstrained_type_param_text`). Replaces the WI-269 Phase D
        // silent-drop marker.
        //
        // WI-622: this is an OP-BODY call-site obligation (it lets the caller
        // recover the concrete return shape via a `let`-annotation / return
        // position). A rule body is relational and `dispatch_calls_in_occ` types
        // the dot with `expected: None`, so a return-only type-param has no
        // call-site pin here — but it is NOT a violation: SLD resolution unifies
        // the param against the goal context, or it stays a harmless phantom on a
        // value-less return-only param. Unlike the WI-602 precondition case there
        // is no DEFINITE sub-case to still raise on (see the `rule_body_dispatch`
        // field doc), so skip the whole check in rule-body context — mirroring how
        // WI-557/602 scoped the sibling value-precondition obligation.
        if !env.in_rule_body() {
            if let Some(open) = first_unconstrained_type_param(kb, &subst, &op) {
                if let Some(none) = no_constructor_the_call_fits(
                    kb, &subst, &op, open, expected.as_ref(), &constructor_args, fn_sym, span,
                ) {
                    return Err(none);
                }
                return Err(unconstrained_type_param_error(
                    kb, &subst, fn_sym, open, span,
                ));
            }
        }

        // Proposal 062 — the instances of sorts with goals this call makes, now that `subst`
        // holds what it binds the callee's type parameters to.
        if sorts_declare_goals(kb) {
            check_call_sort_goals(kb, &subst, &op, span)?;
        }
        // Proposal 077 S3b.6b++ — and what it binds them to held to the parameters the callee
        // relies on, once every body is typed ([`note_typer_only_call`]).
        note_typer_only_call(kb, env, &subst, fn_sym, span, occ.span.source)?;
        // WI-20261124-H31PJ — and what it binds the callee's effect-row parameters to, held to
        // their `EffectsRuntime` anchor, which holds no slot (proposal 073 §6.3).
        check_call_effect_rows(
            kb,
            &subst,
            env.param_rigids(),
            &op.type_params,
            fn_sym,
            callee_parent_sort,
            RequirementUse::Call,
            span,
        )?;

        // WI-272's per-call-site type-argument STAMP (`set_resolved_type_args`) was
        // written here, and WI-20260921-28TAT removed it with the channel it fed. What
        // it recorded — what each of the callee's `[T_i]` resolves to at THIS call — is
        // now carried by the requirement channel wherever it is still needed: a value
        // read of a rigid dispatches through its `TypeValue` slot (WI-20260919-N31XX),
        // and the reify boundary reads the type the dictionary
        // `Error.reify requires TypeValue[T = T1]` supplies names (proposal 071).

        // WI-844 (058 §5.3 / §4.7): a NAMED requirement slot IS a type parameter, so
        // the chosen provider rides in the TYPE — and an argument carrying that type
        // says which as plainly as a bracket does. Read here, where `subst` is
        // complete, and BEFORE the validation below, so a type-carried pin is judged
        // by exactly the check a written one is.
        let selections = selections_from_slot_bindings(kb, &subst, &op, fn_sym, selections, span)?;
        // A spec operation's call that names its witness and leaves the spec's carrier open is at
        // the carrier that witness's provision writes ([`bind_carrier_the_witness_says`]).
        if let Some(spec) = (!selections.is_empty())
            .then(|| lookup_spec_op_dispatch(kb, fn_sym).or_else(|| defaulted_spec_op_parent(kb, fn_sym)))
            .flatten()
        {
            if let Some(witness) = pinned_witness_for(kb, &selections, spec) {
                if bind_carrier_the_witness_says(kb, &mut subst, spec, witness) {
                    resolved_ret = result_type(kb, &subst, &proj_return_type);
                }
            }
        }

        // WI-20260921-3G1YT — the slot source of the held route, for every
        // classification block below: the spec instances this clause's guards declare
        // ([`held_spec_views`]).
        //
        // HERE, and not at the top of this function, because this statement is the
        // lowest point that dominates all of them — everything above returns before any
        // dictionary is built, so a call that builds none pays nothing. Both halves read
        // it: the SORT half through [`build_concrete_dispatch_dict`] and the OP half
        // through [`OpSupplyCtx::held`].
        let held_views = held_spec_views(kb, env);

        // WI-841 (058 §4.4 check 1, binding-precise half): judge every selection
        // against the GOAL it will be applied to, now that argument unification has
        // filled `subst`.
        //
        // Here rather than at each consumer: a slot is served by one of THREE routes
        // (the parent sort's dictionary, the spec-op dispatch, or — for an op-scoped
        // `requires` — the operation's own slot), and only the first two have a place
        // to complain from.
        //
        // And ABOVE the classification blocks below rather than after them, because
        // several of them RETURN: the WI-444 defaulted-spec-op carrier-override path
        // is one, and MEASURED, a wrong-bindings pin on such a call loaded clean when
        // this ran later. Placing it before every early return is the same discipline
        // WI-839's own review had to adopt — refuse above the returns, do not
        // enumerate them.
        check_selection_bindings(kb, &subst, fn_sym, &selections, span)?;

        // WI-365 (call-side): a self-receiver spec op WITH a default body
        // (`Stream.collect` / `takeN`) is consumed as a NORMAL op —
        // `lookup_spec_op_dispatch` (body-less only) returns `None` for it, so
        // the WI-357 carrier element/effect threading in the dispatch block
        // below never runs. When such an op is consumed on a concrete carrier
        // (a `List` walked as a `Stream`), its `effects E` row variable — the
        // enclosing sort's own effect param — stays an unbound `?_` (a provider
        // fact cannot bind an effect parameter; effects aren't expressible as
        // type arguments — WI-301), spuriously surfacing as `undeclared effect:
        // ?_` at a pure consumption site (`length(collect([1,2,3]))`). Thread
        // the element from the carrier and close the row the same way the
        // body-less path does. (The element usually already threads via
        // argument unification binding the sort param; the effect-close is the
        // load-bearing part and is NOT gated on the bind, so a pure carrier
        // still closes `E` even when the element bound separately.)
        if lookup_spec_op_dispatch(kb, fn_sym).is_none() {
            if let Some(spec_sort) = self_receiver_spec_sort(kb, &op, fn_sym) {
                if let ReceiverCarrier::Concrete(recv) = receiver_carrier(
                    kb,
                    &op,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                ) {
                    if bind_spec_params_from_carrier(
                        kb,
                        &mut subst,
                        &op,
                        spec_sort,
                        recv.sort,
                        &pos_call_params,
                        named_args,
                        pos_results,
                        named_results,
                    ) {
                        resolved_ret = result_type(kb, &subst, &proj_return_type);
                    }
                    effects = closed_op_row(
                        kb,
                        env.param_rigids(),
                        &substituted_op_effects,
                        &arg_effects,
                    );
                }
            }
        }

        // WI-444: a DEFAULTED spec op (has its own body, so
        // `lookup_spec_op_dispatch` returned `None` and the body-less dispatch
        // block below is skipped) consumed on a CONCRETE carrier that declares
        // its OWN member backing the op must dispatch to that member —
        // typeclass default-method semantics (defaults fill GAPS, they do not
        // SHADOW). Statically PinNow to the carrier op, surfacing its real
        // effects (the WI-453 pattern — an override may incur an effect the
        // spec's default did not). The concrete carrier comes from whichever
        // shape `receiver_carrier` / `carrier_param_info` already classified:
        // the self-receiver (`collect(s: Stream)`) or carrier-param
        // (`size(c: C)`) form. A carrier WITHOUT an override classifies nothing
        // and falls through to run the default body. A call on an ABSTRACT receiver
        // runs the member of the instance the value is (proposal 073 §2), not an
        // override chosen from the value.
        //
        // WI-1042 — "defaulted spec op" is [`defaulted_spec_op_parent`], the gate this
        // block OWNS and two other sites ask ([`dot_member_dispatch_decision`]'s
        // defaulted leg, [`call_dispatch_shape`]'s rule-body walk trigger). It stood here as
        // `lookup_spec_op_dispatch(..).is_none() && spec_op_parent_sort(..)`, which asks
        // one question twice: `lookup_spec_op_dispatch` IS `spec_op_parent_sort` plus the
        // body-less test (and, since WI-20261011-RM247, the data-sort one).
        //
        // THE PRECONDITION THAT MAKES THE SWAP SAFE HERE, because the gate's body test is
        // STRICTER than the one it replaces (see its doc): this whole block is inside
        // `if let Some(mut op) = lookup_operation_info_full(kb, fn_sym)`, so `fn_sym` has
        // an `OperationInfo` by construction and the two readings coincide. Move this
        // block out of that bind and they stop coinciding.
        //
        // COST, corrected by this ticket's own review: the frame still reaches
        // `type_params_of_sort` FOUR times per defaulted-spec-op call
        // (`lookup_spec_op_dispatch` above, `self_receiver_spec_sort` beside it, this
        // gate, and `lookup_spec_op_dispatch` again at the body-less block below). It
        // was FIVE; collapsing the rest is a memo question (WI-1011), not a gate one.
        // The 51 µs O(|symbols|) figure that made those four matter is WI-954's — that
        // call is an owner-scope read now.
        // A static operation that owes no instance ([`static_call_owes_no_instance`]) is the
        // spec's own and reads nothing of one: it is applied as its body, at any type, and no
        // route below is asked of it.
        if let Some(spec_sort) = defaulted_spec_op_parent(kb, fn_sym)
            .filter(|&spec| !static_call_owes_no_instance(kb, fn_sym, spec))
        {
            // WI-20261013-50ZMN — A CALL THAT TWO NAMED REQUIREMENTS OF THE ENCLOSING
            // DECLARATION BOTH ANSWER IS REFUSED HERE, as a body-less operation's is
            // ([`read_requirement_by_name`]). Left to the routes below it loaded, the
            // sole-clause gate declining to direct it, and ended
            // `AmbiguousSpecOpDispatch` where it ran (MEASURED: `Mon.twice(a)` under
            // `requires Plus: Mon[T]`, `requires Times: Mon[T]`).
            //
            //
            // AND A CALL THAT NAMES ONE IS READ THROUGH IT — `Plus.twice(a)` — by the
            // deferral a sole requirement gets ([`defer_defaulted_call_to_slot`]): the
            // member of the dictionary's own provider where it has one, and this body
            // where it has not, entered with that dictionary either way.
            if read_requirement_by_name(kb, env, occ, &subst, spec_sort, fn_sym, &selections, span)? {
                stamp_spec_op_supply(
                    kb,
                    env,
                    occ,
                    fn_sym,
                    &subst,
                    &selections,
                    &projection_receivers,
                    &held_views,
                    span,
                )?;
                return Ok(TypeResult {
                    ty: resolved_ret,
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }
            // WI-1027 moved the two-shape rule (and WI-608's abstract-spec exclusion)
            // into [`statically_pinned_carrier`], shared with the body-less guard.
            // A concrete carrier with no SUPPLIER at all yields an empty
            // `carrier_override_suppliers` list (WI-1010 — it is no longer route 1
            // alone) and defers at the gate below anyway.
            // `receiver_carrier` answers `NotApplicable` by itself when there is no
            // self-receiver param — `self_receiver_spec_sort` IS `spec_op_parent_sort`
            // plus that same param lookup, and `spec_sort` is that parent here — so a
            // `match self_recv_spec` wrapper around it would be a third gate that only
            // LOOKS authoritative.
            let recv_carrier = receiver_carrier(
                kb,
                &op,
                spec_sort,
                &pos_call_params,
                named_args,
                pos_results,
                named_results,
            );
            // A CALL THAT NAMES ITS WITNESS (`Mk.viaRecv[Mk = W2](a(n: 9))`, WI-20261003-FFY4R)
            // runs that witness's instance: its member where it writes one, this body where it
            // does not, entered with the instance, whose dictionary the body's own calls read
            // (proposal 073 §3). Nothing the carrier finds decides it — neither the carrier's own
            // member nor another witness's, nor the provision at the carrier — and a witness with
            // no instance at the call's types is refused here. MEASURED before: the bracket was
            // refused, "unknown type-param"; read only where the carrier is known, a call at a
            // carrier writing its own member ran that member, and one at a rigid was refused as
            // missing the requirement its sort declares.
            if pinned_witness_for(kb, &selections, spec_sort).is_some() {
                let op_qn = kb.qualified_name_of(fn_sym).to_string();
                let op_short_sym = kb.intern(short_name_of(&op_qn));
                let goal = sort_goal_from_subst(
                    kb,
                    &subst,
                    spec_sort,
                    statically_pinned_carrier(kb, &recv_carrier, None, Some(spec_sort)),
                );
                let sigma = SigmaCtx {
                    subst: &subst,
                    param_rigids: env.param_rigids(),
                };
                let (outcome, tree) = resolve_at_goal(
                    kb,
                    &goal,
                    op_short_sym,
                    env.enclosing_requires(),
                    Some(&sigma),
                    pinned_selection_for(kb, &selections, spec_sort),
                    env.sub_goal_requires(),
                );
                let (target, tree) = match (outcome, tree) {
                    (DispatchOutcome::Unique(target), Some(tree)) => (target, tree),
                    (DispatchOutcome::NoMatch { unmet }, _) => {
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet,
                        })
                    }
                    (DispatchOutcome::Ambiguous(tie), _) => {
                        return Err(TypeError::DispatchAmbiguous {
                            span,
                            op: fn_sym,
                            tie,
                            in_rule_own_term: env.in_rule_own_term(),
                        })
                    }
                    (DispatchOutcome::Unsupplied(refusal), _) => {
                        return Err(refusal.type_error(fn_sym, span, None))
                    }
                    (other, _) => unreachable!(
                        "a goal the call names its witness for is resolved at that witness or \
                         refused (`resolve_at_goal`), not {other:?}"
                    ),
                };
                // Where the witness's own member reads requirements of its own sort, which a
                // dictionary of the spec carries no slot for, the member is entered as a
                // supplier the carrier finds is, with its own sort's dictionary.
                let (target, with_instance) =
                    defaulted_call_target(kb, spec_sort, fn_sym, &tree, span)?.unwrap_or((target, false));
                if target != fn_sym {
                    effects = effects_of_pinned_call(
                        kb,
                        flow,
                        target,
                        None,
                        &op,
                        &call_view,
                        &subst,
                        span,
                        RowAtPin {
                            arg_effects: &arg_effects,
                            spec_row: &mut *spec_row,
                            before: effects,
                        },
                    )?;
                }
                classify_pin_or_apply_within(
                    kb,
                    occ,
                    fn_sym,
                    target,
                    env.enclosing_sort(),
                    with_instance.then_some(tree),
                    Some(&OpSupplyCtx {
                        subst: &subst,
                        caller_requires: env.enclosing_frame_chain(),
                        param_rigids: env.param_rigids(),
                        selected: &selections,
                        enclosing_op: env.enclosing_op(),
                        param_arg_types: &projection_receivers,
                        held: &held_views,
                    }),
                )?;
                return Ok(TypeResult {
                    ty: resolved_ret,
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }
            // Proposal 073 §2 — a defaulted operation called on a value of an abstract type runs
            // the receiver instance's operation, its member or this body, as the call runs.
            if matches!(recv_carrier, ReceiverCarrier::Abstract | ReceiverCarrier::NotApplicable)
                && env.in_evaluated_body()
            {
                if let Some(abstract_sort) = instance_receiver_sort(
                    kb,
                    &op,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                )
                .and_then(|abstract_sort| Some((abstract_sort, instance_member(kb, abstract_sort, fn_sym)?)))
                {
                    let (abstract_sort, member) = abstract_sort;
                    occ.set_classification(CallClass::OnInstance {
                        spec_op_sym: fn_sym,
                        abstract_sort,
                        member,
                    });
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret,
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            // Where the arguments are silent, what the call's own bracket or expected type
            // bound the carrier parameter to. An argument-pinned carrier still wins. A
            // requirement of the spec in scope — the caller's, or that of the sort a rule is
            // written in — answers what the bracket leaves open, and no provision is read in its place
            // (`Tagger[Out = Int64].code()` under `requires Tagger[C = A, Out = Int64]`).
            let pinned =
                statically_pinned_carrier(kb, &recv_carrier, carrier_param_sym, Some(spec_sort));
            let carrier_from_bracket = pinned.is_none();
            let requirement_in_scope =
                carrier_from_bracket && requirement_of_spec_in_scope(kb, env, spec_sort);
            let carrier = pinned.or_else(|| {
                carrier_the_call_binds(
                    kb,
                    &subst,
                    spec_sort,
                    &recv_carrier,
                    carrier_param_sym,
                    &op.params,
                    requirement_in_scope,
                )
            });
            // WI-1093: the SELF-RECEIVER half alone, which is what
            // `dispatch_spec_op_cached` discriminates on — the carrier-param shape rides
            // in the per-call `subst` instead, so passing it here would put it in the goal
            // TWICE. Same reading as the body-less block's `carrier_sym`, and named the
            // same way there.
            let self_recv_carrier =
                statically_pinned_carrier(kb, &recv_carrier, None, Some(spec_sort));
            // An interface member with no carrier the call pins is dispatched by the provider
            // at its carrier, through the dictionary a condition of the clause reads.
            // …and one that names no carrier at all (`Desc.dflt()`, over `dflt() -> Int64`), in a
            // rule body whose clause supplies no instance of the spec, is refused, as its
            // body-less twin is ([`open_defaulted_call`]).
            if carrier.is_none() && !requirement_in_scope {
                if let Some(refusal) = open_defaulted_call(kb, env, &held_views, fn_sym, spec_sort, span) {
                    return Err(refusal);
                }
            }
            if carrier.is_none()
                && env.clause_supplies_requirements(pos_args, named_args)
                && defaulted_member_owes_an_instance(kb, spec_sort)
            {
                dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                // Read at the one requirement of the spec the rule's sort writes, which the
                // citation's dictionary is ([`bind_params_the_requirement_says`]).
                if matches!(
                    occ.clause_condition(),
                    Some(ClauseCondition::SortRequires { .. })
                ) {
                    if let Some(requirement) = env
                        .rule_domain()
                        .and_then(|domain| the_one_requirement_of(kb, domain, spec_sort))
                    {
                        if bind_params_the_requirement_says(kb, env, &mut subst, &requirement) {
                            resolved_ret = result_type(kb, &subst, &proj_return_type);
                        }
                    }
                }
            }
            // WI-20261126-QG6ZR — A CARRIER AN ARGUMENT PINS DOES NOT DECIDE A CALL ONLY THE
            // CALLER'S REQUIREMENT ANSWERS ([`requirement_alone_answers_call`]): over `G { sort X =
            // ?  requires Sp[A = X, B = Int64]  operation g(xs: List[T = X]) = Sp.count(xs, 1) }`
            // the call is at `Sp[A = X, B = Int64]`, which no provision answers and the
            // requirement does. It is deferred to the requirement, as a call no carrier is
            // classified for is (below); read at the carrier `1` pins, a witness's member was
            // pinned for every `X` (MEASURED: `G.g([w(n: 1)])` ran `W.count`, written for
            // `Other`'s lists, beside `W`'s own `Sp[A = W, B = Int64]`).
            let requirement_answers = carrier.is_some()
                // A self-receiver is its own provider's value, and its member is the call's.
                && matches!(recv_carrier, ReceiverCarrier::NotApplicable)
                && env.in_evaluated_body()
                && requirement_alone_answers_call(
                    kb,
                    env,
                    &subst,
                    spec_sort,
                    fn_sym,
                    &selections,
                    self_recv_carrier.clone(),
                );
            let carrier = if requirement_answers { None } else { carrier };
            if let Some(carrier_sym) = carrier.as_ref().map(|c| c.sort) {
                // A parameter a bracket leaves unwritten is the one the provisions answering
                // the rest say ([`bind_params_the_provisions_say`]): `Pc[C = Bag].both()` is
                // at `Bag`'s provision of `Pc`, which says its `Element` — for the instance,
                // for the operation's own `requires` read at it, and for the result. A carrier
                // an argument pins says them itself (`bind_spec_params_from_carrier`).
                if carrier_from_bracket
                    && !requirement_in_scope
                    && bind_params_the_provisions_say(kb, &mut subst, spec_sort)
                {
                    resolved_ret = result_type(kb, &subst, &proj_return_type);
                }
                let op_qn = kb.qualified_name_of(fn_sym).to_string();
                let op_short_sym = kb.intern(short_name_of(&op_qn));
                // WI-1010: the impl may arrive by ANY of the three supply routes,
                // not just the carrier's own member — a WI-431 instance fact's
                // op-valued binding fills the same gap and must win over the
                // default for the same reason. See [`carrier_override_suppliers`].
                let mut cands =
                    carrier_override_suppliers(kb, spec_sort, carrier_sym, fn_sym, op_short_sym);
                // WI-20260926-Y6ZCD: found by the carrier at the spec's carrier parameter, a
                // supplier answers only where its provision binds the call's other carriers
                // ([`supplier_answers_at`]); with none left, the provision at the call's types
                // decides below, as at a carrier that supplies nothing.
                if !cands.is_empty() {
                    let arg_carriers = call_arg_carriers(
                        kb,
                        &op.params,
                        &pos_call_params,
                        pos_results,
                        named_args,
                        named_results,
                        &subst,
                    );
                    if let Some(carriers) = call_carriers(kb, fn_sym, spec_sort, |i| {
                        arg_carriers.get(i).copied().flatten()
                    })
                    .filter(|c| c.at_several_parameters)
                    {
                        cands.retain(|s| {
                            supplier_answers_at(
                                kb,
                                spec_sort,
                                fn_sym,
                                op_short_sym,
                                carrier_sym,
                                s,
                                &carriers,
                            )
                        });
                    }
                }
                // WI-20261126-QG6ZR: and a witness's member or a provision's binding answers
                // only where a provision ANSWERING THE CALL supplies it — the provisions at
                // what the call fixes (decision 1), every type-var of the spec and inside a
                // parameter's type too, as the resolver matches them ([`supplier_answers_goal`]).
                if cands.iter().any(|s| !matches!(s.route, SupplyRoute::Own)) {
                    let sigma = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    let goal =
                        sort_goal_from_subst(kb, &subst, spec_sort, self_recv_carrier.clone());
                    let rows: SmallVec<[RuleId; 4]> =
                        collect_provides_candidates(kb, &goal, Some(&sigma))
                            .iter()
                            .map(|c| c.row)
                            .collect();
                    let answering = AnsweringProvisions::of_rows(kb, spec_sort, &rows);
                    cands.retain(|s| {
                        supplier_answers_goal(kb, spec_sort, fn_sym, op_short_sym, s, &answering)
                    });
                }
                // WI-1012 — a TIE on a STATICALLY CONCRETE carrier is refused HERE, at
                // load. WI-1010 left it to eval, which costs three things: `anthill check`
                // passes on a program the interpreter will refuse; a tie in a branch that
                // never runs never reports; and on the SLD path the refusal degrades to
                // SILENCE, because `resolve.rs`'s bridge residualizes
                // `AmbiguousSpecOpDispatch` to `None` and the enclosing rule just stops
                // answering (MEASURED: the rule below answered `[]`, and the program loaded
                // clean). Everything the diagnostic needs is in hand at the moment this
                // declines to pin — the span, the carrier and the route-rendered candidate
                // list — so declining silently was a fallback, not a deferral.
                //
                // Eval's read STAYS and shares this wording: this block fires only on a
                // concrete carrier, so an abstract-spec receiver still needs the late
                // refusal.
                //
                // WI-1042 — the CONDITION is [`arbitrate_defaulted_supplier_tie`], shared with
                // the dot spelling ([`dot_member_dispatch_decision`]) so one program cannot
                // be refused through `Desc.describe(x)` and accepted through `x.describe()`.
                // It takes the slice this arm already computed, so the pin below still walks
                // the suppliers once. Read its doc for why the count is bare here and
                // clause-narrowed in the body-less sibling.
                //
                // REACH — WI-1076 CLOSED THE LIMIT THIS PARAGRAPH USED TO RECORD, and took
                // the decision it demanded. It used to read: the refusal can only fire on
                // the CARRIER-PARAM shape (`describe(x: T)`), because for a SELF-RECEIVER
                // spec (`head(s: Stream)`) `provision_carrier_sort` filed every provision
                // under the spec's FIRST TYPE PARAM — `Stream`'s `T`, the element — so no
                // route-2/3 supplier reached such a carrier and `cands` never held two
                // (WI-450's carrier-as-artifact limit, 058 §12). It warned that closing it
                // would "silently widen a LOAD refusal over the stdlib's largest
                // defaulted-op family; it must be a decision taken there, not a side
                // effect."
                //
                // THE DECISION, taken deliberately and measured: the refusal now reaches
                // the self-representing shape too, and that is right. A provision keying at
                // its provider means a carrier's OWN member and its provision's op binding
                // are both visible for one op — before, one of the two was invisible and
                // route order picked the other SILENTLY, which is the exact defect this
                // whole family of refusals exists to prevent (WI-1010's rule that a written
                // implementation is never shadowed). The stdlib is unaffected: the full
                // workspace is green, no library provision writing an op binding beside its
                // carrier's own member exists. `wi1076_self_representing_spec_carrier_test::
                // a_supplier_tie_on_a_self_representing_spec_is_now_refused` pins the
                // widening so it cannot be undone by accident.
                //
                // IT IS PROSE, NOT A CLAUSE — the moment it becomes one it belongs in the
                // shared helper, not here.
                //
                // WI-1027 built the BODY-LESS half's guard out of the same construction
                // ([`supplier_tie_error`]); the repair offers the bracket on either half where
                // a rival is a witness, written on this call where it takes one
                // (WI-20261003-FFY4R: a defaulted operation's bracket names an instance too).
                // WI-861: and it SELECTS — a tie the 058 §3.2 rung 2a default breaks
                // yields that supplier here, so `Some` now means "one supplier, or the
                // one silence takes" rather than "exactly one".
                let chosen = arbitrate_defaulted_supplier_tie(
                    kb,
                    spec_sort,
                    fn_sym,
                    carrier_sym,
                    &cands,
                    SelectionSite::of_call(!env.in_rule_own_term()),
                    span,
                )?;
                // A supplier: pin it. NO supplier is the gap a default exists to
                // fill — fall through and run the spec's default body.
                if let Some(only) = chosen {
                    let impl_op = only.target;
                    effects = effects_of_pinned_call(
                        kb,
                        flow,
                        impl_op,
                        None,
                        &op,
                        &call_view,
                        &subst,
                        span,
                        RowAtPin {
                            arg_effects: &arg_effects,
                            spec_row: &mut *spec_row,
                            before: effects,
                        },
                    )?;
                    // WI-1093: RESOLVE THE SPEC AT THE PINNED CARRIER and hand the tree to
                    // the shared tail, which emits it as the callee's `dispatch_dict`
                    // (WI-829 `emit_tree_as_projection`). Without it this arm passed `None`
                    // and the pinned implementation was entered with NO requirements channel
                    // at all — so a carrier whose member reads one of its own
                    // PROVISION-CONDITION slots (058 §3.8: `provides Sp[Wrap] :- Sp[E]`,
                    // the shape `Pair`'s four provisions have) died
                    // `DeferToRequirement: … not bound … frame binds []`. The elements'
                    // dictionaries live in the INSTANCE and in nothing this arm built.
                    //
                    // This is the SAME resolution the body-less route runs a few hundred
                    // lines below, with the same arguments, and that is the point: whether
                    // the spec op happens to carry a default body decides which BODY runs,
                    // never what evidence the frame gets.
                    //
                    // THE OUTCOME IS DISCARDED ON PURPOSE, and this is the one place it
                    // could be mistaken for a silent skip. The impl is ALREADY chosen —
                    // `cands` named it, by whichever of the three supply routes — so this
                    // resolution is asked ONLY for the tree, and its verdict arbitrates
                    // nothing. Every non-`Unique` outcome yields `None`, which is exactly
                    // what this arm passed before, so no program changes shape on it:
                    //   * `Deferred` — the spec is a direct `requires` of the enclosing
                    //     sort, so the frame already carries it; `None` is the same-sort
                    //     inherit this arm has always taken, and is CORRECT, not a
                    //     degradation.
                    //   * `NoCandidates` — the carrier supplies the member but makes no
                    //     provision at these bindings, so no instance exists to thread.
                    //   * `NoMatch` / `Ambiguous` — raised on their own account by the
                    //     BODY-LESS route, which is the route that dispatches on them.
                    //     Raising here would newly refuse defaulted calls that run today,
                    //     which is a coherence change and not this ticket's.
                    // Nothing is swallowed: a body that DOES read a slot no tree supplied
                    // raises `DeferToRequirement: … not bound` NAMING the frame and its
                    // chain owner — the WI-822 LEG 2 policy, that "has a chain" and "needs
                    // it" are different questions and only the body answers the second.
                    //
                    // A SECOND CONSUMER, named because a first draft of this note claimed
                    // there was only one: `req_insertion::run` also reads
                    // `ConcreteApplyWithin.resolved_tree` and passes it to
                    // [`record_apply_within_concrete`], where `Some(tree)` switches the
                    // emitted `apply_within(requirements = …)` from
                    // `build_dispatching_dict_direct(callee_spec_sort, …)` — the parent
                    // bundle, keyed to the CALLEE's sort — to `emit_tree_as_projection`,
                    // keyed to the tree's resolved PROVIDER. So the tree decides the
                    // dictionary's `impl:` functor, hence the callee's `__req_self`, on
                    // both paths.
                    //
                    // THE PAIRING IS UNGUARDED, stated rather than asserted. `impl_op`
                    // comes from `cands` (`carrier_override_suppliers`); the tree's
                    // `impl_sort` comes from the dictionary `resolve_at_goal` resolves.
                    // Nothing here requires them to name the same provider, and if they
                    // diverged `expand_dispatching_dict`'s `slots_for(owner)` would find
                    // the callee's parent is neither the layout's spec nor its provider
                    // and raise `Internal`. Examined and NOT driven: two attempts to make
                    // them disagree (a witness sort providing the spec at a carrier with
                    // its own same-named member, with and without slot reads) both came
                    // back non-`Unique`, so no tree was emitted and nothing changed. A
                    // `debug_assert` is deliberately not added for a relationship no
                    // fixture reaches — it would pin a claim this ticket cannot measure.
                    //
                    // COST, corrected by this ticket's own review: NOT one memoized walk.
                    // `dispatch_spec_op_cached` sets `cacheable = disambig.is_none() ||
                    // the goal is fully ground`, and this site always passes
                    // `Some(&dispatch_sigma)` — so a defaulted spec-op call inside a
                    // GENERIC body, where the spec's type param is still a var, bypasses
                    // the memo and re-runs `resolve_inner` on every visit. That is the
                    // common shape for the stdlib's defaulted-op family. Kept because the
                    // σ is what makes the resolution agree with the body-less route's
                    // (WI-829), and a tree resolved without it is not the same tree.
                    //
                    // Not gated on "will the tail use it" (`op_reads_requirement_slots`
                    // AND cross-sort) because that gate lives inside
                    // `classify_pin_or_apply_within`, and a second copy that drifted would
                    // drop the tree SILENTLY — the failure this fix exists to remove.
                    //
                    // REACHES A `debug_assert!` THIS ARM DID NOT CARRY BEFORE: with a tree
                    // in hand, `classify_pin_or_apply_within` asserts the emit succeeded.
                    // `ProjectionSyms::resolve` answers `None` on a KB without
                    // `anthill.reflect.Expr.var_ref` / `requirement_at_sort` /
                    // `Dictionary`, so a reflect-less debug build with a defaulted op
                    // pinned to a slot-reading supplier now panics in the typer where it
                    // used to degrade to `None`. Every fixture loads the stdlib, so
                    // nothing reaches it; recorded because it is a panic-vs-degrade
                    // change and not a no-op.
                    let dispatch_sigma = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    let (_, resolved_tree) = dispatch_spec_op_cached(
                        kb,
                        &subst,
                        spec_sort,
                        op_short_sym,
                        env.enclosing_requires(),
                        self_recv_carrier.clone(),
                        Some(&dispatch_sigma),
                        &selections,
                        env.sub_goal_requires(),
                    );
                    classify_pin_or_apply_within(
                        kb,
                        occ,
                        fn_sym,
                        impl_op,
                        env.enclosing_sort(),
                        resolved_tree,
                        Some(&OpSupplyCtx {
                            subst: &subst,
                            caller_requires: env.enclosing_frame_chain(),
                            param_rigids: env.param_rigids(),
                            selected: &selections,
                            enclosing_op: env.enclosing_op(),
                            param_arg_types: &projection_receivers,
                            held: &held_views,
                        }),
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret,
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
                // NO SUPPLIER AT THE CARRIER: the default runs at the carrier's instance, the
                // dictionary its provision gives, which the default's own calls read
                // (proposal 073 §3: `size(PBag.empty())` runs `FiniteCollection.size` with
                // `PBag`'s dictionary, and its `collect(c)` is `PBag.collect`). With no
                // provision at the carrier the default runs as at any carrier none answers.
                if chosen.is_none() && env.in_evaluated_body() {
                    let dispatch_sigma = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    let (outcome, resolved_tree) = resolve_at_open_goal(
                        kb,
                        env,
                        &subst,
                        spec_sort,
                        op_short_sym,
                        carrier.clone(),
                        &selections,
                        &dispatch_sigma,
                    );
                    // A provision at the carrier whose condition fails there (`MySet`'s `O:
                    // WeakOrd[T]` at an `O` a call's existential result leaves no provider) is
                    // no instance to run the default at: refused here, where a carrier with no
                    // provision at all runs the default. Only where the search names the
                    // condition: a goal no row matched as written is the dispatch below's.
                    if let DispatchOutcome::NoMatch { unmet: Some(unmet) } = outcome {
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet: Some(unmet),
                        });
                    }
                    if let (DispatchOutcome::Unique(target), Some(tree)) = (&outcome, resolved_tree) {
                        if kb.canonical_sym(*target) == kb.canonical_sym(fn_sym)
                            && tree.impl_sort().is_some_and(|p| !same_sort_canonical(kb, p, spec_sort))
                        {
                            classify_pin_or_apply_within(
                                kb,
                                occ,
                                fn_sym,
                                fn_sym,
                                env.enclosing_sort(),
                                Some(tree),
                                Some(&OpSupplyCtx {
                                    subst: &subst,
                                    caller_requires: env.enclosing_frame_chain(),
                                    param_rigids: env.param_rigids(),
                                    selected: &selections,
                                    enclosing_op: env.enclosing_op(),
                                    param_arg_types: &projection_receivers,
                                    held: &held_views,
                                }),
                            )?;
                            return Ok(TypeResult {
                                ty: resolved_ret,
                                env: env.clone(),
                                effects,
                                node: Rc::clone(occ),
                            });
                        }
                    }
                }
                // WI-1093 ARM 2 / WI-1091 cause (1) — NO SUPPLIER, so the spec's own
                // DEFAULT BODY runs. It is still a call AT A CARRIER, and the evidence it
                // is entered with must be that carrier's INSTANCE. Falling through from
                // here reaches the Direct arm, which builds the WI-415 PARENT BUNDLE: the
                // SPEC's own `requires` chain resolved at the carrier, stamped with the
                // SPEC. Right for the default body's OWN reads (`Sp requires Base[T]` at
                // `T = Wrap` genuinely IS `Base[Wrap]`), wrong for the carrier's provision
                // CONDITIONS, which the bundle does not carry at all.
                //
                // NOT `dispatch_spec_op_cached`, and that is the crux: it resolves the
                // instance and then PROJECTS it to a member through the supplier walk.
                // Here "no supplier" is exactly what selects this arm, and the projection
                // answers the default this arm already holds — with the provider's table
                // it answered `NoMatch` with `None`, which made the fix INERT. What this arm wants is the INSTANCE, not a dispatch: the default
                // body is already the target and nothing is being chosen.
                //
                // GATED ON A CONSTRUCTED INSTANCE (`Leaf` / `Conditional`); every other
                // verdict falls through unchanged. `FromScope` is deliberately left alone
                // — the enclosing frame already carries that dictionary and the Direct
                // arm's inherit is right for it.
                //
                // MEASURED INERT ON ITS OWN (why WI-1093 reverted it): this FIRES — on the
                // wi1093 tower at both carriers and on stdlib `Iterable.find` at `List` —
                // and moves no verdict, because the eta reader's failure has a SECOND
                // cause in eval (`requirements_for_value_directed_impl` returns a
                // non-empty `incoming` unchanged after a value-directed redirect, so the
                // redirected impl runs on a channel built for another operation). Land it
                // WITH that one; the driver is
                // `wi1093_defaulted_call_instance_dict_test::pins_the_defaulted_fall_through_losing_the_elements_dictionary`,
                // which must flip from its pinned error to 10.
                let dispatch_sigma = SigmaCtx {
                    subst: &subst,
                    param_rigids: env.param_rigids(),
                };
                let goal = sort_goal_from_subst(kb, &subst, spec_sort, self_recv_carrier.clone());
                // The operation's own `requires` answer a condition of the instance as the
                // sort's do, as at the body-less route's dispatch: `viaOpt[E] requires Desc[T
                // = E]` calling `Desc.twice[T = Option[T = E]]()` asks `Desc[T = E]` of
                // `OptDesc`'s condition, and with the sort's chain alone it was no match.
                let scope = ResolutionScope {
                    available_requires: env.enclosing_requires(),
                    sigma: Some(&dispatch_sigma),
                    pin: pinned_selection_for(kb, &selections, spec_sort),
                    sub_goal_requires: env.sub_goal_requires(),
                };
                // DF0TS: leaf instances need the same self dictionary as conditional
                // ones when the spec's own default forwards its instance. Discarding
                // a leaf left Coll.viaHelper / viaBuild with no __req_self.
                // The target-equality gate below still excludes the WI-1091 third-sort
                // redirects (Iterable.find -> Stream.find), whose frames need another
                // layout. A leaf is admitted only when this default actually runs.
                // WI-883 — no supplier, and the carrier may not be an instance at all.
                if let Some(refusal) = defaulted_call_at_non_instance(
                    kb,
                    env,
                    &subst,
                    &goal,
                    &selections,
                    carrier_sym,
                    fn_sym,
                    span,
                ) {
                    return Err(refusal);
                }
                let default_tree = match resolve(kb, &goal, &scope) {
                    ResolutionResult::Resolved(
                        tree @ (ResolvedRequiresNode::Conditional { .. }
                        | ResolvedRequiresNode::Leaf { .. }),
                    ) => Some(tree),
                    // WI-20260829-H0YCE — A GROUND GOAL THAT DOES NOT RESOLVE IS REFUSED,
                    // as the body-less arm's dispatch refuses it. The instance gate above
                    // is binding-BLIND: `MappedStream` HAS a `FiniteCollection` row (the
                    // conditional `MappedStreamFinite` witness), so it passes at
                    // `Source = Nats` too, and the witness's unmet condition was never
                    // asked — `FiniteCollection.size` over an infinite source loaded while
                    // `collect` over the same carrier was refused. Ground only: an OPEN
                    // binding (`isEmpty(nil)`'s element) ends `NoMatch` on programs that
                    // run, which is why the gate above does not refuse on `NoMatch` alone;
                    // a ground goal's answer cannot change later. An UNBOUND parameter is
                    // DROPPED from `goal.bindings` rather than carried as a var
                    // (`sort_goal_from_subst`), so groundness needs the count too —
                    // `size(MutableStack.new())` with the element never pinned is
                    // `FiniteCollection[C = MutableStack, E = {}]`, no `Element`, and runs.
                    ResolutionResult::NoMatch { goal_text, hint, .. }
                    | ResolutionResult::Undecided { goal_text, hint, .. }
                        if env.in_evaluated_body()
                            && goal.bindings.len() == kb.type_params_of_sort(spec_sort).len()
                            && goal.bindings.iter().all(|(_, v)| type_is_fixed(kb, v)) =>
                    {
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet: Some(Box::new(DispatchFailure {
                                goal_text,
                                hint,
                                through: None,
                            })),
                        });
                    }
                    _ => None,
                };
                // WI-1091 — …AND ONLY WHERE THAT INSTANCE SPEAKS ABOUT THE OPERATION
                // EVAL WILL ACTUALLY ENTER. `dispatch_via_sort_ops_table` resolves the
                // dictionary's own member for this op, and it can land on a THIRD sort:
                // `FiniteCollection.filter` at a carrier that INHERITS `filter` from
                // `Iterable` lands on `Iterable.filter`, whose chain no
                // `FiniteCollection[BoxColl]` dictionary carries. Handing it one is
                // `expand_dispatching_dict`'s WI-857 raise, deferred to run time —
                // measured on the stdlib as exactly that, plus the `push_op_scoped_slots`
                // twin for the op half (`Iterable.find` supplied, `Stream.find` entered).
                // Where the instance says nothing about that member it is not evidence
                // for this call, and the Direct arm's parent bundle stands unchanged.
                // [`dictionary_covers_target`] is the one owner of the question; the eval
                // guard asks it in the same words.
                // WI-1091 — …AND ONLY WHERE THE DEFAULT BODY IS WHAT ACTUALLY RUNS,
                // which is this arm's own stated premise, now ENFORCED rather than
                // assumed. It classifies `fn_sym` as its own target on the grounds that
                // "no supplier" means the spec's default body runs — but eval does not
                // take the classification's word for it: `dispatch_via_sort_ops_table`
                // walks the dictionary's OWN member for this op
                // (`resolve_op_target(dict.impl_sort(), fn_sym)`), and a resolved
                // instance can name a provider that HAS one. MEASURED on the stdlib:
                // `Iterable.find` at `List` resolves an instance whose impl is `Stream`,
                // whose `Stream.find` is then entered with a channel built for
                // `Iterable.find` — `push_op_scoped_slots`' producer/consumer desync
                // raise, and its `expand_dispatching_dict` twin one channel over.
                //
                // Asking the SAME `resolve_op_target` eval will ask is what keeps the two
                // from disagreeing; the equality is stronger than
                // [`dictionary_covers_target`] and subsumes it here (a target that IS the
                // spec op has the spec as its owner, which every layout covers).
                // A PROVISION REACHED THROUGH THE SUBTYPE RELATION speaks for the call as one at
                // the carrier itself does (§8.7: a witness sort's member beats the default):
                // where the instance's provider writes the member, the member runs, entered with
                // the instance; where it writes none, the default body runs with it
                // ([`defaulted_call_target`]). Suppliers are found by the exact carrier, so such
                // a member was found by nothing, and the default body ran in its place.
                if let Some(tree) = default_tree {
                    if let Some((target, with_instance)) =
                        defaulted_call_target(kb, spec_sort, fn_sym, &tree, span)?
                    {
                        if target != fn_sym {
                            effects = effects_of_pinned_call(
                                kb,
                                flow,
                                target,
                                None,
                                &op,
                                &call_view,
                                &subst,
                                span,
                                RowAtPin {
                                    arg_effects: &arg_effects,
                                    spec_row: &mut *spec_row,
                                    before: effects,
                                },
                            )?;
                        }
                        classify_pin_or_apply_within(
                            kb,
                            occ,
                            fn_sym,
                            target,
                            env.enclosing_sort(),
                            with_instance.then_some(tree),
                            Some(&OpSupplyCtx {
                                subst: &subst,
                                caller_requires: env.enclosing_frame_chain(),
                                param_rigids: env.param_rigids(),
                                selected: &selections,
                                enclosing_op: env.enclosing_op(),
                                param_arg_types: &projection_receivers,
                                held: &held_views,
                            }),
                        )?;
                        return Ok(TypeResult {
                            ty: resolved_ret,
                            env: env.clone(),
                            effects,
                            node: Rc::clone(occ),
                        });
                    }
                }
            }

            // WI-883 — NO CARRIER WAS CLASSIFIED, which is also what a carrier providing
            // NOTHING looks like: the carrier-param classifier recognizes a carrier only
            // through a provision view. The call's goal still names it (`WeakOrd[T = P]`),
            // so the instance question is asked of the goal — for an operation with no
            // self-receiver, whose receiver would otherwise be the carrier (see
            // [`unclassified_goal_carrier`]). Those tests come first because they are
            // compares, and they keep every `List` member and every rule body's own term off
            // the walks below. An abstract goal pins no carrier and passes untouched to the
            // slot route. A rule body's call is asked only whether its bracket names an
            // instance: it is typed as an operation body is (068 §3).
            if carrier.is_none()
                && matches!(recv_carrier, ReceiverCarrier::NotApplicable)
                && (env.in_evaluated_body() || env.in_rule_body_evaluation())
            {
                let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                let carrier_of_goal = env
                    .in_evaluated_body()
                    .then(|| unclassified_goal_carrier(kb, &goal))
                    .flatten();
                if let Some(refusal) = carrier_of_goal.and_then(|c| {
                    defaulted_call_at_non_instance(
                        kb,
                        env,
                        &subst,
                        &goal,
                        &selections,
                        c,
                        fn_sym,
                        span,
                    )
                }) {
                    return Err(refusal);
                }
                let complete_and_ground = goal.bindings.len()
                    == kb.type_params_of_sort(spec_sort).len()
                    && goal
                        .bindings
                        .iter()
                        .all(|(_, v)| type_is_fixed(kb, v));
                // A CALL THAT NAMES NO CARRIER, ITS BRACKET WRITING AN INSTANCE NO PROVISION
                // ANSWERS — `Pc[C = Foo, Element = Int64].both()` beside providers of `Pc` other
                // than `Foo` — is refused as one at a carrier is (WI-20260829-H0YCE, above): its
                // default would run at no instance and die at its first sibling. So is one whose
                // bracket leaves out a parameter that the provisions answering the rest say
                // apart (`Pc[C = Bag].both()` beside `WInt` at `Element = Int64` and `WStr` at
                // `Element = String`, [`OpenSlotsNamedApart::of_bracket`]), where no requirement
                // of the spec in scope answers it. Not a spec nothing provides, whose own
                // operations run, nor one with no abstract member, nor a call the caller's
                // `requires` covers ([`defaulted_call_at_non_instance`]).
                let names_no_instance = (complete_and_ground || !requirement_in_scope)
                    && call_names_no_carrier(
                        kb,
                        spec_sort,
                        &recv_carrier,
                        carrier_param_sym,
                        &op.params,
                    )
                    && provides_rows_of_spec(kb, kb.canonical_sort_sym(spec_sort))
                        .next()
                        .is_some()
                    && defaulted_member_owes_an_instance(kb, spec_sort)
                    && !op_requires_covers_call(kb, env, &subst, spec_sort);
                if names_no_instance && !complete_and_ground && !requirement_in_scope {
                    if let Some(apart) = OpenSlotsNamedApart::of_bracket(kb, &goal) {
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet: Some(Box::new(DispatchFailure {
                                goal_text: format_goal(kb, &goal),
                                hint: apart.account(),
                                through: None,
                            })),
                        });
                    }
                    // WI-20261126-QG6ZR — and one whose fixed parameters NO provision answers is
                    // refused, as a call at a carrier none answers is: `Sp.cnt([w(n: 1)])`, `A =
                    // W` fixed inside the list and `B` left out, beside a provision at `A = Other`
                    // alone, ran the default at no instance (MEASURED, it answered 0, in an
                    // operation body and in a rule's).
                    if env.in_evaluated_body() || env.in_rule_body_evaluation() {
                        if let Some(bindings) = written_slots_no_provision_answers(kb, &goal) {
                            return Err(TypeError::NoProvisionAtCarriers {
                                span,
                                callee_op: fn_sym,
                                spec_sort_sym: spec_sort,
                                bindings,
                                body: if env.enclosing_op().is_some() {
                                    CallBody::Operation
                                } else if env.in_rule_body() {
                                    CallBody::Rule
                                } else {
                                    CallBody::Constant
                                },
                                declares: env
                                    .op_requires()
                                    .iter()
                                    .any(|r| same_sort_canonical(kb, r.required_sort, spec_sort)),
                            });
                        }
                    }
                }
                // A rule's scope holds none of its sort's `requires`, which a citation supplies:
                // there a requirement of the spec in scope answers the bracket, as the caller's
                // `requires` does in an operation body.
                if complete_and_ground
                    && names_no_instance
                    && !(env.in_rule_body_evaluation() && requirement_in_scope)
                {
                    let dispatch_sigma = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    let scope = ResolutionScope {
                        available_requires: env.enclosing_requires(),
                        sigma: Some(&dispatch_sigma),
                        pin: pinned_selection_for(kb, &selections, spec_sort),
                        sub_goal_requires: env.sub_goal_requires(),
                    };
                    if let ResolutionResult::NoMatch { goal_text, hint, .. }
                    | ResolutionResult::Undecided { goal_text, hint, .. } =
                        resolve(kb, &goal, &scope)
                    {
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet: Some(Box::new(DispatchFailure {
                                goal_text,
                                hint,
                                through: None,
                            })),
                        });
                    }
                }
                // A GROUND GOAL A PROVISION ANSWERS THROUGH THE SUBTYPE RELATION: the carrier
                // provides nothing itself, so no carrier was classified, and the instance is
                // the provision's (`TOrd.cmp(dog(1), dog(2))` under `AscW provides TOrd[T =
                // Animal]`). It runs as at a classified carrier ([`defaulted_call_target`]).
                // MEASURED before: `AscW`'s own `cmp` (30) was never reached, and the default
                // body ran (20). Only at a carrier the goal pins ([`goal_pinned_carrier`]): a
                // value of an abstract spec is some provider at run time, which chooses there.
                let ground = env.in_evaluated_body()
                    && complete_and_ground
                    && goal_pinned_carrier(kb, &goal).is_some();
                if ground {
                    let dispatch_sigma = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    let scope = ResolutionScope {
                        available_requires: env.enclosing_requires(),
                        sigma: Some(&dispatch_sigma),
                        pin: pinned_selection_for(kb, &selections, spec_sort),
                        sub_goal_requires: env.sub_goal_requires(),
                    };
                    // Another sort's provision: a sort answering for itself (`User.via` of a
                    // sort that requires something, which provides no spec) is no instance a
                    // provision chose, and its own frame is the call's dictionary.
                    if let ResolutionResult::Resolved(
                        tree @ (ResolvedRequiresNode::Conditional { .. }
                        | ResolvedRequiresNode::Leaf { .. }),
                    ) = resolve(kb, &goal, &scope)
                    {
                        let another = tree
                            .impl_sort()
                            .is_some_and(|p| !same_sort_canonical(kb, p, spec_sort));
                        let target = if another {
                            defaulted_call_target(kb, spec_sort, fn_sym, &tree, span)?
                        } else {
                            None
                        };
                        if let Some((target, with_instance)) = target {
                            if target != fn_sym {
                                effects = effects_of_pinned_call(
                                    kb,
                                    flow,
                                    target,
                                    None,
                                    &op,
                                    &call_view,
                                    &subst,
                                    span,
                                    RowAtPin {
                                        arg_effects: &arg_effects,
                                        spec_row: &mut *spec_row,
                                        before: effects,
                                    },
                                )?;
                            }
                            classify_pin_or_apply_within(
                                kb,
                                occ,
                                fn_sym,
                                target,
                                env.enclosing_sort(),
                                with_instance.then_some(tree),
                                Some(&OpSupplyCtx {
                                    subst: &subst,
                                    caller_requires: env.enclosing_frame_chain(),
                                    param_rigids: env.param_rigids(),
                                    selected: &selections,
                                    enclosing_op: env.enclosing_op(),
                                    param_arg_types: &projection_receivers,
                                    held: &held_views,
                                }),
                            )?;
                            return Ok(TypeResult {
                                ty: resolved_ret,
                                env: env.clone(),
                                effects,
                                node: Rc::clone(occ),
                            });
                        }
                    }
                }
            }

            // WI-20260919-H20YY — NOTHING STATICALLY PINNED A CARRIER, so the enclosing
            // scope's `requires` slot is the only thing that can direct this call. Route
            // it through the SAME two slot routes a BODY-LESS spec op takes, instead of
            // falling through to a plain apply of the spec's default body — which is what
            // made a provider's override unreachable, silently. See the helper for the
            // measurement and for why the answer here is a deferral and not a carrier.
            //
            // LAST, after both carrier routes, and that order is the point: an argument
            // that names a carrier is argument-PRECISE evidence and a slot is not, so
            // this can only widen the block into ground where the carrier routes already
            // declined. It reaches no call that pins today.
            //
            // COST: [`call_names_no_carrier`] is asked a SECOND time here —
            // [`carrier_the_call_binds`] asked it for its own route just above. Named
            // because the WI-1042 note at this block's head counts these reads, and its
            // expensive leg ([`sort_type_params_as_pairs`]) would be a fifth. It is not
            // hoisted: the gate is what makes that helper safe to call at all, so moving
            // it to the caller would leave a function whose contract is enforced
            // elsewhere. The duplicate is confined to calls that reach the expensive leg
            // — no self-receiver AND no classified carrier param, i.e. the NULLARY spec-op
            // shape — and every other call leaves on the two `matches!` compares. MEASURED
            // on the fixture load behind this ticket: 119 calls reach this block, 4 reach
            // the leg.
            if carrier.is_none()
                // DF0TS: a receiver-precise clause can forward its dictionary too.
                && (enclosing_requires_clause.is_some()
                    || requirement_answers
                    || call_names_no_carrier(
                        kb,
                        spec_sort,
                        &recv_carrier,
                        carrier_param_sym,
                        &op.params,
                    ))
            {
                let op_qn = kb.qualified_name_of(fn_sym).to_string();
                let op_short_sym = kb.intern(short_name_of(&op_qn));
                if let Some(class) = defaulted_call_defer_class(
                    kb,
                    env,
                    &subst,
                    spec_sort,
                    fn_sym,
                    op_short_sym,
                    &selections,
                    enclosing_requires_clause.is_some() || requirement_answers,
                ) {
                    // The requirement the call is deferred to says what the call leaves open
                    // ([`bind_params_the_requirement_says`]), for its own `requires` and its
                    // result.
                    if let CallClass::DeferToRequirement {
                        resolved_spec,
                        proj_path,
                        ..
                    } = &class
                    {
                        if proj_path.is_empty()
                            && same_sort_canonical(kb, resolved_spec.required_sort, spec_sort)
                        {
                            if let Some(requirement) = goal_from_requires_entry(kb, resolved_spec) {
                                if bind_params_the_requirement_says(
                                    kb,
                                    env,
                                    &mut subst,
                                    &requirement,
                                ) {
                                    resolved_ret = result_type(kb, &subst, &proj_return_type);
                                }
                            }
                        }
                    }
                    classify_or_hold_deferral(
                        kb,
                        env,
                        occ,
                        &subst,
                        spec_sort,
                        pos_results,
                        named_results,
                        class,
                        span,
                        solving.as_deref_mut(),
                    );
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret,
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            // Proposal 073 §6.2 — A DEFAULTED OPERATION AT A TYPE PARAMETER owes that type's
            // instance as a body-less one does: the default is what the instance runs where it
            // writes none, so which instance is still the call's to pass. Nothing above found
            // it — no carrier the call pins, no requirement in scope — so the call is the
            // body-less twin's (`UnresolvedSpecOp`, refused naming the `requires` it needs),
            // not the default run for every instance. In the spec's own default body, at the
            // body's own carrier, it takes the instance the body runs at (073 §3).
            // Only a spec something provides is dispatched: a sort over a parameter that no
            // sort provides (`Helper[X]`, `requires Coll[C = X]`) is called as an operation
            // whose requirements its caller passes.
            if carrier.is_none() && env.in_evaluated_body() && spec_has_any_providers(kb, spec_sort) {
                // The first parameter of the spec the call binds to a type parameter or a
                // projection, the carrier's first, and whether it is a projection. Every
                // parameter is read, as a body-less member's call is: `Pair2[A = P, B =
                // Int64].twice()` over `twice() -> Int64 = tag() * 2` is at `A`. A parameter the
                // call leaves unbound is not one, and neither is one of a spec whose value is
                // the instance (`Stream[T = T]`'s `T` at `headOption(fs)`).
                let canon_spec = kb.canonical_sort_sym(spec_sort);
                let others: Vec<Symbol> = if spec_is_self_representing(kb, canon_spec) {
                    Vec::new()
                } else {
                    sort_type_params_as_pairs(kb, canon_spec).iter().map(|(s, _)| *s).collect()
                };
                let params: Vec<Symbol> =
                    spec_carrier_param(kb, spec_sort).into_iter().chain(others).collect();
                let at_a_parameter = params.into_iter().find_map(|param| {
                    let vid = declared_type_param_vid(kb, &Value::term(resolve_sort_alias(kb, param)?))?;
                    let bound = spec_param_binding(kb, &subst, vid)?;
                    let projection = matches!(
                        type_head(kb, &bound),
                        TypeHead::ExprCarried | TypeHead::RigidProjection
                    );
                    (projection || is_type_param_view(kb, &bound)).then_some((param, projection))
                });
                if let Some((param, at_projection)) = at_a_parameter {
                    // At a projection (`v: x.T`), the licence above reads no clause: it names
                    // a type parameter. A requirement at that projection — written, or the
                    // instance a parameter typed at the spec is (073 §2) — answers as it does
                    // for a body-less operation.
                    let own_or_required = call_at_own_instance(
                        kb,
                        env,
                        &subst,
                        &op,
                        fn_sym,
                        spec_sort,
                        &pos_call_params,
                        named_args,
                        pos_results,
                        named_results,
                    )
                    .or_else(|| {
                        // At a type parameter the licence above has read every clause already.
                        if !at_projection {
                            return None;
                        }
                        let op_qn = kb.qualified_name_of(fn_sym).to_string();
                        let op_short_sym = kb.intern(short_name_of(&op_qn));
                        let pinned_spec = pinned_witness_for(kb, &selections, spec_sort).is_some();
                        requirement_defer_class(
                            kb,
                            env,
                            &subst,
                            spec_sort,
                            fn_sym,
                            op_short_sym,
                            pinned_spec,
                        )
                    });
                    match own_or_required {
                        Some(class @ CallClass::DeferToRequirement { .. }) => {
                            classify_or_hold_deferral(
                                kb,
                                env,
                                occ,
                                &subst,
                                spec_sort,
                                pos_results,
                                named_results,
                                class,
                                span,
                                solving.as_deref_mut(),
                            );
                            stamp_spec_op_supply(
                                kb,
                                env,
                                occ,
                                fn_sym,
                                &subst,
                                &selections,
                                &projection_receivers,
                                &held_views,
                                span,
                            )?;
                        }
                        Some(class) => {
                            occ.set_classification(class);
                            stamp_spec_op_supply(
                                kb,
                                env,
                                occ,
                                fn_sym,
                                &subst,
                                &selections,
                                &projection_receivers,
                                &held_views,
                                span,
                            )?;
                        }
                        None => {
                            if let Some(elsewhere) =
                                sibling_at_another_instance(kb, &subst, env, spec_sort)
                            {
                                return Err(sibling_at_another_instance_refusal(
                                    kb, fn_sym, spec_sort, &elsewhere, span,
                                ));
                            }
                            // WI-20261217-R4G9V — THE INSTANCE BUILT FROM WHAT THE CALLER
                            // HOLDS, as a body-less operation's dispatch builds it: a provision
                            // whose conditions the caller's requirements answer. `wGt[A](a: A,
                            // b: A) requires WeakOrd[T = A] = PartialOrd.gt(a, b)` holds no
                            // `PartialOrd[A]`, and `WeakOrd provides PartialOrd[…] :-
                            // WeakOrd[T]` (kernel-language §5.1) is one at `A` from the
                            // `WeakOrd[A]` it does hold. Before, the call was refused "missing
                            // `requires PartialOrd`" where its body-less twin loaded and ran.
                            let dispatch_sigma = SigmaCtx {
                                subst: &subst,
                                param_rigids: env.param_rigids(),
                            };
                            let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                            let scope = ResolutionScope {
                                available_requires: env.enclosing_requires(),
                                sigma: Some(&dispatch_sigma),
                                pin: pinned_selection_for(kb, &selections, spec_sort),
                                sub_goal_requires: env.sub_goal_requires(),
                            };
                            let built = match resolve(kb, &goal, &scope) {
                                ResolutionResult::Resolved(
                                    tree @ (ResolvedRequiresNode::Conditional { .. }
                                    | ResolvedRequiresNode::Leaf { .. }),
                                ) => Some(tree),
                                _ => None,
                            };
                            if let Some(tree) = built {
                                if let Some((target, with_instance)) =
                                    defaulted_call_target(kb, spec_sort, fn_sym, &tree, span)?
                                {
                                    if target != fn_sym {
                                        effects = effects_of_pinned_call(
                                            kb,
                                            flow,
                                            target,
                                            None,
                                            &op,
                                            &call_view,
                                            &subst,
                                            span,
                                            RowAtPin {
                                                arg_effects: &arg_effects,
                                                spec_row: &mut *spec_row,
                                                before: effects,
                                            },
                                        )?;
                                    }
                                    classify_pin_or_apply_within(
                                        kb,
                                        occ,
                                        fn_sym,
                                        target,
                                        env.enclosing_sort(),
                                        with_instance.then_some(tree),
                                        Some(&OpSupplyCtx {
                                            subst: &subst,
                                            caller_requires: env.enclosing_frame_chain(),
                                            param_rigids: env.param_rigids(),
                                            selected: &selections,
                                            enclosing_op: env.enclosing_op(),
                                            param_arg_types: &projection_receivers,
                                            held: &held_views,
                                        }),
                                    )?;
                                    return Ok(TypeResult {
                                        ty: resolved_ret,
                                        env: env.clone(),
                                        effects,
                                        node: Rc::clone(occ),
                                    });
                                }
                            }
                            occ.set_classification(CallClass::UnresolvedSpecOp {
                                spec_op_sym: fn_sym,
                                spec_sort_sym: spec_sort,
                                abstract_params: SmallVec::from_elem(param, 1),
                                span,
                                enclosing_sort: env.enclosing_sort(),
                            })
                        }
                    }
                    return Ok(TypeResult {
                        ty: resolved_ret,
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
        }

        // WI-210 phase 3 dispatch (proposal 038): if `fn_sym` is a spec
        // op (declared without body on a sort that may be provided), look up the
        // unique impl op based on the per-call substitution. The proposal-
        // 038 unification of builtin-sort symbols (Int as the same Symbol
        // whether referenced bare or via anthill.prelude.Int64) makes
        // candidate matching deterministic — `fact Numeric[T = Int]` in
        // the rustland binding emits a SortProvidesInfo whose binding
        // value resolves to the same Int sort as the per-call subst sees.
        if let Some(spec_sort) = lookup_spec_op_dispatch(kb, fn_sym) {
            // A tuple's equality is `NamedTuple`'s, through the instance its components' build
            // (proposal 004's extension): a component with no `PartialEq` is refused here,
            // naming it, and the call is then dispatched as any call of a spec's member is.
            if is_semantic_equality(kb, fn_sym) {
                let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                // A `PartialEq` written at the tuple type is the instance there, and its
                // components are not asked.
                if let Some(tuple) = goal_carrier_binding(kb, &goal)
                    .filter(|t| equality_at_a_tuple(kb, fn_sym, t))
                    .cloned()
                    .filter(|t| !tuple_equality_is_written(kb, t))
                {
                    if let Some(refusal) = tuple_component_without_equality(kb, spec_sort, &tuple, fn_sym, span) {
                        return Err(refusal);
                    }
                }
            }
            // The op's short name (e.g. "add" for "anthill.prelude.Additive.add")
            // joins with the impl sort to find the impl operation symbol.
            let op_qn = kb.qualified_name_of(fn_sym).to_string();
            let op_short_sym = kb.intern(short_name_of(&op_qn));
            let enclosing_requires = env.enclosing_requires();
            let enclosing_sort = env.enclosing_sort();

            // WI-350: classify the receiver to pick the dispatch carrier.
            // A self-receiver spec (`head(s: Stream)`) needs the receiver
            // argument's concrete carrier sort to disambiguate ≥2 impls
            // (its carrier is not a type-parameter, so the per-call subst
            // never pins it); an abstract spec value (`s : Stream[T]`)
            // carries no concrete impl and types through the interface.
            // WI-453 (§5.4 requirement-discharge): if a STRUCTURED carrier param
            // (`CpsMonad`'s `F` — the higher-kinded one, which has its own members)
            // has FILLED to a concrete sort through the arg/expected unify, THAT sort
            // is the dispatch carrier. Discharging the implicit `Spec[F = C]`
            // obligation IS confirming `C` provides the spec (the WI-431 instance
            // fact): no provision ⟹ a loud no-instance error here (closing the
            // otherwise-silent accept of `unit(42) : MyBox`); a provision ⟹
            // `dispatch_spec_op_cached` below routes to the instance's bound impl —
            // ONE mechanism for the arg-carrier (`flatMap(o:Option,…)`) and the
            // result-carrier (`unit(42):Option`, carrier only in the return). A
            // first-order carrier param has no members, so it keeps the
            // receiver-carrier path unchanged.
            // PERF gate: the HK fill only applies to an op whose signature USES a
            // higher-kinded carrier — i.e. has a parameterized type (`F[T=A]`) in the
            // return or a param. A bare first-order op (`combine(x:T, y:T) -> T`) skips
            // the probe entirely, so the common case never pays the `type_params_of_sort`
            // / `sort_type_params_as_pairs` scans below.
            let op_has_parameterized_sig = matches!(
                type_head(kb, &op.return_type),
                TypeHead::Parameterized { .. }
            ) || op
                .params
                .iter()
                .any(|(_, t)| matches!(type_head(kb, t), TypeHead::Parameterized { .. }));
            let hk_carrier = op_has_parameterized_sig
                .then(|| {
                    sort_type_params_as_pairs(kb, spec_sort)
                        .iter()
                        .filter(|(p, _)| !kb.type_params_of_sort(*p).is_empty())
                        .find_map(|(param, var)| {
                            // WI-394: walk to a `Value` so a non-`Term`
                            // (`Value::Node`) carrier binding resolves through
                            // the view. A `Term` carrier views identically to
                            // the old `TermIdView` path; a `Node` that is not a
                            // concrete `sort_ref` yields `None` ("no HK
                            // carrier"), unchanged.
                            let walked = walk_term_to_resolved(kb, &subst, *var);
                            let c = extract_sort_ref_sym(kb, &walked)?;
                            (!is_sort_param_symbol(kb, c)
                                && kb.has_kind(c, crate::intern::SymbolKind::Sort))
                            .then_some((*param, c))
                        })
                })
                .flatten();
            // WI-20261013-50ZMN — NOT FOR A CALL THAT NAMES A REQUIREMENT TO BE READ
            // THROUGH. This branch answers from the carrier's own provision and returns,
            // and a name it never looked at would be dropped with nothing said; left to
            // the read below, the named requirement is held to the call — at a carrier
            // that is not its own it is refused, as it is at any other type.
            let hk_carrier =
                hk_carrier.filter(|_| enclosing_selection_for(kb, &selections, spec_sort).is_none());
            // WI-20261122-CXR5B (c1 of `docs/design/spec-carrier-set.md`) — NOT FOR A CALL THE
            // CARRIER'S OWN PROVISION DOES NOT ANSWER. This branch reads `C`'s own provision and
            // returns; a WITNESS providing the spec at `C` (`BoxM provides Monad[M = Box]`), or a
            // bracket naming a provider other than `C`, is the resolution's below, which weighs the
            // witnesses, reads the bracket and discharges a provision's conditions. Answered here,
            // `Monad.flatMap(box(v: 41), …)` over that witness was refused "no impl matches"
            // (MEASURED, c1), and a first cut that took the witness here ran one whose condition
            // nothing met, and ran `Box`'s own beside a bracket naming the witness (found by
            // /code-review).
            let hk_carrier = hk_carrier.filter(|(hk_param, c)| {
                let named_other = pinned_witness_for(kb, &selections, spec_sort)
                    .is_some_and(|w| !same_sort_canonical(kb, w, *c));
                // ANOTHER PROVIDER AT `C`, where `C` provides nothing: a witness (decision 6), or a
                // sort whose OWN provision fills the slot with `C` — WI-20261024-XGRKZ: `Car
                // provides Lift[C = Self, F = Option]` is `Car`'s, at `F = Option`, and `F` is
                // then no carrier of the call, only what `Car`'s provision makes it. Answered
                // here, every call was refused alike, "no impl matches", the well-typed
                // `Lift.lift(car(n: 1), some(1))` too (MEASURED). The resolution below
                // dispatches at the carrier `C = Car`; an argument typed `F[T = Int64]` is held
                // to `Option[T = Int64]` before it (`bind_spec_params_from_carrier_param` binds
                // `F` to the constructor, `validate_arg_against_param` fills the head), which
                // is why routing it there no longer passes an argument unchecked, as it did when
                // CXR5B first tried it (an `Int64` reached the member where `F[T = Int64]` is
                // taken).
                let other_provider_at_c = provider_spec_view_bindings(kb, *c, spec_sort).is_none()
                    && type_param_vid_in_sort(kb, spec_sort, *hk_param).is_some_and(|vid| {
                        provisions_at_carrier(kb, spec_sort, vid, *c)
                            .iter()
                            .any(|(p, _)| !same_sort_canonical(kb, *p, *c))
                    });
                !named_other && !other_provider_at_c
            });
            if let Some((_, c)) = hk_carrier {
                // DISCHARGE the implicit `Spec[F = C]` obligation: confirm `C` provides
                // the spec (the WI-431 instance fact). No provision ⟹ undischarged: a
                // USER spec (warrants the abstract check) is a loud no-instance error
                // (never a silent accept of `unit(42):MyBox`); a host-builtin spec (no
                // fact by design) leaves the call as the spec op for the runtime to
                // resolve — the same escape the normal `NoCandidates` arm takes.
                if provider_spec_view_bindings(kb, c, spec_sort).is_none() {
                    if spec_warrants_abstract_check(kb, spec_sort) {
                        // WI-869: no search ran here — the obligation is discharged
                        // by the ABSENCE of a provision fact — so there is no unmet
                        // goal to name.
                        return Err(TypeError::DispatchNoMatch {
                            span,
                            op: fn_sym,
                            unmet: None,
                        });
                    }
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
                // DISPATCH to the instance's bound impl (`unit ↦ optionUnit`). The
                // result-carrier `unit` has no carrier VALUE to value-direct on (F is
                // only in the return), so the typer-resolved dispatch is the route; the
                // arg-carrier shares it. What `C` supplies is read as a dictionary of it is
                // (WI-20261025-7K84M): its own member or its provision's binding, and two of
                // them refused. It read the binding alone, so a member beside it was not
                // seen. Where `C` supplies nothing the call stays the spec operation.
                let impl_op = resolve_op_target(kb, c, fn_sym)
                    .map_err(|refusal| refusal.type_error(kb, fn_sym, span))?;
                if impl_op != fn_sym {
                    // WI-453 effect soundness (the WI-365 dual): surface the impl's real
                    // effects — the instance signature validator checks arity/param/return
                    // but NOT effects, so an effectful impl bound to a pure-declared spec
                    // op would otherwise mask its effect at the consumption site.
                    effects = effects_of_pinned_call(
                        kb,
                        flow,
                        impl_op,
                        None,
                        &op,
                        &call_view,
                        &subst,
                        span,
                        RowAtPin {
                            arg_effects: &arg_effects,
                            spec_row: &mut *spec_row,
                            before: effects,
                        },
                    )?;
                    // PinNow, or ConcreteApplyWithin when the impl's OWN sort declares
                    // `requires` (so its dict threads) — the Unique-arm discipline. Only
                    // an impl this runtime can run is rewritten, a body or its host
                    // implementation; one with neither stays the spec op — except an `eq`'s
                    // member, which is pinned whatever backs it ([`pins_an_equality_member`]).
                    // Asked for a body alone, a host member was left as the spec op, which
                    // has no body: the program loaded clean and died at run time (MEASURED,
                    // `wi_c6gk8_known_type_call_test::a_higher_kinded_members_host_
                    // implementation_is_pinned`).
                    if op_is_interpretable(kb, impl_op) || pins_an_equality_member(kb, fn_sym, impl_op) {
                        classify_pin_or_apply_within(
                            kb,
                            occ,
                            fn_sym,
                            impl_op,
                            enclosing_sort,
                            None,
                            Some(&OpSupplyCtx {
                                subst: &subst,
                                caller_requires: env.enclosing_frame_chain(),
                                param_rigids: env.param_rigids(),
                                selected: &selections,
                                enclosing_op: env.enclosing_op(),
                                param_arg_types: &projection_receivers,
                                held: &held_views,
                            }),
                        )?;
                    }
                }
                return Ok(TypeResult {
                    ty: resolved_ret.clone(),
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }
            let carrier = receiver_carrier(
                kb,
                &op,
                spec_sort,
                &pos_call_params,
                named_args,
                pos_results,
                named_results,
            );
            // WI-20261122-CXR5B (§5.4's second amendment, `docs/design/spec-carrier-set.md`
            // decision 1): with no value at a parameter typed `Self`, the type expected at a
            // result typed `Self` fixes the provision's carrier, the provider whose value the
            // call answers. `let o: Ones = Src.make[T = Int64]()` is at `Ones`; read at no
            // carrier, `Ones` and `Twos` both answered `Src[T = Int64]`, and the call was
            // refused as a tie whose repair named the very expected type (g6, MEASURED).
            // The value the call answers is then a value of that provider, and so is its type:
            // the type expected, which is what the provider's `Self` is there.
            let carrier = match (&carrier, &expected) {
                (ReceiverCarrier::NotApplicable, Some(exp))
                    if spec_is_self_representing(kb, kb.canonical_sort_sym(spec_sort))
                        && carrier_sort_of_value(kb, &op.return_type)
                            .is_some_and(|r| same_sort_canonical(kb, r, spec_sort)) =>
                {
                    // A provider of the spec that supplies the operation: an expected type that
                    // provides nothing names no provision, and one that supplies no member that
                    // runs (`Relation` for `LogicalStream.guard`) leaves the call to the refusal
                    // it had, "nothing can run" — taken as the carrier, the call reached no
                    // candidate, loaded clean and died at run (MEASURED, `wi_ck7pp`'s case 4).
                    match concrete_receiver_carrier(kb, spec_sort, exp).filter(|&sort| {
                        sort_provides(kb, sort, spec_sort)
                            && spec_op_suppliers_for_carrier(kb, spec_sort, sort, fn_sym, op_short_sym)
                                .iter()
                                .any(|supplier| op_is_executable(kb, supplier.target))
                    }) {
                        Some(sort) => {
                            let exp = expand_sorts_deep(kb, exp, SlotVar::Flexible);
                            // What the call fixed of the spec holds at the provider: a type
                            // expected that contradicts it is no type of this call's value.
                            if let Some(actual) = self_result_contradicts_expected(
                                kb,
                                &subst,
                                spec_sort,
                                sort,
                                &exp,
                                &op.return_type,
                            ) {
                                return Err(TypeError::TypeMismatch {
                                    site: TypeError::here(),
                                    span,
                                    context: TypeErrorContext::OperationReturn {
                                        op_name: fn_sym,
                                        surface: surface_of(kb, occ, fn_sym),
                                    },
                                    expected: exp,
                                    quoted: None,
                                    actual,
                                });
                            }
                            resolved_ret = exp.clone();
                            ReceiverCarrier::Concrete(GoalCarrier {
                                sort,
                                args: receiver_type_args(kb, &exp),
                                at_slot: false,
                            })
                        }
                        None => carrier,
                    }
                }
                _ => carrier,
            };
            // WI-20261122-CXR5B (§5.4's second amendment; c3/g4 of `docs/design/spec-carrier-set.md`)
            // — and so does a bracket naming the provider, where no value and no expected type
            // fixed it: `Src.next(Src.make[Src = Ones]())`. The provider's provision is at its
            // own type-vars, so what the call leaves open stays open, and a result typed `Self`
            // is a value of the provider (`Ones`, at `?`), as the expected type makes it. Read at
            // no carrier, as a goal writing none of the spec's type-vars, the call matched no
            // provision and was refused "the call selected `Ones` …, which provides no instance
            // at these bindings" (g4, MEASURED) — the bracket g3's refusal offers. Held to the
            // arm's own test: a provider of the spec that supplies a member that runs.
            let carrier = match (&carrier, pinned_witness_for(kb, &selections, spec_sort)) {
                (ReceiverCarrier::NotApplicable, Some(named))
                    if spec_is_self_representing(kb, kb.canonical_sort_sym(spec_sort))
                        && sort_provides(kb, named, spec_sort)
                        && spec_op_suppliers_for_carrier(kb, spec_sort, named, fn_sym, op_short_sym)
                            .iter()
                            .any(|supplier| op_is_executable(kb, supplier.target)) =>
                {
                    // The provider at its own type-vars, each the type the call fixed the spec's
                    // type-var its provision binds to it (`Ones provides Src[T = T]`: `Src.T` is
                    // `Ones.T`); one the call left open stays open. Typed bare, the result of
                    // `Src.make[Src = Ones, T = Int64]()` was `Ones[T = o.T]`, and a use at
                    // `Ones[T = Int64]` was refused (found by /code-review).
                    // Each fixed type on whichever carrier it rides: read off a term alone, a
                    // `T = Int64` written through an alias occurrence was left out, and the
                    // result typed bare again (WI-20261128-X3HW2).
                    let mut own: Vec<(Symbol, Value)> = Vec::new();
                    for (spec_tv, bound) in provider_spec_view_bindings(kb, named, spec_sort).unwrap_or_default() {
                        let Some(p) = view_ref_symbol(kb, &bound).filter(|p| is_sort_param_symbol(kb, *p)) else {
                            continue;
                        };
                        let Some(vid) = type_param_vid_in_sort(kb, spec_sort, spec_tv) else {
                            continue;
                        };
                        if let Some(fixed) = spec_param_binding(kb, &subst, vid).filter(|b| type_is_ground(kb, b)) {
                            own.push((p, fixed));
                        }
                    }
                    let base = kb.make_sort_ref(named);
                    let at = if own.is_empty() {
                        Value::term(base)
                    } else {
                        parameterized_value(kb, base, &own, occ.span, occ.owner)
                    };
                    if carrier_sort_of_value(kb, &op.return_type)
                        .is_some_and(|r| same_sort_canonical(kb, r, spec_sort))
                    {
                        resolved_ret = at.clone();
                    }
                    ReceiverCarrier::Concrete(GoalCarrier {
                        sort: named,
                        args: receiver_type_args(kb, &at),
                        at_slot: false,
                    })
                }
                _ => carrier,
            };

            // WI-357: a concretely-dispatched self-receiver spec op (e.g.
            // `Stream.splitFirst` on a `List[Int]`) binds none of the spec's
            // own type parameters through argument unification — the argument
            // matched the *bare* `Stream` parameter, not `Stream[T]`. The
            // unbound `Stream.T` both leaves the return `?_` (a destructured
            // `pair(h, _)` gets `h : ?_`) and makes the dispatch goal abstract
            // (no impl matches → a spurious `requires Stream[…]` demand on the
            // caller). Recover the spec params from the receiver carrier's
            // provider fact (`List` provides `fact Stream[T = T]` ⇒ a
            // `List[Int]` as a `Stream` has `Stream.T = Int`) and re-walk the
            // return type so the element threads through and the dispatch goal
            // below is concrete.
            if let ReceiverCarrier::Concrete(recv) = &carrier {
                // WI-367: the spec params are usually already bound from this
                // carrier before expected-seeding (the early pass keys on the
                // op's PARENT sort), so this pass — keying on the dispatch-
                // resolved `spec_sort` — normally finds them filled and re-binds
                // nothing. It still runs as a fallback for the case where the
                // two resolve the spec to different symbols. `late_bound` records
                // whether it bound anything here.
                let late_bound = bind_spec_params_from_carrier(
                    kb,
                    &mut subst,
                    &op,
                    spec_sort,
                    recv.sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                );
                if late_bound {
                    resolved_ret = result_type(kb, &subst, &proj_return_type);
                }
                // Close the spec op's OWN polymorphic effect row at this
                // concrete carrier. The provider fact cannot yet bind the
                // effect parameter (effects aren't expressible as type
                // arguments — WI-301 / WI-320), so the spec op's `effects E`
                // walked to an unresolved row variable above. A concrete
                // carrier that provides the spec realizes that row as its
                // own effect; the only expressible case today is a pure
                // provider (`List`), so drop the still-unresolved row var
                // rather than surface it as a spurious `undeclared effect:
                // ?_`. Self-disabling: once a provider CAN bind `E`, the
                // label resolves and is no longer a bare var, so it is kept.
                //
                // Re-merge with the UNTOUCHED `arg_effects` rather than
                // filtering the merged set, so a genuinely polymorphic
                // effect contributed by the receiver argument itself is
                // never erased — only the spec op's own row is closed.
                //
                // WI-367: gate on the carrier binding succeeding EITHER here or
                // in the early pass (`carrier_bound`), not on `late_bound`
                // alone — the early pass now usually consumes the binding, but
                // the row still needs closing. This reproduces the pre-WI-367
                // condition exactly (effect-close ran iff the carrier bound a
                // spec param) while letting the element bind move earlier.
                if carrier_bound || late_bound {
                    effects = closed_op_row(
                        kb,
                        env.param_rigids(),
                        &substituted_op_effects,
                        &arg_effects,
                    );
                }
            }

            // WI-239: defer-to-requirement takes priority over provider-
            // based dispatch. If the spec op is reachable through the
            // enclosing sort's `requires` tree — directly (a frame slot)
            // or transitively (nested inside a direct requirement's
            // value) — the impl is selected at runtime from the threaded
            // requirement, so classify the deferral and skip dispatch.
            // The path's head is the direct frame slot; its tail is the
            // `requirement_at_sort` projection path (empty for a direct
            // require). The pre-WI-239 flat chain made transitive specs
            // direct slots, so `dispatch_spec_op_cached`'s direct-only
            // trigger covered them; under the direct-chain ABI the nested
            // case needs this tree walk.
            //
            // WI-841: unless the CALL SITE pinned this spec. Deferring is a FORWARD —
            // "the enclosing frame's dictionary answers this" — and explicit selection
            // outranks a forward exactly as it outranks a search (§4.1 tier 1). This
            // pre-check runs BEFORE dispatch and RETURNS, so without the gate the pin
            // is swallowed here and the twin gate inside `dispatch_spec_op_cached` is
            // never reached: measured, `Monoid.combine[Monoid = AnyM](a, b)` written
            // inside a sort that `requires Monoid[…]` computed the SEARCHED answer.
            // Two gates, because there are two places that decide to defer.
            //
            // WI-20261013-50ZMN: and BEFORE either walk, a call that says which
            // requirement of the enclosing declaration it reads is read from that one,
            // and one that does not say, where two cover it under two names, is refused
            // ([`read_requirement_by_name`]).
            if read_requirement_by_name(kb, env, occ, &subst, spec_sort, fn_sym, &selections, span)? {
                stamp_spec_op_supply(
                    kb,
                    env,
                    occ,
                    fn_sym,
                    &subst,
                    &selections,
                    &projection_receivers,
                    &held_views,
                    span,
                )?;
                return Ok(TypeResult {
                    ty: resolved_ret.clone(),
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }
            let pinned_spec = pinned_witness_for(kb, &selections, spec_sort).is_some();
            //
            // WI-1091 — THE OPERATION'S OWN `requires` IS READ AT THE SAME POINT, and
            // this is what makes the two spellings agree rather than merely coexist.
            //
            // The pre-check above is the whole of WI-239's rule — "defer-to-requirement
            // takes priority over provider-based dispatch" — and it read the SORT's chain
            // alone. WI-822 LEG 1 gave an operation's own `requires` real frame slots and
            // a call-site supply, and WI-1091 widened which dispatch outcomes may read
            // them; but reading them only from the outcome arms leaves the licence
            // INVISIBLE wherever dispatch resolves, which is the ordinary case.
            //
            // MEASURED, and it is what the ticket's acceptance turns on:
            // `probe(a: HT, b: HT) requires Monoid[T = HT] = Monoid.combine(a, b)` over a
            // GROUND `AddM` and a PARAMETRIC `AnyM`. At the abstract `HT` only `AnyM`
            // matches, so dispatch answers `Unique(AnyM.combine)` and pins the body at
            // load — no outcome arm is reached, no slot is read, and every call computes
            // `AnyM`'s 99. Including `probe[Monoid = AddM](2, 3)`, which is the SILENT
            // WRONG NUMBER WI-841 refused rather than ship. Its sort-level twin answers
            // 5/5/99 through this very pre-check.
            //
            // ORDER: the sort half is tried FIRST and this is its fallback, so no call the
            // sort chain already served can change hands. That is also the chain's own
            // order — an operation's slots follow its sort's ([`op_dict_entries`]) — and
            // `op_scoped_defer_location` answers in the COMPOSED numbering, so the two
            // arms hand `CallClass::DeferToRequirement` slots off one list.
            //
            // WI-20260929-6NMGQ: a call whose element is a lambda's unannotated parameter is
            // covered here by any requirement, the element being unsolved where the call is
            // typed; it is decided at the lambda's uses ([`classify_or_hold_deferral`]).
            // Proposal 074 stage 3: two providers of a sort with no parameter handed to the
            // operation, and nothing in the call says which.
            if !pinned_spec {
                handed_providers_tie(kb, env, &subst, spec_sort, fn_sym, span)?;
            }
            if let Some(class) = requirement_defer_class(
                kb,
                env,
                &subst,
                spec_sort,
                fn_sym,
                op_short_sym,
                pinned_spec,
            ) {
                classify_or_hold_deferral(
                    kb,
                    env,
                    occ,
                    &subst,
                    spec_sort,
                    pos_results,
                    named_results,
                    class,
                    span,
                    solving.as_deref_mut(),
                );
                stamp_spec_op_supply(
                    kb,
                    env,
                    occ,
                    fn_sym,
                    &subst,
                    &selections,
                    &projection_receivers,
                    &held_views,
                    span,
                )?;
                return Ok(TypeResult {
                    ty: resolved_ret.clone(),
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }
            // Proposal 074 stage 3: a sort with no parameter that nothing in scope hands a
            // provider of has its provider chosen at load, and the call runs through it.
            if !pinned_spec && env.in_evaluated_body() {
                if let Some(class) =
                    parameterless_provider_call(kb, env, spec_sort, fn_sym, op_short_sym, span)?
                {
                    classify(kb, occ, class);
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }

            // WI-350: an abstract spec receiver (`s : Stream[T]`, or an
            // unresolved receiver type) that the `requires` pre-check above
            // did not cover pins no concrete impl. Type through the spec
            // op's interface signature (`resolved_ret`, already walked
            // through the per-call subst) and leave the call as the spec
            // op — eval resolves the impl from the runtime value's own
            // sort. Skipping concrete dispatch is what keeps a ≥2-impl
            // self-receiver spec from resolving `Ambiguous` for a
            // legitimately abstract call.
            // Proposal 073 §2 — A CALL ON A VALUE OF AN ABSTRACT TYPE runs the member the
            // value's instance holds: the receiver is a pair, and its dictionary names the
            // member where the call runs. Nothing is left to choose from the value.
            if carrier == ReceiverCarrier::Abstract && env.in_evaluated_body() {
                if let Some(abstract_sort) = instance_receiver_sort(
                    kb,
                    &op,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                )
                .and_then(|abstract_sort| Some((abstract_sort, instance_member(kb, abstract_sort, fn_sym)?)))
                {
                    let (abstract_sort, member) = abstract_sort;
                    occ.set_classification(CallClass::OnInstance {
                        spec_op_sym: fn_sym,
                        abstract_sort,
                        member,
                    });
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            if carrier == ReceiverCarrier::Abstract {
                // WI-325 exception: a spec that warrants the abstract check but
                // has NO provider at all (a user-defined, wholly-unimplemented
                // spec) has no runtime witness to defer to — every call will
                // fail at first dispatch. Fall through to the dispatch
                // `NoCandidates` arm so that case is surfaced at type-check
                // (that arm still returns the same interface type, just with the
                // diagnostic attached). Specs with ≥1 provider — and host
                // built-ins, which deliberately have none and don't warrant the
                // check — take the deferring early return.
                let has_witness = spec_has_any_providers(kb, spec_sort)
                    || !spec_warrants_abstract_check(kb, spec_sort);
                if has_witness {
                    // The receiver's value is some provider where the clause runs: the call is
                    // dispatched through the dictionary a condition of the clause reads.
                    if env.clause_supplies_requirements(pos_args, named_args) {
                        dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                    }
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            // WI-598: a CARRIER-PARAM spec op whose receiver is typed at an ABSTRACT SPEC — a
            // value whose static type is `FiniteStream` (`Dictionary.ops`' declared return),
            // which provides FiniteCollection and has no representation of its own — is a
            // call at an abstract type, run on the instance the value is (proposal 073 §2,
            // the block below). MEASURED (WI-20261105-C6GK8): dispatched by the ordinary
            // route instead, `collect(fs())` over `fs() -> FiniteStream[T = Int64, E = {}] =
            // [1, 2, 3]` is pinned to `FiniteStream.collect`, and the run time entered
            // `List.collect` with `FiniteStream`'s dictionary and panicked at the frame push.
            //
            // A CONCRETE carrier that provides the spec only through a chain of provisions is
            // dispatched below like any other (073 §1); see the rest of the chain and WI-496's
            // fallback after the dispatch.
            //
            // WI-1027 — that test is asked THROUGH
            // [`statically_pinned_carrier`], and the answer is kept, because the two
            // consumers of it in this frame must not each pay for it: `carrier_is_abstract_-
            // spec` reaches `sort_has_constructors`, which `format!`s a prefix and SCANS
            // every qualified name in the KB. One evaluation per call site, shared with the
            // supplier-tie guard below. (The self-receiver arm passes `None` for the carrier
            // param, so it cannot reach the predicate at all.)
            // WI-20260828-EKWDC: ONE ask, two readings — `dispatch_carrier` is what the
            // goal is built from (sort AND the receiver's own arguments), `carrier_sym` its
            // sort alone, for the readers that ask only about carrier identity. Derived and
            // not re-asked, so the two cannot name different carriers.
            let dispatch_carrier = statically_pinned_carrier(kb, &carrier, None, Some(spec_sort));
            let carrier_sym = dispatch_carrier.as_ref().map(|c| c.sort);
            let pinned_carrier =
                statically_pinned_carrier(kb, &carrier, carrier_param_sym, Some(spec_sort))
                    .map(|c| c.sort);
            // Proposal 073 §2 — the carrier-parameter twin of the call on an instance above:
            // `collect(fs())` over an `fs()` typed `FiniteStream` runs the member the
            // instance holds (this was WI-598's deferral to the value).
            if carrier_param_sym.is_some() && env.in_evaluated_body() {
                if let Some(abstract_sort) = instance_receiver_sort(
                    kb,
                    &op,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                )
                .and_then(|abstract_sort| Some((abstract_sort, instance_member(kb, abstract_sort, fn_sym)?)))
                {
                    let (abstract_sort, member) = abstract_sort;
                    occ.set_classification(CallClass::OnInstance {
                        spec_op_sym: fn_sym,
                        abstract_sort,
                        member,
                    });
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            if carrier_param_sym.is_some() && pinned_carrier.is_none() && env.in_evaluated_body() {
                if let Some(class) = call_at_own_instance(
                    kb,
                    env,
                    &subst,
                    &op,
                    fn_sym,
                    spec_sort,
                    &pos_call_params,
                    named_args,
                    pos_results,
                    named_results,
                ) {
                    occ.set_classification(class);
                    stamp_spec_op_supply(
                        kb,
                        env,
                        occ,
                        fn_sym,
                        &subst,
                        &selections,
                        &projection_receivers,
                        &held_views,
                        span,
                    )?;
                    return Ok(TypeResult {
                        ty: resolved_ret.clone(),
                        env: env.clone(),
                        effects,
                        node: Rc::clone(occ),
                    });
                }
            }
            if carrier_param_sym.is_some() && pinned_carrier.is_none() {
                // An open carrier: the clause's condition, as at the abstract receiver above.
                if env.clause_supplies_requirements(pos_args, named_args) {
                    dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                }
                stamp_spec_op_supply(
                    kb,
                    env,
                    occ,
                    fn_sym,
                    &subst,
                    &selections,
                    &projection_receivers,
                    &held_views,
                    span,
                )?;
                return Ok(TypeResult {
                    ty: resolved_ret.clone(),
                    env: env.clone(),
                    effects,
                    node: Rc::clone(occ),
                });
            }

            // WI-829: thread the call-site σ into the dispatch defer trigger so a
            // sole coarse cover whose compound element σ-disagrees (shallow-vs-deep)
            // does NOT re-defer here after `find_requires_location` above already
            // refused it — construction of the deeper dictionary runs instead.
            //
            // Asked of the call's own spec and, along a chain of provisions, of an intermediate
            // spec's member (below), so the two ask with one set of arguments.
            let dispatch = |kb: &mut KnowledgeBase,
                            subst: &Substitution,
                            spec: Symbol,
                            short: Symbol,
                            carrier: Option<GoalCarrier>| {
                let sigma = SigmaCtx {
                    subst,
                    param_rigids: env.param_rigids(),
                };
                dispatch_spec_op_cached(
                    kb,
                    subst,
                    spec,
                    short,
                    enclosing_requires,
                    carrier,
                    Some(&sigma),
                    &selections,
                    env.sub_goal_requires(),
                )
            };
            // A call written in a member of a provider with values of its own, of a spec that
            // provider provides, runs for the value the member was given (`Mid.other(m: Self) =
            // Sp.name()` runs for `m`), as `parameterless_provider_call` reads it: while its own
            // dispatch runs, that provider implements an operation through its providers too
            // (`synth::implements_operation`, decided with the user 2026-12-17).
            let for_an_argument = env
                .enclosing_sort()
                .filter(|&enclosing| {
                    sort_class(kb, enclosing) == SortClass::OwnValues
                        && entered_at_an_instance_of(kb, env, spec_sort)
                })
                .map(|enclosing| call_for_an_argument(kb, enclosing, spec_sort));
            let (mut outcome, mut resolved_tree) =
                dispatch(kb, &subst, spec_sort, op_short_sym, dispatch_carrier.clone());
            drop(for_an_argument);
            // THE REST OF A CHAIN OF PROVISIONS (proposal 073 §1, WI-20261105-C6GK8). The
            // provision a dispatch selects may be an intermediate spec's (`Mid provides Top[C =
            // Self]`), and it answers with that spec's own member, which receives on `Self`: a
            // spec operation the concrete carrier answers in its turn, by its own member or by
            // the intermediate's default where it writes none. `Top.get(box(n: 7))` over `Box
            // provides Mid` is what `Mid.get(box(n: 7))` is. The member is dispatched as a call
            // of it is — under its own name, at the receiver's carrier, its spec's parameters
            // bound from that carrier's provision at the receiver's type — and what that
            // dispatch refuses (two suppliers, an unmet condition, a tie) is the call's refusal.
            // MEASURED on the tree before: a body-less `Mid.get` left the call loaded and
            // answering nothing; over a bodied one an operation body answered `Box.get` by eval's
            // carrier override and a rule body `Mid.get`'s default; `Stream.splitFirst(chained(…))`
            // over a `Mid` declaring `splitFirst` was dispatched by value at every call.
            //
            // The member the kept tree was dispatched for, with the substitution that binds its
            // spec: the call is classified as a call of it below, so the dictionary the tree
            // builds is read in the layout it was built in.
            let mut chain_member: Option<(Symbol, Substitution)> = None;
            // The member whose dispatch refused, which the refusal names: its repair (a bracket
            // naming one of two providers of `Mid`) is written on a call of it, not of `Top.get`.
            let mut chain_refused_at: Option<Symbol> = None;
            // The carrier's sort, read off what the dispatch was built from; the receiver whole
            // only once a member to follow is found.
            let chain_carrier_sort = match (&dispatch_carrier, &carrier_param_info) {
                (Some(goal_carrier), _) => Some(goal_carrier.sort),
                (None, Some(_)) => pinned_carrier
                    .map(|c| kb.canonical_sort_sym(kb.type_arg_owner(c).unwrap_or(c))),
                (None, None) => None,
            };
            let mut chain_receiver: Option<(GoalCarrier, Value)> = None;
            let mut visited: SmallVec<[Symbol; 4]> =
                SmallVec::from_elem(kb.canonical_sort_sym(spec_sort), 1);
            while let (DispatchOutcome::Unique(target), Some(carrier_sort)) =
                (&outcome, chain_carrier_sort)
            {
                let target = *target;
                // A member of another spec, receiving on that spec's `Self`. The carrier's own
                // member — the answer at nearly every call (`Int64.add`) — is none, and ends it.
                let Some(member_spec) =
                    spec_op_parent_sort(kb, target).map(|s| kb.canonical_sort_sym(s))
                else {
                    break;
                };
                if member_spec == carrier_sort || visited.contains(&member_spec) {
                    break;
                }
                let receives_on_self = crate::kb::op_info::with_op_signature(kb, target, |sig| {
                    self_receiver_param_index(kb, &sig.params, member_spec).is_some()
                })
                .unwrap_or(false);
                if !receives_on_self {
                    break;
                }
                visited.push(member_spec);
                if chain_receiver.is_none() {
                    chain_receiver = match (&dispatch_carrier, &carrier_param_info) {
                        (Some(goal_carrier), _) => {
                            self_receiver_param_index(kb, &op.params, spec_sort)
                                .and_then(|idx| {
                                    supplied_arg_type(
                                        kb,
                                        &op.params,
                                        &pos_call_params,
                                        idx,
                                        pos_results,
                                        named_args,
                                        named_results,
                                    )
                                })
                                .map(|recv_ty| (goal_carrier.clone(), recv_ty))
                        }
                        (None, Some((_, _, recv_ty, ..))) => {
                            let args = receiver_type_args(kb, recv_ty);
                            Some((GoalCarrier { sort: carrier_sort, args, at_slot: false }, recv_ty.clone()))
                        }
                        (None, None) => None,
                    };
                }
                let Some((chain_carrier, recv_ty)) = chain_receiver.clone() else {
                    break;
                };
                let mut member_subst = match &chain_member {
                    Some((_, at)) => at.clone(),
                    None => subst.clone(),
                };
                bind_spec_params_from_provision(
                    kb,
                    &mut member_subst,
                    member_spec,
                    chain_carrier.sort,
                    &recv_ty,
                    None,
                );
                let member_short = {
                    let short = kb.local_name_of(target).to_string();
                    kb.intern(&short)
                };
                let (next, tree) =
                    dispatch(kb, &member_subst, member_spec, member_short, Some(chain_carrier));
                match next {
                    DispatchOutcome::Unique(member) if member != target => {
                        outcome = DispatchOutcome::Unique(member);
                        resolved_tree = tree;
                        chain_member = Some((target, member_subst));
                    }
                    // The intermediate's member is the carrier's answer: it writes none of its own.
                    DispatchOutcome::Unique(_) => break,
                    refused @ (DispatchOutcome::NoMatch { .. }
                    | DispatchOutcome::Ambiguous(_)
                    | DispatchOutcome::Unsupplied(_)) => {
                        outcome = refused;
                        resolved_tree = tree;
                        chain_refused_at = Some(target);
                        break;
                    }
                    DispatchOutcome::NoCandidates | DispatchOutcome::Deferred => break,
                }
            }
            // WI-508: a NULLARY spec op (`new() -> C`, carrier only in the
            // RESULT) gets no carrier from value args. Resolve the carrier from the EXPECTED
            // RETURN TYPE (a concrete annotation pins it) or, failing that, from
            // a UNIQUE provider (information hiding); 2+ providers with nothing
            // pinning the carrier is a loud ambiguity. A `requires`-covered call
            // (a generic consumer over `requires MutableCollection`) already
            // took the Deferred path in `dispatch_spec_op_cached`, so this only
            // fires for the concrete / standalone call — or for a sibling called in a
            // member of the spec, which runs at the instance it was entered with.
            let outcome =
                if op.params.is_empty() && matches!(outcome, DispatchOutcome::NoCandidates) {
                    let entered_at_instance = entered_at_an_instance_of(kb, env, spec_sort);
                    resolve_nullary_result_carrier(
                        kb,
                        spec_sort,
                        fn_sym,
                        &resolved_ret,
                        entered_at_instance,
                    )
                    .unwrap_or(DispatchOutcome::NoCandidates)
                } else {
                    outcome
                };
            // A MEMBER THAT NAMES ITS SORT IN ITS RESULT ALONE, at a sort with parameters,
            // where the dispatch found nothing or landed on the member itself — the call's
            // carrier is the sort (kernel-language.md §5.4), whose own member runs nothing.
            // The ground case is asked above as well, before the dispatch
            // ([`unselectable_spec_operation_call`]), which is what reaches a result-only
            // member WITH a default body — that call never comes here; this one waits for the
            // dispatch because the type
            // expected of the result binds the sort's parameters, and a provision at that
            // binding answers (`IntBag provides Bag[T = Int64]` answers `Bag.empty()` at
            // `Bag[T = Int64]` — MEASURED, refused when this was asked before the dispatch).
            // MEASURED on the tree before (WI-20261017-CK7PP): `Set.insert(Set.empty(), 1)`
            // and `LogicalStream.guard(true)` loaded and died `OperationBodyMissing`.
            let reached_the_sort_itself = match &outcome {
                DispatchOutcome::NoCandidates => pinned_carrier.is_none(),
                DispatchOutcome::Unique(target) => {
                    kb.canonical_sym(*target) == kb.canonical_sym(fn_sym)
                        && pinned_carrier.is_none_or(|c| same_sort_canonical(kb, c, spec_sort))
                }
                DispatchOutcome::Deferred
                | DispatchOutcome::Ambiguous(_)
                | DispatchOutcome::Unsupplied(_)
                | DispatchOutcome::NoMatch { .. } => false,
            };
            if env.in_evaluated_body()
                && reached_the_sort_itself
                && runs_nothing_of_its_own(kb, fn_sym)
                && signature_carrier(kb, fn_sym, spec_sort) == Some(SignatureCarrier::ResultOnly)
                && nothing_in_scope_selects(kb, env, spec_sort)
            {
                let canon = kb.canonical_sym(fn_sym);
                return Err(TypeError::CallOfUnselectableSpecOperation {
                    span,
                    op: fn_sym,
                    spec: spec_sort,
                    reached: fn_sym,
                    clauses: kb.has_clauses_under(canon) || kb.has_clauses_under(fn_sym),
                    result_only: true,
                    provided: spec_has_any_providers(kb, spec_sort),
                });
            }
            // A CARRIER THAT SUPPLIES NO MEMBER, where the member called runs nothing
            // (kernel-language.md §5.4): the dispatch resolves the carrier's provision and
            // lands on `fn_sym` itself, which has no body, host mapping or builtin. MEASURED
            // on the tree before (WI-20261017-CK7PP): `LogicalStream.mplus(r, r)` and
            // `r.mplus(r)` over `r: Relation[T = Int64, E = {}]` loaded clean — `Relation`
            // provides `LogicalStream` by a forwarding row the provision check reads as a
            // sub-interface (`provider_owes_operations`) and supplies none of its
            // construction members — and died `OperationBodyMissing`. Asked of the carrier
            // the call names at load only; a value's carrier is the run's to find.
            //
            // THE DISPATCH LANDS ON `fn_sym` FOR A SUPPLIER IT DOES NOT READ, so the
            // carrier's suppliers are asked by every route ([`spec_op_suppliers_for_carrier`]):
            // an instance fact's operation binding (WI-431), a witness's member, a later
            // load's fill. MEASURED: asked of the dispatch alone, eleven rows over those
            // routes were refused, `wi431_instance_fact_coverage_test` among them.
            if env.in_evaluated_body() {
                if let (DispatchOutcome::Unique(target), Some(carrier)) = (&outcome, pinned_carrier) {
                    if kb.canonical_sym(*target) == kb.canonical_sym(fn_sym)
                        && !same_sort_canonical(kb, carrier, spec_sort)
                        && runs_nothing_of_its_own(kb, fn_sym)
                        && !spec_op_suppliers_for_carrier(kb, spec_sort, carrier, fn_sym, op_short_sym)
                            .iter()
                            .any(|supplier| op_is_executable(kb, supplier.target))
                    {
                        return Err(TypeError::CarrierSuppliesNoMember {
                            span,
                            op: fn_sym,
                            spec: spec_sort,
                            carrier,
                        });
                    }
                }
            }
            // WI-1027 — the BODY-LESS half of WI-1012's load refusal, raised ONCE above
            // the outcome arms rather than at each of them (the "refuse above the returns,
            // do not enumerate them" discipline WI-839's review adopted and WI-841's
            // `check_selection_bindings` placement follows). The rule, the two narrowing
            // clauses and the measurements are at [`arbitrate_unarbitrated_supplier_tie`];
            // what has to be said HERE is only what is local to this frame.
            //
            // THE CARRIER IS NOT `carrier_sym`. That reading made the whole guard inert on
            // its own fixtures — MEASURED, and it read as "loads clean". `carrier_sym` is
            // the SELF-RECEIVER carrier, which `dispatch_spec_op_cached` takes because that
            // is the shape the per-call subst does NOT pin; every fixture this ticket
            // drives is the CARRIER-PARAM shape (`describe(x: T)`), whose carrier is
            // `carrier_param_sym`. `statically_pinned_carrier` is asked for both.
            //
            // EXHAUSTIVE, not a guarded wildcard, and for the reason `resolve_inner` states
            // 5500 lines below in this same file: a `!matches!(…)` test would default a
            // sixth `DispatchOutcome` to GUARDED, so a new variant that raises on its own
            // account would silently have its targeted diagnostic pre-empted by this
            // general one, with no reachability lint. The two excluded outcomes each name
            // something this refusal cannot — a provision tie carries `InstanceTie`'s
            // provider symbols and its own `TieRepair` (a bracket binding the DISPATCH
            // slot), and `DispatchNoMatch` says the dispatch resolved nothing at all.
            //
            // THE EXCLUSION USED TO COST SOMETHING, and WI-1032 closed it — kept here
            // because the shape is the one a reader will try next. When the carrier ALSO
            // self-provides the spec, this route-1-vs-route-2 tie used to reach `Ambiguous`
            // instead and print `Leaf, Leaf` with `TieRepair::ValueDirected`, the exact
            // rendering WI-1012 gave the supplier tie its own variant to avoid. The repair
            // was NOT to reword `render_instance_tie`: the two provisions AGREE as
            // provisions (an op binding is not a type-param binding, so it reaches no
            // `Candidate` field), so `collect_provides_candidates` now collapses them to
            // one and the conflict arrives HERE, where the routes can be named.
            let outcome_raises_on_its_own_account = match outcome {
                DispatchOutcome::Ambiguous(_)
                | DispatchOutcome::Unsupplied(_)
                | DispatchOutcome::NoMatch { .. } => true,
                DispatchOutcome::NoCandidates
                | DispatchOutcome::Unique(_)
                | DispatchOutcome::Deferred => false,
            };
            // TIER 1 outranks this refusal, as it outranks BOTH defer triggers for the same
            // reason: the author named a provider, so nothing here is unselected. Reads the
            // `pinned_spec` the WI-841 pre-check already computed rather than asking again
            // — `pinned_witness_for`'s own doc records "one statement said four times" as
            // the typer's standing hazard, and a re-ask would keep the old semantics with
            // no compile error once 058 phase 3b makes the gate slot-precise.
            if !outcome_raises_on_its_own_account && !pinned_spec {
                if let Some(pinned_carrier) = pinned_carrier {
                    // WI-861: the supplier the rung named is DISCARDED here, and only here
                    // — this frame selects nothing. `dispatch_spec_op_cached` above already
                    // resolved the call, reading the same rung one layer down at
                    // `resolve_inner`, and lands on the same provider. The DOT caller,
                    // which does select, keeps the answer.
                    let _rung_answer = arbitrate_unarbitrated_supplier_tie(
                        kb,
                        spec_sort,
                        pinned_carrier,
                        fn_sym,
                        op_short_sym,
                        SelectionSite::of_call(!env.in_rule_own_term()),
                        span,
                    )?;
                }
            }
            match outcome {
                DispatchOutcome::NoCandidates => {
                    // A call that names its witness is never here: its goal is resolved at that
                    // witness or refused by the resolution's step 0 (`resolve_at_goal`), so
                    // `Store.peek[Store = CB](s)` at a `Buf[T = Int64, N = String]` beside `CB`
                    // at `N = Bool` is refused there, naming `CB` (WI-20261003-FFY4R; it was
                    // refused below, after a `NoCandidates`).
                    debug_assert!(
                        !pinned_spec,
                        "a goal the call names its witness for is never `NoCandidates`"
                    );
                    // WI-606: a CONCRETE receiver carrier that statically declares a
                    // runnable override of this self-receiver spec op, yet the dispatch
                    // found no candidate — because the spec op's provision `requires`
                    // (`Stream requires EffectsRuntime[E]`) does not discharge against the
                    // carrier's ABSTRACT effect row (`Mapped provides Stream[E = {ES,
                    // EF}]`, ES/EF the enclosing witness's own rows). The override IS the
                    // runtime target (a qualified `Mapped.splitFirst(m)` static call pins
                    // it), so `PinNow` to it and defer the effect-row discharge to eval —
                    // instead of demanding a spurious `requires Stream` on the enclosing
                    // sort. `resolved_ret` was already threaded from the impl's own return
                    // (the projection-elimination fallback above). `concrete_self_receiver_-
                    // override` gates on a genuine self-receiver override (not a coincidental
                    // same-named member), so a carrier WITHOUT one resolves `None` and falls
                    // through to the WI-325 pass-through / abstract-coverage demand unchanged;
                    // a carrier whose dispatch resolved `Unique` never reaches here.
                    if let Some((impl_op, impl_info)) = carrier_sym
                        .filter(|_| self_recv_spec.is_some())
                        .and_then(|c| {
                            concrete_self_receiver_override(
                                kb,
                                c,
                                fn_sym,
                                op_short_sym,
                                op.params.len(),
                            )
                        })
                    {
                        effects = effects_of_pinned_call(
                            kb,
                            flow,
                            impl_op,
                            Some(&impl_info),
                            &op,
                            &call_view,
                            &subst,
                            span,
                            RowAtPin {
                                arg_effects: &arg_effects,
                                spec_row: &mut *spec_row,
                                before: effects,
                            },
                        )?;
                        classify_pin_or_apply_within(
                            kb,
                            occ,
                            fn_sym,
                            impl_op,
                            enclosing_sort,
                            None,
                            Some(&OpSupplyCtx {
                                subst: &subst,
                                caller_requires: env.enclosing_frame_chain(),
                                param_rigids: env.param_rigids(),
                                selected: &selections,
                                enclosing_op: env.enclosing_op(),
                                param_arg_types: &projection_receivers,
                                held: &held_views,
                            }),
                        )?;
                        return Ok(TypeResult {
                            ty: resolved_ret.clone(),
                            env: env.clone(),
                            effects,
                            node: Rc::clone(occ),
                        });
                    }
                    // WI-883 — A CALL THAT NAMES A CARRIER WITH NO CANDIDATE: the carrier
                    // provides no such spec, and the call is refused here rather than
                    // passed through to die at eval with "operation has no body". The
                    // enclosing operation's own `requires` is exempt — an ASSUMPTION its
                    // callers discharge (058 §3.9), the licence WI-562 grants below — and
                    // so is a host-implemented callee (see the helper). An abstract
                    // carrier names nothing and falls through to WI-325.
                    //
                    // AN OPERATION BODY — or a constant's value, which the evaluator runs
                    // as one (`TypingEnv::in_evaluated_body`) — AND A RULE BODY'S CALL OF A
                    // MEMBER WITH NO ARGUMENT AT THE SPEC'S CARRIER ([`judged_at_the_call`]).
                    // Any other rule-body spec-op call has its own owner,
                    // `check_rule_body_requirements`, which reads the carrier off the call's
                    // arguments; answering here too gave one call two diagnoses, and refused
                    // the declared clause `wi642…::declared_in_body_requires_loads_clean`
                    // pins as legal.
                    let judged_here = judged_at_the_call(kb, env, fn_sym, spec_sort);
                    if judged_here && !op_requires_covers_call(kb, env, &subst, spec_sort) {
                        let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                        let carrier =
                            pinned_carrier.or_else(|| unclassified_goal_carrier(kb, &goal));
                        let arg_carriers = call_arg_carriers(
                            kb,
                            &op.params,
                            &pos_call_params,
                            pos_results,
                            named_args,
                            named_results,
                            &subst,
                        );
                        let body = if env.enclosing_op().is_some() {
                            CallBody::Operation
                        } else if env.in_rule_body() {
                            CallBody::Rule
                        } else {
                            CallBody::Constant
                        };
                        // A requirement of the spec the operation declares, which does not
                        // cover the call (`op_requires_covers_call` answered no).
                        let declares = env
                            .op_requires()
                            .iter()
                            .any(|r| same_sort_canonical(kb, r.required_sort, spec_sort));
                        // WI-20261122-CXR5B (decision 1) — the carriers the call's arguments
                        // fix that no provision binds together, the rule body's question
                        // ([`carriers_no_provision_binds`]), FIRST: for a spec with a dictionary
                        // and two or more type-vars it is asked wherever they stand. Asked after
                        // the carrier at the spec's single carrier parameter, `Sp.get(foo)` with
                        // no provision at `A = Foo` was refused "`Foo` provides no `Sp`" with `A`
                        // declared first and "no provision binds `A = Foo`" with `B` first.
                        if !host_implements_at_any_carrier(kb, fn_sym) {
                            match carriers_no_provision_binds(kb, fn_sym, spec_sort, &arg_carriers) {
                                Some(GuardRefusal::NoProvision(bindings)) => {
                                    return Err(TypeError::NoProvisionAtCarriers {
                                        span,
                                        callee_op: fn_sym,
                                        spec_sort_sym: spec_sort,
                                        bindings: bindings.into_vec(),
                                        body,
                                        declares,
                                    });
                                }
                                // The carrier parameter's own question is the goal's carrier's,
                                // read below.
                                Some(GuardRefusal::Carrier(_)) | None => {}
                            }
                        }
                        if let Some(refusal) = carrier
                            .and_then(|c| unprovided_spec_at_carrier(kb, &goal, c, fn_sym, span))
                        {
                            return Err(refusal);
                        }
                        // … and a carrier that is no sort at all: a tuple or an arrow.
                        if let Some(refusal) = unprovided_spec_at_former(kb, &goal, fn_sym, span) {
                            return Err(refusal);
                        }
                        if !host_implements_at_any_carrier(kb, fn_sym) {
                            // WI-20261122-CXR5B (e7 of `docs/design/spec-carrier-set.md`) — A
                            // SELF-REPRESENTING spec's call with no `Self` value names no carrier
                            // (the provider), and the reads above ask one at the spec's single
                            // parameter. What it fixes is read off σ: where no provision of the
                            // spec is at it, nothing can run the call (decision 1). Passed
                            // through, `Holder.peek(crate(n: 5))` beside `Bag provides Holder[C =
                            // Box]` loaded clean and died at run, "operation has no body"
                            // (MEASURED); a spec with a dictionary refused it here already.
                            // Only for a spec something provides: a sort nothing provides is no
                            // provision's to answer, and its own body-less operations are
                            // symbolic algebra left as data (`Set.empty[T = Int64]()`, which a
                            // first cut refused in six suites).
                            if carrier.is_none()
                                && spec_is_self_representing(kb, kb.canonical_sort_sym(spec_sort))
                                && spec_has_any_providers(kb, spec_sort)
                            {
                                let mut fixed: Vec<(Symbol, Value)> = Vec::new();
                                let mut named: Vec<(Symbol, Symbol)> = Vec::new();
                                for tv in sort_carrier(kb, spec_sort).type_vars {
                                    let Some(vid) = type_param_vid_in_sort(kb, spec_sort, tv) else {
                                        continue;
                                    };
                                    let Some(b) =
                                        spec_param_binding(kb, &subst, vid).filter(|b| type_is_ground(kb, b))
                                    else {
                                        continue;
                                    };
                                    if let Some(sort) = carrier_sort_of_value(kb, &b) {
                                        named.push((tv, sort));
                                        fixed.push((tv, b));
                                    }
                                }
                                if !fixed.is_empty() && !a_provision_meets_fixed(kb, spec_sort, &fixed) {
                                    return Err(TypeError::NoProvisionAtCarriers {
                                        span,
                                        callee_op: fn_sym,
                                        spec_sort_sym: spec_sort,
                                        bindings: named,
                                        body,
                                        declares,
                                    });
                                }
                            }
                        }
                    }
                    // A CARRIER THAT LEAVES A SLOT UNFIXED where only provisions at instances
                    // of it would answer (WI-20261005-SGXYH, §5.2): passed through, the run
                    // time's dispatch answered with the one such provision, or raised
                    // `AmbiguousSpecOpDispatch` between two (MEASURED). A covering `requires` of
                    // the enclosing operation answers the slot as it stands (a selected witness
                    // does too, in the resolution). In a rule body as in an operation body
                    // (060.1 §1): no guard can be written at the instance.
                    if !op_requires_covers_call(kb, env, &subst, spec_sort) {
                        let sigma = SigmaCtx {
                            subst: &subst,
                            param_rigids: env.param_rigids(),
                        };
                        let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                        if let Some(refusal) = unfixed_slot_at_call(
                            kb,
                            &goal,
                            &sigma,
                            fn_sym,
                            span,
                        ) {
                            return Err(refusal);
                        }
                    }
                    // Proposal 073 §1 — NOTHING AT RUN TIME FINDS WHAT LOAD DID NOT: a call
                    // of a spec something provides, at a callee the host does not implement,
                    // is decided by the provision answering at the call's types, read with
                    // what the call leaves open as open — or refused here. It was left as
                    // the spec op for the value to choose ("an instance by a route the goal
                    // did not match").
                    if judged_here
                        && !op_requires_covers_call(kb, env, &subst, spec_sort)
                        && spec_has_any_providers(kb, spec_sort)
                        && !host_implements(kb, fn_sym)
                    {
                        let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                        let carrier =
                            pinned_carrier.or_else(|| unclassified_goal_carrier(kb, &goal));
                        let sigma = SigmaCtx {
                            subst: &subst,
                            param_rigids: env.param_rigids(),
                        };
                        let at_carrier = dispatch_carrier.clone();
                        let (outcome, tree) = resolve_at_open_goal(
                            kb,
                            env,
                            &subst,
                            spec_sort,
                            op_short_sym,
                            at_carrier,
                            &selections,
                            &sigma,
                        );
                        match outcome {
                            DispatchOutcome::Unique(target) if tree.is_some() => {
                                classify_pin_or_apply_within(
                                    kb,
                                    occ,
                                    fn_sym,
                                    target,
                                    enclosing_sort,
                                    tree,
                                    Some(&OpSupplyCtx {
                                        subst: &subst,
                                        caller_requires: env.enclosing_frame_chain(),
                                        param_rigids: env.param_rigids(),
                                        selected: &selections,
                                        enclosing_op: env.enclosing_op(),
                                        param_arg_types: &projection_receivers,
                                        held: &held_views,
                                    }),
                                )?;
                                return Ok(TypeResult {
                                    ty: resolved_ret.clone(),
                                    env: env.clone(),
                                    effects,
                                    node: Rc::clone(occ),
                                });
                            }
                            // A goal no sort heads, all of it values (`Sized[N = 4]`), is
                            // refused naming the goal itself, where it fixes every parameter;
                            // one that leaves a parameter open is the missing `requires` below.
                            //
                            // A RIGID INSIDE A BINDING IS DETERMINED, as a projection is
                            // (WI-20261215-7G384): a type parameter of the caller's, a slot its
                            // signature leaves unwritten (`b.W`), an existential result opened at
                            // the call (`mk() -> Car`, §8.1) — each is one type the call cannot
                            // choose, and a row answers there or does not. Read as open, `g[X](b:
                            // Car[V = Int64, W = X]) = Holder.peek(b)` beside a provision at
                            // `Car[V = Int64, W = Int64]` alone loaded, and so did
                            // `Holder.peek(mk())` beside one at `Car[V = Int64, W = V]`; both
                            // died "operation has no body" (MEASURED). A caller's unknown is
                            // named with the `requires` that would answer it, as through a
                            // callee's clause. A binding that IS a rigid is the abstract
                            // parameter of the WI-325 reading below, whose accounts are sharper
                            // — a `requires` in scope that leaves the slot (`Spec2[B = P]` at a
                            // call fixing `A`), a sibling at another instance — and it is left
                            // to them.
                            DispatchOutcome::NoCandidates | DispatchOutcome::NoMatch { .. }
                                if goal.bindings.iter().all(|(_, v)| {
                                    type_is_ground(kb, v)
                                        || (type_is_determined(kb, v) && !is_type_param_view(kb, v))
                                }) && (carrier.is_some() || goal_pins_every_param(kb, &goal)) =>
                            {
                                let caller_unknown = env.enclosing_op().and_then(|caller| {
                                    caller_unknown_at_spec_call(
                                        kb,
                                        &goal,
                                        &sigma,
                                        caller,
                                        env.enclosing_frame_chain(),
                                        fn_sym,
                                        span,
                                    )
                                });
                                if let Some(refusal) = caller_unknown {
                                    return Err(refusal);
                                }
                                return Err(match carrier {
                                    Some(c) => unprovided_spec_at(kb, &goal, c, fn_sym, span),
                                    None => TypeError::DispatchNoMatch {
                                        span,
                                        op: fn_sym,
                                        unmet: Some(Box::new(DispatchFailure {
                                            goal_text: format_goal(kb, &goal),
                                            hint: String::new(),
                                            through: None,
                                        })),
                                    },
                                });
                            }
                            DispatchOutcome::Ambiguous(tie) => {
                                // The instance the rule clause holds, as at the tie below.
                                if held_instance_reads_carrierless_call(
                                    kb, env, &held_views, fn_sym, spec_sort,
                                ) {
                                    return Ok(TypeResult {
                                        ty: resolved_ret.clone(),
                                        env: env.clone(),
                                        effects,
                                        node: Rc::clone(occ),
                                    });
                                }
                                return Err(TypeError::DispatchAmbiguous {
                                    span,
                                    op: fn_sym,
                                    tie,
                                    in_rule_own_term: env.in_rule_own_term(),
                                });
                            }
                            _ => {}
                        }
                    }
                    // WI-325: distinguish concrete-binding NoCandidates from
                    // abstract-binding NoCandidates with no covering `requires`
                    // (unsafe — dispatch will fail at first call site). A concrete
                    // carrier that is no instance was refused just above (WI-883);
                    // one that reaches here is a host-implemented callee, or a goal
                    // the open-goal decision above left open: leave it untagged so
                    // the call stays as the spec op.
                    // Abstract: tag the occurrence so `req_insertion::run`
                    // can emit a `MissingRequiresForSpecOp` diagnostic.
                    //
                    // Gate on `spec_warrants_abstract_check`: stdlib specs
                    // like `Map`, `List`, `Stream`, `Collection`, `Iteration`,
                    // … deliberately have zero `fact Spec[…]` records —
                    // they're host built-ins where the runtime resolves
                    // operations directly. Abstract calls against such
                    // specs are intentionally allowed (the `NoCandidates`
                    // doc comment names them). User-defined specs (outside
                    // the `anthill.*` namespace) without providers are NOT
                    // host-builtin — they're the WI-324 'forgot to register
                    // an impl' case and warrant the diagnostic. Stdlib
                    // specs with at least one provider (Eq, Numeric, Ord,
                    // …) also warrant it — the spec_has_any_providers leg.
                    //
                    // Detection lives here because the per-call substitution
                    // is still in scope; `req_insertion::run` only sees the
                    // IR shape, not the typer's subst.
                    //
                    // Why we walk type_params directly instead of consuming
                    // `sort_goal_from_subst`: `sort_goal_from_subst` only
                    // emits a binding when the spec var is BOUND — but
                    // unification often binds the
                    // *caller's* var to the spec's var (e.g. `Container.T
                    // → Eq.T`), leaving the spec's var as the equivalence-
                    // class root with no direct binding. Resolving the
                    // spec's var then returns `None`, and the goal has zero
                    // bindings even though `T` is plainly abstract. The
                    // direct walk treats `None`-resolved AND
                    // `Var`-resolved as abstract.
                    //
                    // Loader-inconsistency arms (the three former silent
                    // `continue`s) now treat the param as abstract: if we
                    // can't introspect the param's alias var, we can't
                    // prove it's concrete either, so the conservative
                    // outcome is to surface the diagnostic. This guards
                    // against a future spec representation (e.g. denoted
                    // / value-in-type params per WI-302) silently disabling
                    // the WI-325 protection.
                    //
                    // WI-562: op-scoped `requires` coverage (WI-448) — the
                    // op-scoped dual of the sort-level defer-to-requirement. If
                    // the enclosing OPERATION's OWN `requires` covers this spec,
                    // an abstract `NoCandidates` is LICENSED (the call deferred to
                    // the slot the licence names) instead of demanding a
                    // sort-level `requires`. This lets `List.member`'s `Eq[T]`
                    // need live on `member` instead of the whole `List` sort,
                    // which a sort-level `requires Eq[T]` wrongly imposed on every
                    // dispatch through `List` (`IndexedSeq.nth` on a `List[NonEq]`
                    // — diamond coherence makes a sort `requires` thread at EVERY
                    // dispatch). A concrete `NoCandidates` is already a legitimate
                    // pass-through below, so this only changes the abstract case.
                    // WI-653: carrier-aware coverage — the licensing `requires` must
                    // supply `spec_sort` OVER THE CALL'S CARRIER, not merely by symbol.
                    // Proposal 073 §3 — in the spec's own default body, a call at the body's
                    // own carrier takes the instance the body runs at (`collect(c)` in
                    // `FiniteCollection.size`), before any licence leaves it unclassified.
                    if env.in_evaluated_body() {
                        if let Some(class) = call_at_own_instance(
                            kb,
                            env,
                            &subst,
                            &op,
                            fn_sym,
                            spec_sort,
                            &pos_call_params,
                            named_args,
                            pos_results,
                            named_results,
                        ) {
                            occ.set_classification(class);
                            stamp_spec_op_supply(
                                kb,
                                env,
                                occ,
                                fn_sym,
                                &subst,
                                &selections,
                                &projection_receivers,
                                &held_views,
                                span,
                            )?;
                            return Ok(TypeResult {
                                ty: resolved_ret.clone(),
                                env: env.clone(),
                                effects,
                                node: Rc::clone(occ),
                            });
                        }
                    }
                    if op_requires_covers_call(kb, env, &subst, spec_sort) {
                        // WI-1091: licensed by the enclosing op's own `requires` — and
                        // now DEFERRED to the slot that licence names, when the chain
                        // has one. See `defer_to_op_scoped_slot`.
                        defer_to_op_scoped_slot(
                            kb,
                            env,
                            occ,
                            &subst,
                            spec_sort,
                            fn_sym,
                            op_short_sym,
                            pinned_spec,
                        );
                    // WI-590 — an abstract dispatch the ENCLOSING SORT's `requires` covers
                    // is DECLARED to resolve, so it must not be reported as a
                    // missing-`requires`: the sort-level twin of WI-562's op-scoped licence.
                    // The pre-check above classified every call a slot of the frame reads;
                    // one the licence alone admits has no route where an operation body runs
                    // (proposal 073 §1: it would end "operation has no body"), and is refused
                    // there ([`TypeError::LicensedCallWithoutRoute`]). A rule body's goal keeps it: the
                    // bridge runs it.
                    //
                    // ORDER MATTERS, and it is the op-scoped licence that must come first:
                    // the two read INDEPENDENT sources (`env.op_requires()` vs the enclosing
                    // SORT's `direct_requires`), so a call both cover would otherwise skip
                    // `defer_to_op_scoped_slot` and lose WI-1091's dictionary-slot
                    // classification — the thing that makes an op-scoped slot's supply, and a
                    // call-site `[Spec = Impl]` selection, reach the call at all.
                    } else if enclosing_requires_clause.is_some() {
                        if env.in_evaluated_body() {
                            return Err(TypeError::LicensedCallWithoutRoute {
                                span,
                                spec_op_sym: fn_sym,
                                spec_sort_sym: spec_sort,
                            });
                        }
                    } else if spec_warrants_abstract_check(kb, spec_sort) {
                        let spec_qn = kb.qualified_name_of(spec_sort).to_string();
                        // WI-387 FIX 3: the receiver carrier's provider fact may
                        // bind a spec param to a GROUND value (`List provides
                        // Stream[E = {}]`). `bind_spec_params_from_carrier`
                        // threads only type-param-REF provider bindings (`Stream.T
                        // ↦ List.T`) into the subst, so a written ground row never
                        // reaches the per-param subst resolution below and would be
                        // wrongly flagged abstract — regressing delivered
                        // wi357/wi210 once `List` writes `E = {}`. Such a param is
                        // concrete → COVERED, so skip it; a provider binding that
                        // mentions a type-param stays abstract (still demands a
                        // `requires`, e.g. a `C provides Iterable[Element = C.T]`).
                        let provider_bindings =
                            carrier_sym.and_then(|c| provider_spec_view_bindings(kb, c, spec_sort));
                        let mut abstract_params: SmallVec<[Symbol; 2]> = SmallVec::new();
                        // The spec's CARRIER parameter, where the callee runs nothing of its
                        // own: the provider the call reaches is chosen at it, whether or not
                        // this operation's signature writes it (below).
                        let carrier_param = runs_nothing_of_its_own(kb, fn_sym)
                            .then(|| spec_carrier_param(kb, spec_sort))
                            .flatten();
                        let chosen_at =
                            carrier_param.map(|p| short_name_of(kb.local_name_of(p)).to_owned());
                        // Whether that parameter is open with nothing at the call to fix it.
                        let mut carrier_unfixed = false;
                        for short in kb.type_params_of_sort(spec_sort) {
                            if provider_bindings.as_ref().is_some_and(|binds| {
                                binds.iter().any(|(p, v)| {
                                    short_name_of(kb.local_name_of(*p)) == short.as_str()
                                        && type_is_ground(kb, v)
                                })
                            }) {
                                continue;
                            }
                            let short_qn = format!("{spec_qn}.{short}");
                            let short_qn_sym = match kb.try_resolve_symbol(&short_qn) {
                                Some(s) => s,
                                None => {
                                    // Loader inconsistency — qualified param
                                    // name missing. Conservatively report.
                                    abstract_params.push(kb.intern(&short));
                                    continue;
                                }
                            };
                            let alias_target = match resolve_sort_alias(kb, short_qn_sym) {
                                Some(t) => t,
                                None => {
                                    // No SortAlias fact — can't introspect.
                                    abstract_params.push(short_qn_sym);
                                    continue;
                                }
                            };
                            let vid = match kb.get_term(alias_target) {
                                Term::Var(Var::Global(v)) => *v,
                                _ => {
                                    // Future-shape alias (denoted/value-
                                    // dependent) — assume abstract.
                                    abstract_params.push(short_qn_sym);
                                    continue;
                                }
                            };
                            // A spec type parameter the CALLED OPERATION's signature
                            // never mentions cannot be what any dispatch turns on: no
                            // argument carries it, no return exposes it, no effect row
                            // names it. No witness could supply it and no `requires` could
                            // cover it, so demanding one refuses a well-typed program.
                            //
                            // MEASURED: `reify[Rho, X, T1](body: () -> X @ {Error[T1],
                            // Rho}) -> Result[E = T1, T = X]`, declared inside
                            // `sort Error { sort T = ? }`, names the sort's `T` NOWHERE —
                            // `T1` is the payload and is inferred from the body. Without
                            // this filter the sort's `T` is flagged abstract and the call
                            // refused, but only OUTSIDE `anthill.*`, because
                            // `spec_warrants_abstract_check`'s namespace leg is what turns
                            // the flag into a diagnostic. One program's verdict therefore
                            // depended on the namespace it was declared in.
                            //
                            // `type_mentions_spec_param` and NOT `occurs_in_view` on the
                            // alias var: a declared parameter type names the spec param by
                            // SYMBOL (`Ref(MySpec.T)`) as readily as by variable, and the
                            // var-only test missed the symbol spelling — measured, it let
                            // `MySpec.same(a: T, b: T)` through on an abstract `T`, which
                            // is precisely the WI-325 case that must still be refused.
                            let spec_param_syms = [short_qn_sym];
                            let spec_param_vars = [vid];
                            let signature_mentions = op.params.iter().any(|(_, t)| {
                                type_mentions_spec_param(kb, t, &spec_param_syms, &spec_param_vars)
                            }) || type_mentions_spec_param(
                                kb,
                                &op.return_type,
                                &spec_param_syms,
                                &spec_param_vars,
                            ) || op.effects.iter().any(|e| {
                                type_mentions_spec_param(kb, e, &spec_param_syms, &spec_param_vars)
                            });
                            // ...AND ONLY WHEN THE CALL HAS NO RECEIVER. A RECEIVER carries
                            // the spec's parameters even when the signature never writes
                            // them: `render(w: Widget)` on `sort Widget { sort T = ? }`
                            // names `Widget.T` nowhere, yet the witness that supplies
                            // `render` is selected per carrier, so `T` IS part of the
                            // instantiation being sought. MEASURED — without this
                            // conjunct, wi325's `user_defined_self_receiver_spec_without_
                            // providers_errors_on_abstract_call` went green-to-red: a
                            // wholly-unimplemented self-receiver spec loaded clean instead
                            // of being caught at type-check. Since proposal 073 stage 3 that
                            // program loads (the call is on the instance its argument is,
                            // `a_call_on_an_instance_of_an_unprovided_spec_loads`), and with
                            // the conjunct backed out no row of wi_tests fails: undriven.
                            //
                            // `dispatches_on_nothing` is what `enclosing_requires_clause`
                            // tests above, for the same reason.
                            //
                            // UNLESS THE CALL BINDS IT. A receiver-less call names its
                            // instance in its bracket, so a parameter the signature never
                            // writes is the bracket's (`TypeValue.type_value[T = B]()`): bound
                            // to a type parameter no `requires` covers, it is the call's
                            // missing evidence, where skipped it loaded and died "no
                            // dispatching dictionary". Left unbound, the call was refused
                            // already ([`receiver_less_call_names_no_instance`]).
                            //
                            // NOT THE CARRIER PARAMETER, though. The provider is chosen at it, so
                            // a call whose signature never writes it still turns on it:
                            // `Conv.tag(b: B)` under `Conv`'s carrier `A` (`conv(a: A, b: B)`)
                            // is answered by the provider at whatever `A` is, and with nothing
                            // at the call to fix `A` none is (the requested `Conv[A = a, B =
                            // String]` conforms to no provision for every `a`). It loaded, and
                            // failed when it ran.
                            let is_carrier = chosen_at.as_deref() == Some(short.as_str());
                            if !signature_mentions
                                && dispatches_on_nothing
                                && spec_param_binding(kb, &subst, vid).is_none()
                            {
                                if !is_carrier {
                                    continue;
                                }
                                carrier_unfixed = true;
                            }
                            // Read as the dispatch readers read it — through
                            // [`spec_param_binding`], so a type on another carrier (one
                            // holding a value, or an effect row carrying one, WI-477) is
                            // resolved and held to the same test as a term.
                            // It was read ABSTRACT for not being a term, which refused a
                            // concrete call "missing `requires`" where its term-carried twin
                            // loaded — MEASURED on `s: Src[E = {Modify[c]}]`, and, once the
                            // defer-match compared that row, under the very `requires` the
                            // message asked for (WI-20260929-WBHTM).
                            let is_abstract = match spec_param_binding(kb, &subst, vid) {
                                None => true,
                                // WI-1059: a NEUTRAL is abstract too, and it is the form a
                                // materialized unwritten slot takes. `drive(w: Widget) =
                                // render(w)` used to bind nothing for `Widget.T` (the bare
                                // receiver carried no slot), so `None` above reported it;
                                // now the slot is there and holds `w.T`, which
                                // `is_type_param_value` — a test for a BARE param `Ref` —
                                // answers `false` for. Reading that as concrete silently
                                // dropped the WI-325 diagnostic on a wholly-unimplemented
                                // spec (measured). A projection is not concrete: it is the
                                // OTHER spelling of "still abstract", so it demands a
                                // `requires` exactly as the bare param does.
                                // The type not known (077 S3b, one `TypeValue`) is a
                                // rigid, and no parameter: it is the type the call states
                                // ([`open_types_a_type_value_needs`]).
                                Some(bound) => {
                                    (is_type_param_view(kb, &bound) && !is_pattern_slot(kb, &bound))
                                        || matches!(
                                            type_head(kb, &bound),
                                            TypeHead::ExprCarried | TypeHead::RigidProjection
                                        )
                                }
                            };
                            if is_abstract {
                                abstract_params.push(short_qn_sym);
                            }
                        }
                        // A rule body — its own term and what stands under its compound
                        // expressions alike — has no `requires` to add and no later pass that
                        // reports the classification below: the unfixed carrier is refused here.
                        if let Some(carrier) =
                            carrier_param.filter(|_| carrier_unfixed && env.in_rule_body())
                        {
                            return Err(TypeError::MissingRequiresForSpecOp {
                                span,
                                spec_op_sym: fn_sym,
                                spec_sort_sym: spec_sort,
                                abstract_params: SmallVec::from_elem(carrier, 1),
                                site: RequiresSite::Clause,
                            });
                        }
                        // A requirement in scope of this spec that leaves a slot unwritten the
                        // call fixes at a type of its own: the slot is that instance's unknown,
                        // so the call is not one through it (§5.4) — said so, where the
                        // advice below would ask for the clause the caller already wrote.
                        if !abstract_params.is_empty() {
                            let held: Vec<RequiresEntry> =
                                env.enclosing_frame_chain().entries().to_vec();
                            for entry in &held {
                                if let Some((param, at)) =
                                    slot_the_call_fixes_and_the_entry_leaves(kb, &subst, spec_sort, entry)
                                {
                                    let slot = short_name_of(kb.local_name_of(param)).to_string();
                                    return Err(TypeError::Other {
                                        site: TypeError::here(),
                                        span,
                                        context: TypeErrorContext::OperationTypeParams { op_name: fn_sym },
                                        expected: format!(
                                            "`{slot}` as `requires {}` leaves it: any type, the \
                                             instance's own",
                                            render_requires_entry(kb, entry),
                                        ),
                                        actual: format!(
                                            "`{slot} = {}` at this call — write `{slot}` in the \
                                             requirement, or call at the type it leaves",
                                            format_value_for_goal(kb, &at),
                                        ),
                                    });
                                }
                            }
                        }
                        // Proposal 074 stage 8 part 2 — a call of the spec's own operation in its
                        // own body at another instance than the body's is refused, whichever route
                        // would read the body's provider for it: the own-carrier one below, which
                        // compares the carrier alone (`confused(c: C) -> F = wrapG(c)` answered
                        // `"s"` where `Int64` is declared, MEASURED), and the self-recursive one.
                        if !abstract_params.is_empty() {
                            if let Some(elsewhere) =
                                sibling_at_another_instance(kb, &subst, env, spec_sort)
                            {
                                return Err(sibling_at_another_instance_refusal(
                                    kb, fn_sym, spec_sort, &elsewhere, span,
                                ));
                            }
                        }
                        // Proposal 073 §3 — in the spec's own default body, a call at the
                        // body's own carrier takes the instance the body runs at.
                        if !abstract_params.is_empty() && env.in_evaluated_body() {
                            if let Some(class) = call_at_own_instance(
                                kb,
                                env,
                                &subst,
                                &op,
                                fn_sym,
                                spec_sort,
                                &pos_call_params,
                                named_args,
                                pos_results,
                                named_results,
                            ) {
                                occ.set_classification(class);
                                stamp_spec_op_supply(
                                    kb,
                                    env,
                                    occ,
                                    fn_sym,
                                    &subst,
                                    &selections,
                                    &projection_receivers,
                                    &held_views,
                                    span,
                                )?;
                                return Ok(TypeResult {
                                    ty: resolved_ret.clone(),
                                    env: env.clone(),
                                    effects,
                                    node: Rc::clone(occ),
                                });
                            }
                        }
                        if !abstract_params.is_empty() {
                            let class = CallClass::UnresolvedSpecOp {
                                spec_op_sym: fn_sym,
                                spec_sort_sym: spec_sort,
                                abstract_params,
                                span,
                                enclosing_sort,
                            };
                            // WI-20260904-50B2K part (c) — THE FOURTH LICENCE, and the
                            // one whose carrier has no declaration site.
                            //
                            // The three above (WI-562's op-scoped `requires`, WI-590's
                            // sort-level one, and the `declared` set) all answer "the
                            // author DID write the clause". This one answers a different
                            // question: the carrier is a LAMBDA BINDER — a variable this
                            // walk minted, not a type parameter of any sort or operation
                            // — so `requires Additive[T = …]` has NOWHERE TO GO, and the
                            // refusal names a repair the author cannot perform. The
                            // evidence that decides it is not a declaration at all; it is
                            // what the binder's own USES solve, and those come later in
                            // the walk. So the classification is HELD, not dropped, and
                            // [`WalkSolutions::discharge`] decides the call at the walk's
                            // end: it reads the dictionary the uses hand it at their types
                            // (WI-20260929-6NMGQ), and this refusal is raised where no use
                            // gave the binder a type.
                            //
                            // MEASURED: 3 of `wi_tests`' 79,414 abstract-dispatch
                            // classifications have a walk-minted carrier — see
                            // [`walk_minted_carriers`].
                            let minted = solving
                                .as_deref()
                                .map(|w| {
                                    walk_minted_carriers(
                                        kb,
                                        pos_results,
                                        named_results,
                                        w.watermark,
                                    )
                                })
                                .unwrap_or_default();
                            match (minted.is_empty(), solving.as_deref_mut()) {
                                (false, Some(w)) => {
                                    // WI-20260929-6NMGQ: each carrier's type is bound at the
                                    // root of its class in this σ, where the dictionary its
                                    // uses hand it is built.
                                    // A carrier σ leaves at a type was decided here, and has
                                    // no root to bind.
                                    let origin = minted
                                        .iter()
                                        .filter_map(|c| sigma_root(kb, &subst, *c).map(|r| (*c, r)))
                                        .collect();
                                    let serial = w.deferred.len();
                                    let call = DeferredCall::new(
                                        kb, env, &subst, fn_sym, spec_sort, span, &minted, serial,
                                        false,
                                    );
                                    w.defer_binder_dispatch(occ, minted, origin, class, call)
                                }
                                _ => {
                                    let sigma = SigmaCtx {
                                        subst: &subst,
                                        param_rigids: env.param_rigids(),
                                    };
                                    if let Some(refusal) =
                                        open_result_only_call(kb, env, &held_views, &sigma, &class)
                                    {
                                        return Err(refusal);
                                    }
                                    // An open carrier something grounds where the clause runs:
                                    // the call is dispatched through the dictionary a
                                    // condition of the clause reads.
                                    if env.clause_supplies_requirements(pos_args, named_args) {
                                        dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                                    } else if env.in_rule_body()
                                        && env.enclosing_op().is_none()
                                        && !kb.is_builtin(fn_sym)
                                        && !host_implements(kb, fn_sym)
                                    {
                                        // Under a form of a rule, an argument naming one of the
                                        // form's binders (`lambda (u) -> WeakOrd.compare(u, ?b)`):
                                        // no read before the goal takes a dictionary for it, so
                                        // where the clause declares none it is refused, as an
                                        // operation's own `requires` there is (WI-20261105-CBRD2;
                                        // the user, 2026-11-20). It ran on the member the value's
                                        // sort gave, whatever a citation passed. A guard at the
                                        // call's binding (`WeakOrd[T = A]` over `u: A`) holds it.
                                        if let CallClass::UnresolvedSpecOp { abstract_params, .. } = &class {
                                            if !clause_holds_the_spec(kb, env, &held_views, &sigma, spec_sort, abstract_params) {
                                                return Err(TypeError::MissingRequiresForSpecOp {
                                                    span,
                                                    spec_op_sym: fn_sym,
                                                    spec_sort_sym: spec_sort,
                                                    abstract_params: abstract_params.clone(),
                                                    site: RequiresSite::Clause,
                                                });
                                            }
                                        }
                                    }
                                    classify(kb, occ, class)
                                }
                            }
                        }
                    }
                }
                DispatchOutcome::Unique(impl_op_sym) => {
                    // WI-365: ground the spec op's polymorphic effect ROW to the
                    // dispatched impl's real effects (the effect dual of WI-357's
                    // element threading). The pre-dispatch effect-close dropped
                    // the unresolved row as if the carrier were pure; a concrete
                    // impl that overrides the op with a genuine effect
                    // (`MutBox.peek effects Modify[b]`) must surface it at the
                    // consumption site so a pure consumer is rejected, exactly as
                    // a DIRECT call to the impl op is. A pure override (empty or
                    // wholly-unresolved effects) contributes nothing, so the
                    // `List`-as-`Stream` pure path is unchanged. Only a real
                    // override (`impl_op_sym != fn_sym`) can carry an effect the
                    // spec signature didn't.
                    if impl_op_sym != fn_sym {
                        // The spec op's polymorphic effect row is GROUNDED by
                        // this concrete dispatch: the impl's real effects in its
                        // place, the UNTOUCHED `arg_effects` beside them. A pure impl
                        // grounds the row to {}; a non-pure one contributes its
                        // `Modify[b]`, so a pure consumer is rejected. The same at
                        // every site that pins a call to an override
                        // ([`effects_of_pinned_call`]); where the impl's row is not
                        // read whole, the closed spec row below is kept beside it.
                        effects = effects_of_pinned_call(
                            kb,
                            flow,
                            impl_op_sym,
                            None,
                            &op,
                            &call_view,
                            &subst,
                            span,
                            RowAtPin {
                                arg_effects: &arg_effects,
                                spec_row: &mut *spec_row,
                                before: closed_op_row(
                                    kb,
                                    env.param_rigids(),
                                    &substituted_op_effects,
                                    &[],
                                ),
                            },
                        )?;
                    }
                    // WI-231: tag the call site. The requirement-
                    // insertion pass (`req_insertion::run`) reads the
                    // side-table and emits the actual IR rewrite — no
                    // inline emission here. WI-218 / WI-222 Phase E (i) /
                    // WI-228 semantics encoded by which CallClass
                    // variant we tag.
                    //
                    // WI-237: only rewrite to an impl op that HAS an implementation — a
                    // runnable body, or a host one this runtime registers (an
                    // `operation_map` entry; see the pin below). A body-less `impl_op_sym`
                    // with neither is a spec-level declaration (e.g. the auto-bound
                    // `anthill.prelude.String.eq` a `provides` block registers, or a derived
                    // `Ord.lt` whose body lives in a separate `rule {}`). Rewriting the call
                    // to it produces a runtime `unknown operation` (no body, no builtin) or
                    // — worse — mis-resolves to the wrong sibling op. Leaving the call as
                    // the spec op lets the runtime resolve it via its registered builtin or
                    // the spec's own derived rule.
                    //
                    // A HOST member is pinned as a bodied one is (proposal 073 §1,
                    // WI-20261105-C6GK8): `add(1, n)` at `n: Int64` is `Int64.add`, an
                    // `operation_map` entry reached through `Numeric provides Additive[T =
                    // T]`. Asked for a body alone, the call was left as `Additive.add` and
                    // eval found `Int64.add` from the value `1` at every call — `List.length`'s
                    // `add(1, length(xs))` among them, the commonest value-directed dispatch
                    // of the workspace.
                    // A provider with no member of its own answers through the spec's
                    // operation — its default body, or what implements it for the host
                    // (`@[host_implemented]`: a builtin, an `operation_map` entry) — which
                    // reads the instance off the dictionary it is entered with: the call
                    // hands it the one the dispatch chose. Left unclassified, it ran with
                    // none: `Desc.twice[T = Int64]()` over a provider defining only `name`
                    // died "operation has no body: Desc.name", and
                    // `TypeValue.type_value[T = Int64]()` "no dispatching dictionary".
                    //
                    // ONLY WHERE THE SPEC'S OPERATION IS WHAT EVAL ENTERS: eval reads the
                    // dictionary's own member for the operation (`resolve_op_target`), and a
                    // provision's operation binding is one — under `provides PartialEq[T =
                    // Loop, eq = loopEq]` the dispatch answers `loopEq` itself, and the call is
                    // classified as a call of it above. The defaulted arm asks the same question
                    // for the same reason. Not
                    // `Error.reify`, whose frame the interpreter installs by symbol.
                    //
                    // AND ONLY TO AN OPERATION THAT READS THE INSTANCE: a default body, whose
                    // sibling calls are at it, or a host operation with no receiver, whose
                    // instance nothing but the dictionary carries. One that receives on the
                    // carrier reads the values it is handed (`PartialEq.eq(a, b)`), and a
                    // dictionary built for it at every call would be work nothing reads.
                    let reads_the_instance = op_has_runnable_body(kb, fn_sym)
                        || (!runs_nothing_of_its_own(kb, fn_sym)
                            && self_recv_spec.is_none()
                            && call_names_no_carrier(
                                kb,
                                spec_sort,
                                &ReceiverCarrier::NotApplicable,
                                None,
                                &op.params,
                            ));
                    // Asked as eval will ask it, and as the defaulted arm asks it: at the
                    // application the dictionary carries ([`resolve_op_through_tree`]). At the
                    // provider alone, one supplying the operation apart at its applications was
                    // refused, and the call was handed no dictionary (WI-20261025-MS797; no
                    // program was found that reaches this arm so — a static operation with a
                    // body has no supplier at any application, WI-20261105-CBRD2 — and the
                    // question is the defaulted arm's, so the two cannot disagree).
                    let through_spec_op = impl_op_sym == fn_sym
                        && reads_the_instance
                        && !kb.is_reify_operation(kb.canonical_sym(fn_sym))
                        && resolved_tree
                            .as_ref()
                            .and_then(|tree| resolve_op_through_tree(kb, tree, fn_sym))
                            .is_some_and(|r| r.is_ok_and(|t| t == fn_sym));
                    // A pin is what eval enters, so it is asked of the implementation THIS runtime
                    // has ([`op_is_interpretable`]): a member only a cpp `operation_map` or a
                    // resolver builtin implements stays the spec operation. Pinned through
                    // `op_is_executable`, a rule-body goal over such a member answered `no
                    // solutions` and its negation succeeded, where the unpinned call stays
                    // undecided (MEASURED).
                    if (impl_op_sym != fn_sym
                        && (op_is_interpretable(kb, impl_op_sym) || pins_an_equality_member(kb, fn_sym, impl_op_sym)))
                        || through_spec_op
                    {
                        // Pass the `resolved_tree` to the shared tail: a same-sort
                        // callee inherits the frame at eval; a CROSS-SORT one that
                        // constructs a dictionary has it emitted AS `dispatch_dict`
                        // there (WI-829), since eval threads the dict, not the tree.
                        //
                        // Reached through a chain of provisions, the tree is the intermediate
                        // spec's and the call is classified as a call of its member, so eval
                        // reads the dictionary in the layout it was built in. Classified as the
                        // written operation, a member reading its sort's slots was handed a
                        // dictionary laid out for (`Mid`, `Box`) and read as (`Top`, `Box`):
                        // an internal error at the frame push, or the wrong slot where the two
                        // layouts had one arity (MEASURED).
                        let (spec_op_at, subst_at) = match &chain_member {
                            Some((member, at)) => (*member, at),
                            None => (fn_sym, &subst),
                        };
                        classify_pin_or_apply_within(
                            kb,
                            occ,
                            spec_op_at,
                            impl_op_sym,
                            enclosing_sort,
                            resolved_tree.clone(),
                            Some(&OpSupplyCtx {
                                subst: subst_at,
                                caller_requires: env.enclosing_frame_chain(),
                                param_rigids: env.param_rigids(),
                                selected: &selections,
                                enclosing_op: env.enclosing_op(),
                                param_arg_types: &projection_receivers,
                                held: &held_views,
                            }),
                        )?;
                    }
                    // WI-20261204-41GH9 (078 §3) — a call typed at the PROVIDER its dispatch
                    // chose (`Set.empty[Set = SortedSet, T = Int64]()`, whose `Self` the bracket
                    // binds) carries the named slots the dispatch filled in silence: the value
                    // was built with them, and a later call on it reads them from its type
                    // (058 §3.4, "the choice travels with the value"). Without them the type said
                    // `SortedSet[T = Int64]` and the next `Set.insert` on it could not ask `O`.
                    if let Some(tree) = resolved_tree.as_ref() {
                        if let Some(filled) = provider_type_with_filled_slots(kb, &resolved_ret, spec_sort, tree) {
                            resolved_ret = filled;
                        }
                    }
                }
                DispatchOutcome::NoMatch { unmet } => {
                    // WI-562: op-scoped `requires` coverage (WI-448). An ABSTRACT
                    // spec-op call in an operation body — `List.member`'s
                    // `eq(head, x)` on the abstract element `T` — does not pin a
                    // concrete impl, and a loosely-matching parameterized provider
                    // in scope (e.g. a `fact Eq[List[A]]`) drives it to `NoMatch`
                    // rather than `NoCandidates`. If the enclosing OPERATION's OWN
                    // `requires` covers this spec, the call is LICENSED (the
                    // op-scoped dual of the sort-level defer-to-requirement) and
                    // deferred to the slot it names, so `member`'s
                    // `Eq[T]` need lives on `member` instead of the whole `List`
                    // sort (a sort-level `requires Eq[T]` wrongly blocked
                    // `IndexedSeq.nth` on a `List[NonEq]`). Only failed
                    // (abstract) dispatch reaches here — a concrete call resolves
                    // `Unique` and keeps its impl effect-grounding (WI-365).
                    // WI-653: carrier-aware coverage (see the NoCandidates arm above).
                    // WI-590: as in the `NoCandidates` arm above — the enclosing SORT's
                    // `requires` covers this receiver, with the op-scoped licence tried
                    // FIRST for the same reason. UNLIKE that arm this one does not fall
                    // through to a pass-through: reaching its end is `DispatchNoMatch`, so a
                    // licence here must RETURN the spec-op result, exactly as the op-scoped
                    // branch does. A call the sort-level licence alone admits is refused
                    // where an operation body runs, as in that arm.
                    //
                    // Proposal 073 §3, as in the `NoCandidates` arm and first, as there: in the
                    // spec's own default body, a call at the body's own carrier takes the
                    // instance the body runs at, whatever else the search found. A provision
                    // the search matched and whose condition failed at the open carrier is no
                    // answer to it (WI-20261217-R4G9V: `PartialOrd.gt`'s call of
                    // `partialCompare(a, b)` found `WeakOrd provides PartialOrd[…] :-
                    // WeakOrd[T]`, whose `Eq[T]` nothing gives at an open `T`, and was refused).
                    if env.in_evaluated_body() {
                        if let Some(class) = call_at_own_instance(
                            kb,
                            env,
                            &subst,
                            &op,
                            fn_sym,
                            spec_sort,
                            &pos_call_params,
                            named_args,
                            pos_results,
                            named_results,
                        ) {
                            occ.set_classification(class);
                            stamp_spec_op_supply(
                                kb,
                                env,
                                occ,
                                fn_sym,
                                &subst,
                                &selections,
                                &projection_receivers,
                                &held_views,
                                span,
                            )?;
                            return Ok(TypeResult {
                                ty: resolved_ret.clone(),
                                env: env.clone(),
                                effects,
                                node: Rc::clone(occ),
                            });
                        }
                    }
                    if op_requires_covers_call(kb, env, &subst, spec_sort)
                        || enclosing_requires_clause.is_some()
                    {
                        // WI-1091: as in the `NoCandidates` arm above. Only the op-scoped
                        // licence names a slot to defer to; the sort-level one does not.
                        let op_scoped = op_requires_covers_call(kb, env, &subst, spec_sort);
                        if !op_scoped && env.in_evaluated_body() {
                            return Err(TypeError::LicensedCallWithoutRoute {
                                span,
                                spec_op_sym: fn_sym,
                                spec_sort_sym: spec_sort,
                            });
                        }
                        if op_scoped {
                            defer_to_op_scoped_slot(
                                kb,
                                env,
                                occ,
                                &subst,
                                spec_sort,
                                fn_sym,
                                op_short_sym,
                                pinned_spec,
                            );
                        }
                        return Ok(TypeResult {
                            ty: resolved_ret.clone(),
                            env: env.clone(),
                            effects,
                            node: Rc::clone(occ),
                        });
                    }
                    // A RULE-BODY GOAL WHOSE TYPE IS STILL OPEN IS NOT REFUSED HERE: a
                    // provision's condition over the open part (`Option` providing
                    // `PartialEq[Option] :- PartialEq[T]`, at `Option[T = A]`) is answered by
                    // what the clause declares, directly or through that provision (060.1 §1),
                    // so the call is handed to its clause, which builds the dictionary from
                    // its guards or is refused where they build none. A GROUND goal is still
                    // refused: nothing later can change its answer.
                    if env.in_rule_body() {
                        let goal = sort_goal_from_subst(kb, &subst, spec_sort, None);
                        // OPEN = a logic var or a sort parameter (`type_value_is_ground`),
                        // OR a `TypeExtractor.TypeVar` — the typer's marker for a type it
                        // could not infer, which that predicate reads as ground because
                        // its `name` field is a name and not a var.
                        let open = goal
                            .bindings
                            .iter()
                            .any(|(_, v)| !type_is_ground(kb, v) || type_mentions_type_var(kb, v));
                        if open {
                            if env.clause_supplies_requirements(pos_args, named_args) {
                                dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                            }
                            return Ok(TypeResult {
                                ty: resolved_ret.clone(),
                                env: env.clone(),
                                effects,
                                node: Rc::clone(occ),
                            });
                        }
                    }
                    return Err(TypeError::DispatchNoMatch {
                        span,
                        op: chain_refused_at
                            .or_else(|| {
                                let through = unmet.as_ref().and_then(|u| u.through)?;
                                member_called_through(kb, through, fn_sym)
                            })
                            .unwrap_or(fn_sym),
                        unmet,
                    });
                }
                DispatchOutcome::Ambiguous(tie) => {
                    // WI-822 LEG 1 — THE ONE ROUTE VALUE-DIRECTION CANNOT SERVE. Two
                    // or more providers answer and nothing here picks one: no runtime
                    // value can, because a spec op with NO receiver argument
                    // (`zero() -> T`) has none to direct it, and no bracket can
                    // either, because 058 §4.4 check 3 refuses an explicit witness
                    // over CONCRETE providers precisely on the grounds that the value
                    // decides. So the only channel left is a dictionary — and if the
                    // enclosing OPERATION declared `requires Zeroable[HT]`, it said it
                    // would be given one. Defer to that slot.
                    //
                    // MEASURED as the residue this ticket exists for: the op-scoped
                    // spelling of this program was REFUSED AT LOAD (`ambiguous
                    // dispatch of `Zeroable.zero``) while its sort-level twin — the
                    // same requirement written on the sort, one line up — loaded and
                    // computed the right answer. Two spellings of one program, one of
                    // which did not load.
                    //
                    // Gated on the tie, not applied to every op-scoped call, and the
                    // gate IS the design (see [`op_scoped_defer_location`]): every other
                    // op-scoped call is decided by the pre-check before the dispatch.
                    if defer_to_op_scoped_slot(
                        kb,
                        env,
                        occ,
                        &subst,
                        spec_sort,
                        fn_sym,
                        op_short_sym,
                        pinned_spec,
                    ) {
                        return Ok(TypeResult {
                            ty: resolved_ret.clone(),
                            env: env.clone(),
                            effects,
                            node: Rc::clone(occ),
                        });
                    }
                    // WI-20261117-V0RPW — A RULE BODY'S TWIN of that deferral: a call no argument
                    // directs (`zero() -> T`), of a spec the clause HOLDS one instance of (its
                    // guard's `Additive[T = A]`), is that instance's member — scoping, decided
                    // here: the clause names the instance, so nothing is ambiguous. Left unpinned,
                    // it is woven through the guard's dictionary
                    // (`install_rule_provider_dictionaries`) — which a directional equation's
                    // guard is not, so it is not deferred there. `neq(?b, zero)` in a law over `A`
                    // was refused as an ambiguous dispatch among every provider of `Additive`.
                    if held_instance_reads_carrierless_call(kb, env, &held_views, fn_sym, spec_sort) {
                        return Ok(TypeResult {
                            ty: resolved_ret.clone(),
                            env: env.clone(),
                            effects,
                            node: Rc::clone(occ),
                        });
                    }
                    return Err(TypeError::DispatchAmbiguous {
                        span,
                        op: chain_refused_at
                            .or_else(|| {
                                // A tie at the call's goal among providers of another spec is
                                // one at the carrier's own instance of that spec, which the
                                // resolver answered the goal by: a call of that spec's member.
                                (tie.at_call_goal && !same_sort_canonical(kb, tie.spec, spec_sort))
                                    .then(|| member_called_through(kb, tie.spec, fn_sym))
                                    .flatten()
                            })
                            .unwrap_or(fn_sym),
                        tie,
                        in_rule_own_term: env.in_rule_own_term(),
                    });
                }
                // The provider is chosen and supplies the operation twice: no slot or bracket
                // can break that, since either names the same provider.
                DispatchOutcome::Unsupplied(refusal) => {
                    return Err(refusal.type_error(chain_refused_at.unwrap_or(fn_sym), span, None));
                }
                DispatchOutcome::Deferred => {
                    // Fallback: the WI-239 pre-check above already caught
                    // every spec reachable via `find_requires_location`
                    // (a superset of `find_requires_slot`), so this fires
                    // only when `resolve_at_goal` deferred via a path the
                    // tree walk's matcher missed. It can only resolve a
                    // DIRECT slot, hence an empty `proj_path`.
                    let sigma_ctx = SigmaCtx {
                        subst: &subst,
                        param_rigids: env.param_rigids(),
                    };
                    if let Some(slot) = find_requires_slot(
                        kb,
                        &subst,
                        spec_sort,
                        enclosing_requires,
                        Some(&sigma_ctx),
                    ) {
                        // WI-232: capture the matched entry so
                        // req_insertion::run can read it directly,
                        // without re-indexing the chain at emit time.
                        let resolved_spec = enclosing_requires[slot].clone();
                        classify(
                            kb,
                            occ,
                            CallClass::DeferToRequirement {
                                spec_op_sym: fn_sym,
                                op_short_sym,
                                resolved_spec,
                                slot,
                                proj_path: SmallVec::new(),
                                enclosing_sort,
                                enclosing_op: env.enclosing_op(),
                            },
                        );
                    }
                }
            }
            // WI-20260921-28TAT — A SPEC-OP CALL THAT NO ARM ABOVE CLASSIFIED still
            // owes its callee any op-scoped `requires`. Every classification above is a
            // DISPATCH REWRITE, and some spec-op calls rightly need none: `Error.reify`
            // is declared inside `sort Error { sort T = ? }` and names that `T`
            // NOWHERE, so no carrier dispatches on it, the spec-op machinery
            // deliberately excludes it (see the `signature_mentions` filter below), and
            // the prelude declares it body-less because the boundary is a FRAME the
            // interpreter installs by symbol. There is nothing to redirect — and until
            // this site existed, nothing to supply either: its `requires
            // TypeValue[T = T1]` loaded clean and measured `reqs=[]` at dispatch.
            //
            // NOT WHERE THE CALL WAS HANDED TO A MEMBER, because the concrete-dispatch arms
            // above reach `classify_pin_or_apply_within`, which already stamped for that
            // member; running here too would build dictionaries for another operation over
            // them.
            //
            // IN A BODY THE EVALUATOR RUNS, A CALL WHOSE MEMBER IS CHOSEN LATER STAMPS TOO
            // ([`stamp_spec_op_supply`]): one deferred to a requirement the caller holds —
            // on its sort, on the operation, or as a defaulted member's slot — one left to
            // the receiver's value, one unresolved. The first four return above, before
            // this line, and each stamps where it returns; they returned with no
            // dictionary, where the comment here said the deferred arms stamped and the
            // gate was "nothing classified". The stamp is keyed on the SPEC op, which is
            // what the typer has: §8.7 forbids an override from strengthening the clause,
            // so the spec operation's requirements are the ones both ends agree on.
            //
            // A RULE-BODY GOAL KEEPS THE GATE IT HAD. Its member is found by the bridge
            // from the argument values and its requirement is a condition of the clause
            // (proposal 068 §2.1, §3), so a goal whose argument types nothing determines
            // is not refused for a dictionary no frame would read. MEASURED with the
            // stamp taken there too: `held(?c), word(?w), ?r <=> Desc.pair(?c, ?w)`, which
            // answers, was refused at load.
            //
            // THREE WAYS OUT ARE LEFT AS THEY WERE, no program having been built that
            // reaches them with a spec operation that states a requirement: the two
            // instance-fact returns, and the no-match licence.
            if env.in_evaluated_body() {
                stamp_spec_op_supply(
                    kb,
                    env,
                    occ,
                    fn_sym,
                    &subst,
                    &selections,
                    &projection_receivers,
                    &held_views,
                    span,
                )?;
            } else if occ.classification_is_none()
                && !op_dict_entries(kb, fn_sym).op_entries().is_empty()
            {
                stamp_op_scoped_dicts(
                    kb,
                    occ,
                    &subst,
                    fn_sym,
                    env.enclosing_frame_chain(),
                    env.param_rigids(),
                    &selections,
                    OpSlotParkSite::for_call(kb, fn_sym, env.enclosing_op(), span, occ.span.source),
                    &projection_receivers,
                    &held_views,
                    span,
                    RequirementUse::Call,
                )?;
            }
        } else {
            // WI-222 Phase E (i) Direct case: fn_sym is not a spec op.
            // If its parent sort declares any `requires`, tag for an
            // `apply_within(fn = Ref(fn_sym), …)` rewrite. Otherwise no
            // tag and the call stays as plain apply.
            // WI-822 LEG 1: OR the operation itself declares one. An op-scoped
            // `requires` names frame slots of its own now, so a direct call to
            // `Holder.probe(x) requires Zeroable[HT]` needs the channel even though
            // `Holder` declares nothing — that call used to be a plain apply with no
            // channel at all, which is exactly why the receiver-less `Zeroable.zero()`
            // in its body had nothing to defer to.
            if let Some(parent_sym) = impl_parent_of_op(kb, fn_sym) {
                let callee_has_op_slots = !op_requires_chain_rc(kb, fn_sym).is_empty();
                if op_reads_requirement_slots(kb, fn_sym) || callee_has_op_slots {
                    // WI-415: build the parent-bundle dispatching dict NOW,
                    // while the per-call subst still pins `parent_sym`'s type
                    // params (`member(2, …)` ⇒ `List.T := Int`). A cross-sort /
                    // no-enclosing-sort call then threads the CONCRETE
                    // requirement (`Eq[Int]`) into the callee's frame; eval
                    // installs the pre-built dict without re-resolving. `None`
                    // when no param binds concretely: an in-sort call inherits
                    // the enclosing frame's requirement at eval, while a
                    // cross-sort abstract call has no covering requirement at
                    // all (a pre-existing gap WI-415 does not address).
                    let enclosing_sort = env.enclosing_sort();
                    let callee_provision = op_owner_provision(kb, fn_sym);
                    // Proposal 066 §7.4 — A MEMBER OF A PROVISION THE CALLER IS NOT IN.
                    // The same-sort inherit cannot serve it (the caller's frame holds
                    // none of that provision's conditions), so its dictionary is built
                    // here — and from the caller's WHOLE frame, its own `requires`
                    // included: this dictionary is this call's alone and is installed
                    // at this call, so the reason the instance dictionaries do not
                    // forward an op slot (see `TypingEnv::enclosing_chain`) — an
                    // op-scoped slot is evidence about ONE call and an instance
                    // dictionary outlives it — does not arise. A helper's
                    // `requires PartialEq[T]` is exactly what answers the member's
                    // `PartialEq[T]` condition.
                    let serves = enclosing_sort != Some(parent_sym)
                        || frame_serves_callee(
                            env.enclosing_dict_chain(),
                            callee_frame_key(kb, fn_sym),
                        );
                    // WI-20261001-80ZV8 — …AND THE CALLER'S FRAME IS THE CALLEE'S ONLY AT
                    // THE CALLER'S INSTANCE. A sibling call at another instance of the sort
                    // owes its callee that instance's dictionaries, so it is supplied as a
                    // call from another sort is — built below from what the call fixed, or
                    // refused — and is never handed the frame it was made from. Decided
                    // here, where σ is alive, and RECORDED in the class: eval used to infer
                    // the inherit from "same sort and no dictionary", which cannot tell an
                    // instance from its sort. See [`call_is_at_callers_instance`].
                    let at_callers_instance = enclosing_sort == Some(parent_sym)
                        && call_is_at_callers_instance(
                            kb,
                            parent_sym,
                            &SigmaCtx {
                                subst: &subst,
                                param_rigids: env.param_rigids(),
                            },
                        );
                    // WI-20260921-159S9 — **THE WHOLE FRAME, UNCONDITIONALLY: a slot
                    // declared on the OPERATION is as good as one declared on its SORT.**
                    //
                    // This read used to be the SORT half, widened for two special cases
                    // (`!serves`, and WI-20260919-N31XX's `TypeValue` dep out of a free
                    // operation). The narrowing was WI-822 LEG 1's central decision and
                    // it had a real reason: this channel is read STRICTLY at eval, so
                    // projecting from a slot no route fills turns WI-828's load-time
                    // refusal into an eval-time unbound `var_ref`. Four routes into an
                    // operation filled none.
                    //
                    // THREE OF THE FOUR HAVE SINCE CLOSED, and the fourth closes with
                    // this change: a HOST entry is typed as a body's call (proposal 074
                    // §1.4), an eta'd `OpRef`
                    // carries its slots captured (`push_captured_op_scoped_slots`),
                    // value-directed dispatch already resolves the COMPOSED chain, and
                    // the DEFERRED route passes the call's own stamp (an entry fill from
                    // argument values stood there until WI-20261105-89J6K). So the premise
                    // the narrowing rested on no longer holds.
                    //
                    // MEASURED, both halves, on this tree:
                    //  * the widening ALONE — 4841 passed, 2 failed, and both failures
                    //    are the two rows that pin the old decision
                    //    (`wi456 an_op_scoped_slot_is_refused_for_now`, `wi822
                    //    the_instance_dictionary_channel_never_forwards_an_op_slot`).
                    //    The 30-test breakage WI-822 recorded is NOT this read: it
                    //    belongs to `enclosing_requires()`, which decides whether a call
                    //    DEFERS instead of being value-directed, and is untouched here.
                    //  * `wi822`'s own fixture, which that row asserts is refused, now
                    //    LOADS AND RUNS and computes 1 and 12 — so the "composing only
                    //    mis-attributes the failure" measurement is superseded rather
                    //    than contradicted: there is no longer a failure to attribute.
                    //  * the widening WITHOUT the eval gate is a genuine regression, and
                    //    that is why the two land together: a deferred call to an
                    //    override repeating its spec's op-scoped clause loaded clean and
                    //    died `var_ref(__req_desc) unbound`. Backing the gate out fails
                    //    `wi_159s9_op_scoped_entry_test::a_deferred_dispatch_fills_the_
                    //    targets_op_scoped_slot`, and exactly that row.
                    //  * backing THIS line out fails 20 rows, five of them this ticket's
                    //    and FIFTEEN belonging to the two special cases the unconditional
                    //    form subsumed — `wi_1z3e7`'s helper row (the old `!serves` arm)
                    //    and all fourteen `wi_r541x_body_read_of_type_param_test` rows
                    //    (N31XX's `TypeValue` arm, whose gate `callee_chain_reads_type_-
                    //    value` this ticket deleted as unread). They pass on the general
                    //    rule, which is what says it is general.
                    //
                    // `serves` STAYS, because it also gates the proposal 066 §7.4 refusal
                    // below — flipping that turned 59 unit tests red with `PartialOrd.lt`
                    // refused by a diagnostic aimed at calls it was never about. Only the
                    // CHAIN moved.
                    //
                    // MERGE NOTE (2026-09-22) — WI-20260921-EE0EP arrived on the same
                    // line from the other direction, ADDING a disjunct to a conditional
                    // `whole_frame` (`op_chain_is_only_param_derived`, for a caller
                    // holding a param-derived slot) while this side DELETED the
                    // conditional outright: WI-20260921-3G1YT found its `TypeValue` gate
                    // `callee_chain_reads_type_value` unread and generalized the rule to
                    // "always the whole frame chain".
                    //
                    // THE UNCONDITIONAL FORM SUBSUMES THE DISJUNCT — `whole_frame` is
                    // now always true, so a param-derived slot takes the whole chain by
                    // the general rule rather than by a case written for it. Taken this
                    // way and not the other because EE0EP's branch calls a function this
                    // side deleted, so it could not compile; and because a special case
                    // subsumed by a general rule is the shape 3G1YT was closing. EE0EP's
                    // own rows are what say the subsumption holds, and they are run.
                    let caller_requires = env.enclosing_frame_chain().clone();
                    // WI-20261001-80ZV8 — A SIBLING CALL AT ANOTHER INSTANCE READS THE
                    // CALLER'S CLAUSES AT THE CALLER'S INSTANCE. Callee and caller are one
                    // sort, so `requires Tag[T = T]` names ONE variable for both, and σ
                    // binds it for the callee: read through σ, the caller's own clause
                    // answered as the callee's instance and covered a requirement it does
                    // not hold. See [`chain_at_callers_instance`].
                    let another_instance =
                        enclosing_sort == Some(parent_sym) && !at_callers_instance;
                    let caller_requires = if another_instance {
                        chain_at_callers_instance(kb, &caller_requires, env.param_rigids())
                    } else {
                        caller_requires
                    };
                    let has_own_half = {
                        let chain = op_dict_entries(kb, fn_sym);
                        chain.entries().len() > chain.sort_len()
                    };
                    // WI-20261216-P0R3N — the operation's own `requires`, a spec operation's with a
                    // body in the spec included, are the call's to meet (kernel-language §8.7): a
                    // call through a dictionary of the spec the caller holds fills them as any call
                    // fills an operation's own, and is refused where it cannot. WI-20260909-SM910
                    // exempted such a call, the body's `requires` resolved where it was entered.
                    let own_half_open =
                        has_own_half && !own_requirements_fixed_at(kb, fn_sym, &subst, &projection_receivers);
                    // A rule body's call records them at its σ, for the weave to route where the
                    // clause dispatches the call ([`NodeOccurrence::call_requirements`]). An
                    // equation's side is typed where the rewriter splices it, and meets them there.
                    if has_own_half && env.in_rule_body() && env.enclosing_op().is_none() {
                        let requirements = own_requirements_at_call(kb, fn_sym, &subst, &projection_receivers);
                        occ.set_call_requirements(requirements.into());
                    }
                    // A comparison at a type the clause leaves open and holds no dictionary of
                    // its spec for — `rule related(?a, ?b) :- gte(?a, ?b)`, or `gte(?a, ?a)` at
                    // the `T` of a sort that requires nothing — is a call of its spec's member as
                    // any other is (073 §6.2): handed to the clause, which is refused where it
                    // declares no requirement of the spec, and reads the one it declares (decided
                    // with the user 2026-11-09).
                    let untyped_comparison = own_half_open
                        && env.clause_supplies_requirements(pos_args, named_args)
                        && kb.spec_op_primitive_of(fn_sym).is_some();
                    let spec_of_the_comparison =
                        untyped_comparison.then(|| defaulted_spec_op_parent(kb, fn_sym)).flatten();
                    // WI-828: a σ-refused requirement is a LOAD diagnostic —
                    // classifying `dispatch_dict: None` here loaded clean and
                    // died at eval reading the unbound `__req_*`.
                    let mut unsuppliable: Option<Box<RequirementRefusal>> = None;
                    // Not in a rule written in the callee's own sort, whose parameters are the
                    // clause's, rigid, and whose `requires` its citation supplies.
                    let sort_half_to_the_clause = env.enclosing_op().is_none()
                        && env.clause_supplies_requirements(pos_args, named_args)
                        && env.rule_domain().is_none_or(|d| !same_sort_canonical(kb, d, parent_sym))
                        && sort_requirements_carried_by_arguments(kb, fn_sym, parent_sym, &subst);
                    let rule_body_callee =
                        (env.enclosing_op().is_none() && !sort_half_to_the_clause).then_some(fn_sym);
                    // An untyped comparison builds nothing here: the clause supplies its dictionary,
                    // or the clause, or the query, is refused for it.
                    let dispatch_dict = if untyped_comparison {
                        None
                    } else {
                        build_concrete_dispatch_dict(
                            kb,
                            // WI-20260921-3G1YT — a RULE-body site, and only then: an
                            // operation-body site's unsuppliable deps are PARKED just below
                            // and decided against the callee's body, which is the right
                            // machinery; a rule body can neither park (the queue is drained
                            // before rule bodies are typed) nor be value-rescued.
                            // Not where the call's arguments carry the elements of the sort's
                            // `requires`, at a spec something provides: a call of a rule's own
                            // term leaves those to its clause, which supplies them as slots of the
                            // woven call, as its operation's own `requires` is left.
                            rule_body_callee,
                            &held_views,
                            &subst,
                            parent_sym,
                            callee_provision,
                            enclosing_sort,
                            &caller_requires,
                            env.param_rigids(),
                            &selections,
                            RequirementUse::Call,
                            // WI-945: asked for ONLY inside an operation body — see the park
                            // below for why a rule-body goal is a different question.
                            env.enclosing_op().is_some().then_some(&mut unsuppliable),
                        )
                        .map_err(|refusal| {
                            refusal.into_type_error(span, fn_sym, parent_sym, RequirementUse::Call)
                        })?
                    };
                    // WI-945 — §5.2's unconstrained-element refusal, PARKED for the
                    // pass that runs once every body is typed. A gate with a mechanism
                    // behind it rather than a corpus behind it, and a deferred report:
                    //
                    //  * `enclosing_op` (asked for above): this dictionary is the
                    //    call's only supply only in an OPERATION body, where eval
                    //    installs it or plain-applies. A RULE-body goal reaches eval
                    //    through the SLD bridge, which resolves real provider
                    //    dictionaries from the CONCRETE argument values
                    //    (`call_op_bridged` → `resolve_bridge_requirements`) and
                    //    SUSPENDS when it cannot — so an element unpinned at load is
                    //    the ORDINARY case there, every goal argument being a
                    //    variable. MEASURED: `gap3b.combiner`'s `combines_to(?b, ?r)`
                    //    (wi625 Layer B) and `PartialEq[T = PartialOrd.T]` at
                    //    `anthill.prelude.PartialOrd` are exactly this — 93 of the 97
                    //    instrumented hits across the workspace — and they all work.
                    //  * the report — deferred to [`report_unsuppliable_requirements`],
                    //    which reports every parked refusal once every callee is
                    //    classified; see [`UnsuppliableRequirement`].
                    //
                    // No `dispatch_dict.is_none()` guard beside this: the builder fills
                    // the slot on the one path that then returns `Ok(None)`, so a
                    // refusal here and a dictionary are already mutually exclusive.
                    // Proposal 066 §7.4: with no dictionary a same-sort member call would
                    // fall back to the inherit, handing the member a frame without its
                    // provision's conditions — unbound at eval. So it is a load error
                    // here, unless a refusal is already parked for it just below.
                    //
                    // WI-456 — "already parked" means a refusal that says MORE than this
                    // one does, and [`RequirementRefusal::no_scope_route`] says less: it is
                    // the signature for "no route, and none of the four reasons applies",
                    // whose tail can only advise declaring a slot. THIS error names both
                    // operations and the provision, and its repair ("or give it its own
                    // `requires …`") is the one an author can act on. So the least-specific
                    // signature YIELDS here rather than displacing it.
                    //
                    // MEASURED as the one regression the no-route arm caused across the
                    // workspace (7226 tests, this alone):
                    // `wi_1z3e7 a_helper_calling_a_member_directly_builds_its_dictionary`,
                    // where parking turned §7.4's message into the generic tail.
                    let parked_says_more =
                        unsuppliable.as_deref().is_some_and(|r| !r.no_scope_route);
                    if !serves && dispatch_dict.is_none() && !parked_says_more {
                        let provision = callee_provision.unwrap_or(parent_sym);
                        return Err(TypeError::ProvisionConditionOutOfScope {
                            span,
                            op: env.enclosing_op().unwrap_or(fn_sym),
                            spec_op_sym: fn_sym,
                            spec_sort_sym: provision,
                            provisions: SmallVec::from_elem(provision, 1),
                        });
                    }
                    if let Some(refusal) = unsuppliable {
                        // THE BUILTIN GATE, and since WI-20260921-3G1YT it is the WHOLE
                        // gate rather than the carrier signature's half of one. A spec op
                        // registered as a RESOLVER BUILTIN resolves STRUCTURALLY: the
                        // default body carrying the `requires` is never entered, so the
                        // dictionary is never consulted and no supply — a `provides` line,
                        // a pinned element, anything — would change its outcome. That is a
                        // property of the callee's SIGNATURE (a registry lookup), not of
                        // its body, which is what makes it a legitimate exemption under
                        // this ticket's rule while a body walk is not.
                        //
                        // IT WAS `refusal.unprovided.is_none() || !kb.is_builtin(…)`, so
                        // WI-945's unconstrained-element signature parked even at a
                        // builtin. That reading survived only because the body walk then
                        // dropped the entry anyway — a builtin's default body reads no
                        // slot — so the carve-out never had to be right. With the walk
                        // gone it is loud, and it is wrong: MEASURED, `Holder requires
                        // Ord[T]` whose `atLeast(a: T, b: T) = gte(a, b)` reaches
                        // `PartialOrd`'s own `requires PartialEq[T]` at a rigid, and
                        // `wi1110 …a_converted_spec_lends_its_names` is refused although
                        // `gte` never consults the slot. The harm the WI-945 signature
                        // exists to prevent is an eval-time `__req_* not bound`, and a
                        // structural resolution cannot produce one. (`gte` left the gate with
                        // WI-20260909-SM910, a comparison being its carrier's member; the
                        // wi1110 row still loads, measured.)
                        if !kb.is_builtin(fn_sym) {
                            kb.unsuppliable_requirements.push(UnsuppliableRequirement {
                                span,
                                source: occ.span.source,
                                callee_op: fn_sym,
                                callee_sort: parent_sym,
                                usage: RequirementUse::Call,
                                refusal,
                            });
                        }
                    }
                    // WI-822 LEG 1: and the callee's OWN op-scoped slots, from the same
                    // substitution. Its caller chain is the COMPOSED one — a callee op
                    // slot may forward from the caller's own op slots, which is how an
                    // op-scoped requirement relays hop to hop — whereas the instance
                    // dict above must not (see `TypingEnv::enclosing_chain`). In a call of
                    // a rule's own term only where the call's types fix every one of them —
                    // such a call is decided at load, as in an operation body — or where one
                    // is open that no argument carries, which no condition of the clause could
                    // derive. One an argument carries is the clause's to supply.
                    if let Some(spec_sort) = spec_of_the_comparison {
                        dispatch_to_the_clause(kb, env, occ, fn_sym, spec_sort, span)?;
                    }
                    if !untyped_comparison {
                    let own_half_to_the_clause = env.clause_supplies_requirements(pos_args, named_args)
                        && own_half_open
                        && own_requirements_carried_by_arguments(kb, fn_sym);
                    // A chain the clause supplies: the call carries its slots, each read by a
                    // condition of the clause. Not a call woven as dispatched, whose condition is
                    // its sort's dictionary; and not one whose own half the call fixes, stamped
                    // here, beside a sort half left open — that half is derived from the values
                    // where the call runs, a stated limit.
                    if (own_half_to_the_clause || (sort_half_to_the_clause && !has_own_half))
                        && !woven_call_dispatches(kb, fn_sym)
                    {
                        leave_to_the_clause(kb, occ, fn_sym, ClauseCondition::Slots);
                    }
                    if !own_half_to_the_clause {
                    let park = OpSlotParkSite::for_call(kb, fn_sym, env.enclosing_op(), span, occ.span.source);
                    stamp_op_scoped_dicts(
                        kb,
                        occ,
                        &subst,
                        fn_sym,
                        &caller_requires,
                        env.param_rigids(),
                        &selections,
                        park,
                        &projection_receivers,
                        &held_views,
                        span,
                        RequirementUse::Call,
                    )?;
                    }
                    classify(
                        kb,
                        occ,
                        CallClass::ConcreteApplyWithin {
                            fn_target_sym: fn_sym,
                            callee_spec_sort: parent_sym,
                            spec_op_sym: fn_sym,
                            enclosing_sort,
                            resolved_tree: None,
                            frame: match dispatch_dict {
                                Some(dict) => CalleeFrame::Dict(dict),
                                None if at_callers_instance => CalleeFrame::Inherited,
                                None => CalleeFrame::Absent,
                            },
                            enclosing_op: env.enclosing_op(),
                        },
                    );
                    }
                }
            }
        }

        return Ok(TypeResult {
            ty: resolved_ret,
            env: env.clone(),
            effects,
            node: Rc::clone(occ),
        });
    }

    // Path 2: variable with arrow type. WI-341 Stage A: the env carries `Value`.
    // WI-361/WI-342: one carrier-agnostic read — a ground (`Value::Term`) and a
    // `Value::Node` callback arrow (denoted-bearing effect, e.g. `Modify[a]`)
    // both flow through `extract_function_type_parts`, the occurrence never
    // re-grounded.
    if let Some(fn_type) = env.lookup_var(fn_sym) {
        // WI-20260904-50B2K part (c), step 2 — ∀-ELIMINATION HERE, WHERE THE COMMENT THIS
        // REPLACES SAID NONE COULD ARRIVE. That reading was correct and is now out of date,
        // and the sentence it turned on is the one worth keeping: "what would make it
        // reachable is let-polymorphism … that is the capability the PolyType makes
        // expressible and this ticket does not deliver." It delivers it now, from the other
        // end — not by eta-lifting an operation into a `let`, but by GENERALIZING A LAMBDA
        // whose binder the walk could not pin, so `let g = lambda x -> x + x` binds a ∀ and
        // `g(2)` is this path.
        //
        // The instantiation is per REFERENCE, exactly as `check_bare_ref`'s is, so two uses
        // of one `g` share no variable and each is checked at its own carrier. Its
        // obligations are handed to the walk ([`WalkSolutions::note_instantiation`]) rather
        // than tested here: the arguments have not been unified yet, so the fresh carrier
        // is not pinned until the loop below runs — and the machinery that answers "was
        // this variable seen at a providing carrier" already exists, with one owner.
        let fn_type = match instantiate_poly_type(kb, &fn_type) {
            Some(inst) => {
                // THE SAME LOUD READING AS `check_bare_ref`'s: a context nothing claims is
                // a constraint dropped. With no `solving` there is no walk to claim it at
                // all, which is the same absence and is reported the same way.
                let claimed = solving
                    .as_deref_mut()
                    .map(|w| w.note_instantiation(kb, &inst.binder_map, occ))
                    .unwrap_or(0);
                if !inst.obligations.is_empty() && claimed == 0 {
                    return Err(TypeError::Other {
                        site: TypeError::here(),
                        span,
                        context: TypeErrorContext::OperationAsFunctionValue { op_name: fn_sym },
                        expected: "a quantified function value whose constraints this walk \
                                   can discharge"
                            .to_string(),
                        actual: format!(
                            "a `PolyType` carrying {} constraint(s) no deferred requirement \
                             claims (WI-20260904-50B2K part (c))",
                            inst.obligations.len()
                        ),
                    });
                }
                inst.ty
            }
            None => fn_type,
        };
        // WI-798: the callee is classified ONCE for the whole path — the
        // result/effects read here, the WI-792 positional argument check, and the
        // WI-783 named-label resolution below all read THIS extraction. They used
        // to derive it up to four times per application, each a head classify plus
        // a fresh binding vector with every bound type cloned in. Via
        // `extract_callable_type`, not `extract_type`: the child-key pre-intern it
        // performs is what lets a `Value::Node` callee's children be found at all,
        // and it used to happen inside `arrow_parts` on the line below.
        let callee_ty = extract_callable_type(kb, &fn_type);
        if let Some((ret_ty, call_effects)) =
            extract_function_type_parts(kb, &callee_ty, env.param_rigids())
        {
            // THE APPLICATION MATCH (kernel-language §4.4): the arguments meet the function's
            // `A`, read ONCE for the whole path (WI-798) and alike for both spellings — every
            // arrow is a `Function`, so an `arrow` and a `Function[A, B, E]` are checked the same
            // way, a positional argument against the component at its position and a named one
            // against the component with its label.
            let target = match application_target(kb, &Substitution::new(), &callee_ty) {
                // A lambda's binder names name its arguments in a call of its value (§4.4).
                ApplicationTarget::Tuple(fields) => {
                    ApplicationTarget::Tuple(components_named_by_binders(kb, &fn_type, fields))
                }
                other => other,
            };
            // The function's own parameters read at the arguments (050.1 §5.2): `w(q)` over
            // `(z: …) -> … @ {Modify[z]}` writes `Modify[q]`, as a call of an operation by name
            // re-keys its parameters.
            let places = ApplicationPlaces::of(
                kb,
                env,
                &fn_type,
                &target,
                pos_args,
                named_args,
                pos_results,
                named_results,
            );
            // A parameter type, the result or a row label projecting one of the function's own
            // parameters (`(x: Box, y: x.E) -> x.E`) is read at the argument it takes, as a
            // call of an operation by name reads one (kernel-language §4.4).
            let target = match target {
                ApplicationTarget::Tuple(fields) => ApplicationTarget::Tuple(
                    fields
                        .into_iter()
                        .map(|(l, t)| Ok((l, places.read_at_arguments(kb, &t, fn_sym, span)?)))
                        .collect::<Result<_, TypeError>>()?,
                ),
                ApplicationTarget::Whole(a) => {
                    ApplicationTarget::Whole(places.read_at_arguments(kb, &a, fn_sym, span)?)
                }
                other => other,
            };
            let ret_ty = places.read_at_arguments(kb, &ret_ty, fn_sym, span)?;
            let ret_ty = places.result_at_arguments(kb, &ret_ty);
            let call_effects: Vec<Value> = call_effects
                .iter()
                .map(|e| places.read_at_arguments(kb, e, fn_sym, span))
                .collect::<Result<_, TypeError>>()?;
            // Each label of the row as the application incurs it, in the row's order.
            let at_call: Vec<Vec<Value>> = call_effects.iter().map(|e| places.at_call(kb, e)).collect();
            // WI-516: `f(arg…)` performs the arrow's OWN call effect UNIONED with
            // the effects of EVALUATING each argument — the same arg-effect
            // accumulation Path 1 (known op) and Path 3 (unknown functor) do.
            // Omitting it dropped an effectful nested argument: `f(delayForce(m))`
            // lost the inner `delayForce(m)`'s effect (only `let a = delayForce(m);
            // f(a)` accumulated it), under-reporting a call's effect row.
            hold_application_to_guarded_row(
                kb,
                env,
                flow,
                &fn_type,
                &call_effects,
                &at_call,
                fn_sym,
                pos_args,
                named_args,
                span,
            )?;
            let mut effects: Vec<Value> = Vec::with_capacity(call_effects.len());
            for incurred in &at_call {
                merge_effects_into(kb, &mut effects, incurred);
            }
            for r in pos_results.iter().chain(named_results.iter()).flatten() {
                merge_effects_into(kb, &mut effects, &r.effects);
            }
            // WI-792: CHECK THE ARGUMENTS against the arrow's parameter list.
            // Until this ran, the `param` slot was DISCARDED here — only `result`
            // and `effects` were read — so a function-VALUE application enforced
            // nothing about what it was handed. `f(true, 7)` against a declared
            // `(x: Int64, y: Bool) -> Int64` loaded clean and an operation
            // declared `-> Int64` returned `Bool(true)`. No permutation and no
            // subtyping were involved: the call put each value in the wrong slot
            // and nothing objected. It is also what made WI-782's premise — that a
            // mis-aligned parameter list would then fail on the TYPES — hold only
            // where conformance is checked, which this site was not.
            //
            // The relation is [`validate_arg_against_param`], CALLED rather than
            // restated. A bespoke comparison here would get the types right and
            // silently lose the three things that function already owns: the
            // WI-408 some-coercion, the `is_reflect_term_type` reflection bypass,
            // and the WI-385/WI-469 groundness discipline. A function-value
            // application is simply the THIRD argument position (after the
            // named-operation and entity-field ones that function's doc names),
            // not a new relation — so it also ACTS on `WrapSome` below rather than
            // treating it as Ok, which would leave a value bare in memory while
            // its type says `Option[T]` (the WI-385 interim WI-408 replaced).
            //
            // `subst` is fresh: unlike Path 1 there is no callee SIGNATURE to
            // instantiate here. WI-20260904-50B2K — but its bindings ARE read, at the
            // return below. The premise this comment used to state ("an arrow VALUE's
            // type is already whatever the environment resolved it to — so nothing
            // outside these loops reads a binding they make") held only while an
            // un-annotated lambda binder was minted as an inert `type_var`. Once rung 3
            // mints the engine's own variable, a let-bound `lambda q -> q` has type
            // `?v -> ?v`, checking the argument binds `?v`, and DISCARDING that binding
            // returned `?v` as the call's type: `let g = lambda q -> q  g(x)` in a
            // `-> String` operation reported "expected String, got ??param".
            let mut subst = Substitution::new();
            let mut arg_errors: Vec<TypeError> = Vec::new();
            // WI-408: `(child-index, declared Option type)`, materialized below.
            let mut some_wraps: Vec<(usize, Value)> = Vec::new();
            let supplied = pos_args.len() + named_args.len();
            // Where `A` was a variable the call's own arguments decide it, and the tuple handed
            // over keeps their labels: nothing on the callee's side recorded labels to relabel a
            // positional one by.
            let mut gather_keeps_labels = false;
            let target = match target {
                // `A` NOT KNOWN YET — an un-annotated lambda's `?param`. The one argument is
                // `A` as the call presents it, and several are the tuple they make, labelled
                // where the call labels them: checking them binds `A` (WI-20260904-50B2K:
                // `let g = lambda q -> q  g(x)` returned `?v` with the binding discarded).
                ApplicationTarget::Var(a) if pos_args.len() == 1 && named_args.is_empty() => {
                    ApplicationTarget::Whole(a)
                }
                ApplicationTarget::Var(a) => {
                    let mut fields: Vec<(Symbol, Value)> = Vec::with_capacity(supplied);
                    // `check_apply_iter` bailed on any ill-typed child up front, so every
                    // argument has its type.
                    let arg_ty = |r: &Result<TypeResult, TypeError>| {
                        r.as_ref().map(|r| r.ty.clone()).expect("an argument typed Ok")
                    };
                    for (i, r) in pos_results.iter().enumerate() {
                        let label = kb.intern(&positional_label(i));
                        fields.push((label, arg_ty(r)));
                    }
                    for ((label, _), r) in named_args.iter().zip(named_results) {
                        let short = short_name_of(kb.local_name_of(*label)).to_owned();
                        let label = kb.intern(&short);
                        fields.push((label, arg_ty(r)));
                    }
                    let tuple = named_tuple_value(kb, &fields, occ.span, occ.owner);
                    // `a` is a flexible variable (a rigid one is no `Var` target), so this binds
                    // it unless the occurs check refuses: an argument whose type holds `A`
                    // itself, which no tuple of the arguments can be.
                    if !unify_types(kb, &mut subst, &a, &tuple) {
                        return Err(TypeError::TypeMismatch {
                            site: TypeError::here(),
                            span,
                            context: TypeErrorContext::OperationArgument {
                                op_name: fn_sym,
                                param: kb.intern("arity"),
                            },
                            expected: a,
                            quoted: None,
                            actual: tuple,
                        });
                    }
                    gather_keeps_labels = true;
                    ApplicationTarget::Tuple(fields)
                }
                other => other,
            };
            // `A`'s components, for the gather below; `None` where the application is already
            // the one value `A` takes. The `Apply` frame spread a one tuple at a tuple `A` into
            // the arguments it holds ([`spread_one_tuple_argument`]) before this ran.
            let mut gather: Option<Vec<(Symbol, Value)>> = None;
            match &target {
                ApplicationTarget::Tuple(fields) => {
                    // WI-426 / WI-783 / WI-1100: which component each argument meets, and the
                    // coverage — the ONE binder a call of an operation by name uses too, so the
                    // two callee kinds report a label or a count alike.
                    let binding = bind_call_arguments(
                        kb,
                        fields,
                        pos_args.len(),
                        named_args,
                        fn_sym,
                        "this function value's type",
                        span,
                    );
                    // A label that meets no component is the fault where there is one, and the
                    // count it leaves short only its consequence.
                    if binding.label_errors.is_empty() {
                        if let Some(err) =
                            function_value_arity_error(kb, fields.len(), &binding, supplied, fn_sym, span)
                        {
                            return Err(err);
                        }
                    }
                    arg_errors.extend(binding.label_errors);
                    // WI-20260827-1F0QP: a mixed application ranks its positional arguments
                    // among the components the labels left open, as a call by name does.
                    let pos_slots = positional_param_indices(kb, fields, pos_args.len(), named_args);
                    for (i, r) in pos_results.iter().enumerate() {
                        let (Ok(arg_result), Some((slot, slot_ty))) =
                            (r, pos_slots[i].and_then(|p| fields.get(p)))
                        else {
                            continue;
                        };
                        match check_function_value_argument(
                            kb, env, &mut subst, solving.as_deref_mut(), fn_sym, *slot, slot_ty, arg_result, span,
                        ) {
                            ArgValidation::Ok => {}
                            ArgValidation::WrapSome { declared } => some_wraps.push((i, declared)),
                            ArgValidation::Fail(err) => arg_errors.push(err),
                        }
                    }
                    // An UNKNOWN label matches no component and is reported once, by the
                    // coverage above; a DUPLICATE one does match and is checked too, as the
                    // call of an operation by name checks it.
                    for (i, (arg_name, _)) in named_args.iter().enumerate() {
                        let Ok(arg_result) = &named_results[i] else { continue };
                        let Some((slot, slot_ty)) = match_named_arg_param(kb, fields, *arg_name)
                            .map(|(s, t)| (*s, t.clone()))
                        else {
                            continue;
                        };
                        match check_function_value_argument(
                            kb, env, &mut subst, solving.as_deref_mut(), fn_sym, slot, &slot_ty, arg_result, span,
                        ) {
                            ArgValidation::Ok => {}
                            ArgValidation::WrapSome { declared } => {
                                some_wraps.push((pos_args.len() + i, declared))
                            }
                            ArgValidation::Fail(err) => arg_errors.push(err),
                        }
                    }
                    gather = Some(fields.clone());
                }
                // `A` IS ONE VALUE: the one argument is `A`. A label names nothing here — the
                // binder name of a function of one parameter is no part of its type (§4.4).
                ApplicationTarget::Whole(a) => {
                    for (arg_name, _) in named_args {
                        arg_errors.push(TypeError::Other {
                            site: TypeError::here(),
                            span,
                            context: TypeErrorContext::OperationArgument {
                                op_name: fn_sym,
                                param: *arg_name,
                            },
                            expected: "positional arguments — this function value's argument \
                                       type is no tuple, so it has no component a label could meet"
                                .to_string(),
                            actual: format!(
                                "named argument '{}'",
                                short_name_of(kb.local_name_of(*arg_name))
                            ),
                        });
                    }
                    if named_args.is_empty() && pos_args.len() != 1 {
                        return Err(TypeError::Other {
                            site: TypeError::here(),
                            span,
                            context: TypeErrorContext::OperationArgument {
                                op_name: fn_sym,
                                param: kb.intern("arity"),
                            },
                            expected: "1 argument — this function value's argument type is no \
                                       tuple"
                                .to_string(),
                            actual: format!(
                                "{supplied} argument{}",
                                if supplied == 1 { "" } else { "s" }
                            ),
                        });
                    }
                    if let (Some(Ok(arg_result)), true) = (pos_results.first(), named_args.is_empty()) {
                        let slot = kb.intern(&positional_label(0));
                        match check_function_value_argument(
                            kb, env, &mut subst, solving.as_deref_mut(), fn_sym, slot, a, arg_result, span,
                        ) {
                            ArgValidation::Ok => {}
                            ArgValidation::WrapSome { declared } => some_wraps.push((0, declared)),
                            ArgValidation::Fail(err) => arg_errors.push(err),
                        }
                    }
                }
                // The callee's type binds no `A` (a `Function` without one): nothing to check,
                // named so it is a decision rather than a fallthrough.
                ApplicationTarget::NoVerdict | ApplicationTarget::Var(_) => {}
            }
            if !arg_errors.is_empty() {
                return Err(aggregate_errors(arg_errors));
            }
            if let Some(err) = places.placeless_refusal(kb, fn_sym, &call_effects, span) {
                return Err(err);
            }
            // At load the application takes its TUPLED FORM, `f(7, 1)` over `(x: Int64, y:
            // Int64) -> R` becoming `f((x: 7, y: 1))` (§4.4): the conversion needs `A`'s labels,
            // which the run time does not have, and hands every callable the one value its own
            // tuple takes — an operation of several parameters takes its components, by label
            // or by position as it met its slot, a lambda hands it to its pattern. AFTER the
            // some-wraps, which index the ORIGINAL children: a coerced argument is wrapped
            // before it becomes a component.
            let original_occ = occ;
            let named_node;
            let occ = if let Some(fields) = gather {
                named_node = gather_args_into_tuple(
                    kb,
                    occ,
                    &fields,
                    gather_keeps_labels,
                    &some_wraps,
                    pos_results,
                    named_args,
                    named_results,
                )
                .ok_or_else(|| {
                    // A non-`Apply` occurrence, or an argument meeting no component — both
                    // refused above, so unreachable; loud rather than falling back to `occ`,
                    // which would hand eval the un-normalized call.
                    debug_assert!(false, "the application's gather declined a well-formed call");
                    TypeError::Other {
                        site: TypeError::here(),
                        span,
                        context: TypeErrorContext::OperationArgument {
                            op_name: fn_sym,
                            param: kb.intern("arity"),
                        },
                        expected: "an application whose arguments each meet one component of \
                                   the function's argument type"
                            .to_string(),
                        actual: "an application this typer cannot gather into that tuple"
                            .to_string(),
                    }
                })?;
                &named_node
            } else if some_wraps.is_empty() {
                occ
            } else {
                named_node = wrap_some_children(kb, occ, &some_wraps, pos_results, named_results);
                &named_node
            };
            if let Some(w) = solving.as_deref_mut().filter(|_| !Rc::ptr_eq(original_occ, occ)) {
                w.application_rebuilt(original_occ, occ);
            }
            // WI-20260904-50B2K — resolved through the argument check's own `subst`, the
            // same way Path 1 resolves its declared return. For a ground arrow this is an
            // identity. BOTH HALVES, and Path 1 is the precedent: resolving only the
            // return type would have one call reporting two states of one σ — a variable
            // the argument check pinned, solved in the type and unsolved in the effect
            // row. Found by `/code-review`.
            let ret_ty = resolve_type_deep_value(kb, &subst, &ret_ty);
            let effects: Vec<Value> = effects
                .into_iter()
                .map(|e| resolve_type_deep_value(kb, &subst, &e))
                .collect();
            return Ok(TypeResult {
                ty: ret_ty,
                env: env.clone(),
                effects,
                node: Rc::clone(occ),
            });
        }
    }

    // Path 3: unknown functor — collect arg effects (from pre-computed
    // results) and fall back to the declared return type if any.
    let mut effects: Vec<Value> = Vec::new();
    for r in pos_results.iter().chain(named_results.iter()) {
        if let Ok(r) = r {
            merge_effects_into(kb, &mut effects, &r.effects);
        }
    }
    let _ = pos_args;
    let _ = named_args;
    // An arrow written in a rule body's own term is a type written as a term
    // ([`rule_body_type_term`]), a value of `Type` as a sort name there is; its components
    // were typed as data. Under a compound expression the text is an operation body's, where
    // an arrow names no value; and a name the program declares is not the arrow.
    if env.in_rule_own_term()
        && kb.symbol_declares_nothing(fn_sym)
        && occ.as_expr().is_some_and(|e| rule_body_type_term(kb, e))
    {
        return Ok(TypeResult {
            ty: Value::term(kb.make_sort_ref_by_name("anthill.prelude.Type")),
            env: env.clone(),
            effects,
            node: Rc::clone(occ),
        });
    }
    // WI-1063: the declared return becomes this call's result here too, outside the Path-1
    // block, so the opening runs here as well — a callee with a recorded return but no full
    // `OperationInfo` is still a callee, and a rule that holds only on the path the typer
    // usually takes is not a rule.
    //
    // WI-1078 REACHES THIS SITE AND CANNOT FIRE ON IT, which is stated rather than left to be
    // rediscovered. Path 1 is entered iff `lookup_operation_info_full` succeeded, so anything
    // arriving here has NO decodable signature — and that is the exact condition on which
    // `unbound_return_var_openings` returns an empty map, because "bound" is a question about a
    // signature it cannot read. So the anonymous/omitted spellings still open here and a NAMED
    // unbound one does not: this path keeps WI-1063's rule, deliberately, since the evidence
    // WI-1078 runs on is absent. `fn_sym` is passed anyway so the site cannot silently drift
    // out of the set if the Path-1 gate is ever widened.
    lookup_operation_return_type(kb, fn_sym)
        .map(|ret| {
            let ret = open_existential_return(
                kb,
                fn_sym,
                &ret,
                &HashSet::new(),
                &[],
                None,
                None,
                occ.span,
                occ.owner,
            )
            .unwrap_or(ret);
            TypeResult {
                ty: ret,
                env: env.clone(),
                effects,
                node: Rc::clone(occ),
            }
        })
        .ok_or_else(|| {
            // WI-565: refine the terse "unknown functor" when the bare name IS a
            // member operation of some sort — bare member names are in scope only
            // within their defining sort, so name the owning sort(s) and the
            // qualified/dot remedy. A genuinely-unknown name (no owning sort)
            // keeps the plain `UnknownApplyFunctor`.
            let candidates = member_owning_sorts_for_bare(kb, fn_sym);
            if candidates.sorts.is_empty() {
                TypeError::UnknownApplyFunctor { span, name: fn_sym }
            } else {
                TypeError::BareMemberCall {
                    span,
                    member: fn_sym,
                    owning_sorts: candidates.sorts,
                    dot_dispatchable: candidates.dot_dispatchable,
                }
            }
        })
}

/// WI-218: allocate a rewritten `apply` term with `fn = impl_op_sym`,
/// keeping the same args, and record it against `site` in `kb.dispatch_rewrites`.
///
/// THAT MAP IS DIAGNOSTIC-ONLY — reflection / proof tooling that wants to see the
/// elaborated Term shape, and nothing else. This doc used to say "the post-typing
/// rewrite pass uses these maps to substitute the rewritten term into operation
/// bodies bottom-up"; no such pass exists. Runtime reads `CallClass` off the
/// `NodeOccurrence` directly (post-WI-248), and after WI-873 the map is keyed by
/// [`crate::kb::CallSite`], so a term→term substitution could not read it even if one
/// wanted to. (Found in review of WI-873, which rewrote the words around that clause
/// and left it, contradicting the field's own doc one file over.)
///
/// `apply_functor` is the `anthill.reflect.Expr.apply` symbol the caller already
/// holds. Taking it rather than re-interning the short name "apply" keeps it the
/// same `Symbol` the loader registered, which the eval's reflect-symbol cache
/// compares against. (Before WI-873 it was read back off a synthesized "original
/// apply" term, which is where that same symbol came from.)
pub(crate) fn record_apply_rewrite(
    kb: &mut KnowledgeBase,
    site: crate::kb::CallSite,
    apply_functor: Symbol,
    named_args: &SmallVec<[(Symbol, TermId); 2]>,
    pos_args: &SmallVec<[TermId; 4]>,
    spec_op_sym: Symbol,
    impl_op_sym: Symbol,
) {
    if kb.dispatch_rewrite_at(site).is_some() {
        // Idempotent — the same call site may be type-checked through
        // multiple paths (e.g. when the typer is invoked twice on a
        // body). The first rewrite is canonical.
        return;
    }
    let fn_arg = kb.intern("fn");
    let new_fn_ref = kb.alloc(Term::Ref(impl_op_sym));
    let new_named: SmallVec<[(Symbol, TermId); 2]> = named_args
        .iter()
        .map(|(s, t)| {
            if *s == fn_arg {
                (*s, new_fn_ref)
            } else {
                (*s, *t)
            }
        })
        .collect();
    let rewritten_apply = kb.alloc(Term::Fn {
        functor: apply_functor,
        pos_args: pos_args.clone(),
        named_args: new_named,
    });
    kb.record_dispatch_rewrite(site, rewritten_apply, spec_op_sym);
}

/// Last segment of a dotted qualified name (`foo.bar.baz` → `baz`).
/// Returns the input unchanged when it has no dot.
pub(crate) fn short_name_of(qn: &str) -> &str {
    qn.rsplit_once('.').map(|(_, s)| s).unwrap_or(qn)
}

/// WI-958 — THE one reader of "which symbol declares this operation". Every other
/// site that wants an op's owner goes through this, so the answer cannot be spelled
/// two ways: [`spec_op_parent_sort`] layers the spec-sort gates on it, and callers
/// wanting a member's SORT layer `has_kind(.., Sort)` (see `call_bracket_scopes`,
/// `rigidify_op_type_params`, the WI-374 member tie) — because this deliberately
/// returns the NAMESPACE for a free op, which declares no type parameters.
///
/// The parent owns the op's `requires_chain` — the right `callee_spec_sort` to feed
/// into `build_projected_requirements_list` (WI-228 fix: the previous Pin-now path
/// passed the spec sort instead of the impl's parent, so projections walked an
/// empty chain).
///
/// NOT [`KnowledgeBase::declaring_scope_symbol`], which answers the same question
/// from the symbol table and which a reader whose subject is a type param at depth 2
/// (`<ns>.<Sort>.<op>.<T>`, TWO plausible owners) rightly prefers — WI-943's
/// `op_declared_type_param_var` did, until WI-954 removed the need to ask at all.
/// This one's subject is always a DIRECT child of the scope it wants, so
/// the split has nothing to decide. What separates them is the symbols that are
/// NOT operations — this is called with any apply functor. MEASURED over
/// stdlib + anthill-stl (2598 distinct symbols): the two agree for all 373
/// operations and all 246 entity constructors, and disagree for 293 others — 227
/// entity FIELDS and 53 callback param/result slots, where the scope link is absent
/// or points a level up, and the 13 DOT-LESS names (the kernel vocabulary `Fact` /
/// `Sort` / `Rule` / `meta` / …, and the `anthill` namespace root), where the split
/// correctly finds NO parent and the scope link answers the `<global>` pseudo-scope.
///
/// That last group decides it — and say the strength of it plainly: a LATENT trap,
/// not a live bug. A caller like [`spec_op_backed_by`] does
/// `impl_parent_of_op(member)?` to reach a CARRIER SORT, so the scope link would
/// hand it `<global>` where the split stops: a `?` meaning "no owner, give up" turned
/// into a wrong answer that reads as a real one. But nothing in the tested surface
/// can tell the two apart — MEASURED, with this body replaced by
/// `declaring_scope_symbol` the whole workspace ran 4084 tests with exactly ONE
/// failure, the WI-958 test written against this paragraph. So it is a judgement
/// between two spellings that both work today, settled on failure mode: the split's
/// domain is exactly its readers' — it cannot answer a scope that is not a
/// declaration.
///
/// (The `kind_of`-vs-`has_kind` asymmetry between those caller-side gates and
/// [`spec_op_parent_sort`] was real, and WI-956 settled it — in `has_kind`'s favour,
/// against a driven case. The gate now lives once, in [`impl_parent_sort_of_op`].)
///
/// Note the qualified name is read via `qualified_name_of`, NOT by walking
/// `by_qualified_name` — one symbol can be registered under several keys (`BigInt`
/// alongside `anthill.prelude.BigInt`), and only the canonical name is the one this
/// splits.
pub fn impl_parent_of_op(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    let qn = kb.qualified_name_of(op_sym);
    let (parent_qn, _) = qn.rsplit_once('.')?;
    kb.try_resolve_symbol(parent_qn)
}

/// WI-956 — [`impl_parent_of_op`] narrowed to the case its callers almost always
/// mean: the SORT that declares `op_sym`, and `None` for a FREE operation (whose
/// parent is a NAMESPACE, which declares no type parameters and owns no requirement
/// slots). Five sites spelled this as `impl_parent_of_op(..).filter(kind is Sort)`;
/// [`spec_op_parent_sort`] is this plus its two extra gates.
///
/// `has_kind`, not `kind_of`. This is the WHOLE point of the function, so state it
/// once here rather than five times: a symbol's categories are a SET (§6.3 — an
/// eponymous constructor IS its sort), and `kind_of` reports only the FIRST-declared
/// one. The two answers differ, and DRIVEN, not argued:
///
/// ```text
/// entity Rec(n: Int64)          -- §6.3 sugar: registers Rec as Entity, then Sort
/// sort Rec                      -- the same name, now with a body
///   sort T = ?
///   operation peek(x: T) -> T
/// end
/// ```
///
/// loads clean, and `Rec` comes out `kinds = [Entity, Sort]` with
/// `type_params_of_sort(Rec) == ["T"]`. Under `kind_of` the gate answers "not a sort"
/// and `call_bracket_scopes(peek)` returned `[]` — the sort's own `T` silently
/// missing from the bracket scopes, so `peek[T = …]` could not name it. The same
/// misread dropped the parent in [`rigidify_op_type_params`], the WI-374 member tie,
/// [`names_any_requirement_slot`] and [`callee_requirement_slots`]. Write the two
/// declarations the other way round and everything works, which is precisely the
/// source-order sensitivity `kind_of`'s own doc warns against.
///
/// Inert on today's libraries, and that is worth writing down rather than leaving as
/// a green suite: MEASURED over stdlib + anthill-stl (2598 symbols), 64 sorts are
/// invisible to `kind_of` — all 64 from the top-level `entity X(…)` sugar, whose
/// desugared body is that one entity — and 0 of them carries a type param, a named
/// requirement slot or a `requires` chain, so 0 of the 373 operations has such a
/// parent. It takes the re-declaration above to build one.
pub(crate) fn impl_parent_sort_of_op(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    impl_parent_of_op(kb, op_sym).filter(|p| kb.has_kind(*p, crate::intern::SymbolKind::Sort))
}

/// WI-883 (058 §3.9) — a DEFAULTED spec op called at a carrier that is not an instance of
/// its spec: the refusal, or `None` when the call may run its default body.
///
/// NO SUPPLIER IS THE GAP A DEFAULT FILLS ONLY FOR AN INSTANCE. The default body's sibling
/// calls dispatch through the carrier's own provision, so at a carrier with none it is
/// entered and dies on the first of them — `max(p, q)` on a `P` providing `Eq` and
/// `PartialOrd` but not `WeakOrd` died "operation has no body: WeakOrd.compare".
///
/// AN OPERATION BODY ONLY, for the body-less arm's reason: a rule-body call is
/// `check_rule_body_requirements`' to judge, with the clause's declared `requires(…)` in
/// hand.
///
/// TWO HALVES, BOTH REQUIRED, cheapest first. [`carrier_is_an_instance`] finds no provision
/// of the spec at this carrier by any route — the binding-blind half, which alone cannot
/// see a GENERIC witness. And the call's own resolution fails — the half that sees one, and
/// that honours what the call site holds: its explicit selection (`f[Spec = W](…)`, 058
/// §4.1 tier 1), the enclosing sort's and operation's `requires` (with σ, as the body-less
/// arm's dispatch reads them, so the two arms agree). Neither alone: the resolution by
/// itself ends `NoMatch` wherever a call leaves an element open (`isEmpty(nil)`), and every
/// such program runs.
///
/// Which calls owe the instance is [`defaulted_call_owes_an_instance`]'s. A spec WITH an
/// abstract member owes it at EVERY member, including a default that happens never to reach
/// the abstract one (`label(s: T) -> Int64 = 0`): calling a spec's operation asserts the
/// carrier is an instance (058 §3.9), and what one default body reads today is that body's
/// business, not the call's — WI-20260921-3G1YT's reason for deleting the body walks, one
/// question over. A decision, raised by /code-review, and kept. A spec whose every member has
/// a body owes it at a member taking the carrier, where something provides the spec (decided
/// with the user 2026-11-14); a spec nothing provides is a parameterized module, whose every
/// operation runs by itself.
#[allow(clippy::too_many_arguments)]
fn defaulted_call_at_non_instance(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    goal: &SortGoal,
    selections: &[InstanceSelection],
    carrier: Symbol,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    if !env.in_evaluated_body()
        || carrier_is_an_instance(kb, carrier, goal.spec_sort)
        || !defaulted_call_owes_an_instance(kb, fn_sym, goal.spec_sort)
        || op_requires_covers_call(kb, env, subst, goal.spec_sort)
    {
        return None;
    }
    let sigma = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    let scope = ResolutionScope {
        available_requires: env.enclosing_requires(),
        sigma: Some(&sigma),
        pin: pinned_selection_for(kb, selections, goal.spec_sort),
        sub_goal_requires: env.sub_goal_requires(),
    };
    if !matches!(
        resolve(kb, goal, &scope),
        ResolutionResult::NoMatch { .. } | ResolutionResult::Undecided { .. }
    ) {
        return None;
    }
    // WI-20261122-CXR5B — a spec asked for a provision at what the call fixes
    // ([`spec_asks_provisions`]) is refused as the body-less call is: "no provision of `S` binds
    // …", naming every type-var the call fixes to a sort, not the carrier at its single carrier
    // parameter alone.
    if spec_asks_provisions(kb, goal.spec_sort) {
        let bindings: Vec<(Symbol, Symbol)> = sort_carrier(kb, goal.spec_sort)
            .type_vars
            .iter()
            .filter_map(|&tv| {
                let vid = type_param_vid_in_sort(kb, goal.spec_sort, tv)?;
                let b = spec_param_binding(kb, subst, vid).filter(|b| type_is_ground(kb, b))?;
                carrier_sort_of_value(kb, &b).map(|sort| (tv, sort))
            })
            .collect();
        if !bindings.is_empty() {
            return Some(TypeError::NoProvisionAtCarriers {
                span,
                callee_op: fn_sym,
                spec_sort_sym: goal.spec_sort,
                bindings,
                body: if env.enclosing_op().is_some() { CallBody::Operation } else { CallBody::Constant },
                declares: env
                    .op_requires()
                    .iter()
                    .any(|r| same_sort_canonical(kb, r.required_sort, goal.spec_sort)),
            });
        }
    }
    unprovided_spec_at_carrier(kb, goal, carrier, fn_sym, span)
}

/// The requirement of `spec` the sort `domain`'s `requires` chain holds, where it holds one:
/// `None` where it holds none, or two that name different types.
pub(super) fn the_one_requirement_of(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    spec: Symbol,
) -> Option<SortGoal> {
    let mut found: Option<SortGoal> = None;
    for entry in requires_chain(kb, domain) {
        if !same_sort_canonical(kb, entry.required_sort, spec) {
            continue;
        }
        let goal = goal_from_requires_entry(kb, &entry)?;
        match &found {
            None => found = Some(goal),
            Some(first) if goals_equal(kb, first, &goal) => {}
            Some(_) => return None,
        }
    }
    found
}

/// WI-20261126-QG6ZR — is a defaulted call whose carrier an argument pins answered by a
/// requirement in scope ALONE: its goal open at a type the caller does not fix (a type
/// parameter of the enclosing declaration, `Sp[A = X, B = Int64]`), no provision answering that
/// goal ([`collect_provides_candidates`], the resolver's match), and a requirement in scope
/// answering it at the call's bindings ([`defaulted_call_defer_class`])? Then the requirement's
/// dictionary is the instance, whichever provider stands at the carrier the argument pins.
/// A provision that answers the open goal — a generic one, `AnyW[A0] provides Sp[A = A0, B =
/// Int64]` — keeps the call at the carrier, as before.
fn requirement_alone_answers_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    selections: &[InstanceSelection],
    self_recv_carrier: Option<GoalCarrier>,
) -> bool {
    let goal = sort_goal_from_subst(kb, subst, spec_sort, self_recv_carrier);
    if goal.bindings.iter().all(|(_, v)| type_is_ground(kb, v))
        || !requirement_of_spec_in_scope(kb, env, spec_sort)
    {
        return false;
    }
    let sigma = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    if !collect_provides_candidates(kb, &goal, Some(&sigma)).is_empty() {
        return false;
    }
    let op_short_sym = kb.intern(short_name_of(&kb.qualified_name_of(fn_sym).to_string()));
    defaulted_call_defer_class(kb, env, subst, spec_sort, fn_sym, op_short_sym, selections, true).is_some()
}

/// Is a requirement of `spec` in scope at a call — a `requires` of the enclosing declaration
/// at `spec` or at a spec that provides it, or the `requires` of the sort a rule is written
/// in? It answers what a call's bracket leaves open.
fn requirement_of_spec_in_scope(kb: &KnowledgeBase, env: &TypingEnv, spec: Symbol) -> bool {
    env.enclosing_requires()
        .iter()
        .chain(env.sub_goal_requires())
        .any(|entry| sort_provides(kb, entry.required_sort, spec))
        || env.rule_domain().is_some_and(|d| {
            transitive_required_sorts(kb, d)
                .iter()
                .any(|s| sort_provides(kb, *s, spec))
        })
}

/// WI-20260926-Y6ZCD — the carrier each of a call's arguments stands at, by parameter index
/// ([`known_call_carrier`] of its type under `subst`), `None` where the call supplies none or
/// load does not know it: what a rule body's call reads off its stamped argument types.
fn call_arg_carriers(
    kb: &mut KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_call_params: &[Option<usize>],
    pos_results: &[Result<TypeResult, TypeError>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
    subst: &Substitution,
) -> SmallVec<[Option<Symbol>; 4]> {
    (0..params.len())
        .map(|i| {
            let ty = supplied_arg_type(
                kb,
                params,
                pos_call_params,
                i,
                pos_results,
                named_args,
                named_results,
            )?;
            let ty = resolve_type_deep_value(kb, subst, &ty);
            known_call_carrier(kb, &ty)
        })
        .collect()
}

/// What a call of a defaulted spec operation runs at the instance `tree`, and whether the
/// instance's dictionary is handed to it (the `bool`): the default body (`fn_sym` itself)
/// where the instance's provider supplies nothing for it, and what it supplies where it does —
/// its own member, or its provision's binding. The SAME answer eval's dispatch through that
/// dictionary reaches, because it is the same [`resolve_op_target`], told here which
/// application the instance is for ([`tree_application`]); what the provider supplies twice is
/// refused here, as the call by name refuses it.
///
/// THE DEFAULT IS ENTERED WITH THE DICTIONARY WHEREVER EVAL, DISPATCHING THROUGH IT, ANSWERS
/// IT: the question is the one eval asks, at the application the dictionary built from `tree`
/// carries ([`resolve_op_through_tree`]). A provider supplying
/// the operation differently at the applications it provides the spec at is one whose
/// dictionary carries its application (WI-20261122-CXR5B), so its default is entered with the
/// instance, and a default body that reads it — `tag(x: T) = Tag.base(x) + 100` — reads it.
/// Asked with no application, as it was, the dispatch refused, the default was entered with
/// none, and that body loaded and died at the read (WI-20261025-MS797). Where the dictionary
/// carries no application — a binding that is no ground type — eval's dispatch refuses, and
/// the default is still entered without it.
///
/// A BINDING THE DICTIONARY DOES NOT COVER is refused: an operation of another sort whose
/// `requires` the instance carries no slot for. Eval's dispatch through the same dictionary
/// cannot fill its frame and raises (`expand_dispatching_dict`); left `None` here, the call
/// fell through and ran the default in silence. A provision's dictionary carries the
/// requirements of the member it binds, and of the member a row derived through a spec's
/// provision takes from that spec (`bound_member_requirements_of_row`), but only where the
/// provider provides the spec at one application: a layout holds one frame for a member. A
/// provider at two applications through a member that reads its sort's `requires` reaches the
/// refusal — `V provides Mid[T = Int64]` and `Mid[T = String]`, under `Mid provides Sp2[T = T]`
/// with `Mid.name` reading `Mid requires Sz[T]`
/// (`wi1109_derived_row_member_test::at_two_types_a_call_with_a_default_is_refused`); the
/// default ran there before. It is the loud form of the silent default. The provider's OWN member
/// uncovered keeps that `None`, the answer WI-1091 gave a member whose frame the instance
/// does not lay out.
/// `None` is also the answer for a tree that names no provider.
fn defaulted_call_target(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    fn_sym: Symbol,
    tree: &ResolvedRequiresNode,
    span: Option<Span>,
) -> Result<Option<(Symbol, bool)>, TypeError> {
    let Some(provider) = tree.impl_sort() else {
        return Ok(None);
    };
    let application = tree_application(kb, tree);
    let target = resolve_op_target_at(kb, provider, fn_sym, application.as_ref())
        .map_err(|refusal| refusal.type_error(kb, fn_sym, span))?;
    if target == fn_sym {
        let dictionary_answers = resolve_op_through_tree(kb, tree, fn_sym).is_some_and(|r| r.is_ok());
        return Ok(Some((fn_sym, dictionary_answers)));
    }
    if dictionary_covers_target(kb, spec_sort, provider, target) {
        return Ok(Some((target, true)));
    }
    let owner = impl_parent_of_op(kb, target).unwrap_or(target);
    if same_sort_canonical(kb, owner, provider) {
        return Ok(None);
    }
    Err(TypeError::DictionaryCannotAnswer {
        span,
        op: fn_sym,
        detail: format!(
            "`{}`, which `{}` supplies for it, reads the requirements of `{}`, and a \
             dictionary of `{}` at `{}` carries no slot for them",
            kb.qualified_name_of(target),
            kb.qualified_name_of(provider),
            kb.qualified_name_of(owner),
            kb.qualified_name_of(spec_sort),
            kb.qualified_name_of(provider),
        ),
    })
}

/// Each argument a call supplies that was typed, with the parameter it fills: `(parameter,
/// declared type, argument type)` — what the two joins of [`check_apply_iter`] read
/// ([`join_repeated_sort_params`], [`join_repeated_type_params`]).
fn supplied_arg_pairs(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_call_params: &[Option<usize>],
    pos_results: &[Result<TypeResult, TypeError>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
) -> Vec<(Symbol, Value, Value)> {
    let mut pairs: Vec<(Symbol, Value, Value)> = Vec::new();
    for (i, res) in pos_results.iter().enumerate() {
        if let (Ok(r), Some((p, pty))) = (res, pos_call_params[i].and_then(|p| params.get(p))) {
            pairs.push((*p, pty.clone(), r.ty.clone()));
        }
    }
    for (i, (arg_name, _)) in named_args.iter().enumerate() {
        if let (Ok(r), Some((p, pty))) = (&named_results[i], match_named_arg_param(kb, params, *arg_name)) {
            pairs.push((*p, pty.clone(), r.ty.clone()));
        }
    }
    pairs
}

/// WI-20261130-PNDTK — what a call opens of its CONSTRUCTED arguments: the slots a construction
/// leaves free, as variables of this call ([`open_argument_slots`]), where the construction is what
/// binds a type parameter a parameter of the callee reads a projection off. `push(nil, 5)` over
/// `push[P](c: P, v: P.Val) requires Store[C = P]` binds `P` to `Stk[T = ?t]`, and `P.Val` reads the
/// `?t` that `5` fixes.
///
/// Read by EVERY BINDER of the callee's parameters — the joins, the requirement clauses, the
/// arguments' unification and the deferred pass of a projection-bearing parameter. One of them
/// reading the argument as typed bound the variable apart from the rest: `kr3(nil, nil, cons(h: 1,
/// t: nil))` returned a bare `Stk`, `pv(box(v: 1), "a", 5)` held `V` at a placeholder, and each
/// loaded and failed at run time (MEASURED, review of this change). Every other reader reads an
/// argument as it was typed: read opened, the WI-385 validation skipped a row's mismatch at the
/// unbound variable, a requirement's `x.T` grounded to it past the S8CBV refusal, and a holder the
/// hint recorded at one type was read at another (MEASURED, review of a first version).
struct CallOpening {
    /// The positional arguments' results as the binders read them.
    pos: Vec<Result<TypeResult, TypeError>>,
    /// The named arguments', in the call's order.
    named: Vec<Result<TypeResult, TypeError>>,
    /// Each variable minted.
    minted: Vec<OpenedSlot>,
}

impl CallOpening {
    /// The opening of a call — `None` where it opens nothing. A type parameter `P` opens where
    ///
    /// - a parameter is written `P` whole, and a parameter's type reads a projection off it (`c: P`
    ///   beside `v: P.Val`): what a construction leaves free there is what the call reads;
    /// - every parameter that writes `P` other than as a projection's receiver is written `P` whole,
    ///   and given a construction ([`is_construction`]). Not below the top of a type (`b: Wrap[T =
    ///   P]` given `wrap(v: nil)`), where a bare sort may hold a value; not beside an argument the
    ///   join reads as typed (`a: X, b: X` given `nil` and a `cons[T = Int64]`): an opened argument
    ///   dropped out of the join, and `two2(nil, c, …)` was refused where it had run (MEASURED,
    ///   review of this change).
    ///
    /// Each construction at a parameter written such a `P` opens, and each at a parameter whose
    /// type reads a projection off one, for the deferred pass that binds it there.
    ///
    /// Nothing opens at an operation of a spec with providers, whose carrier binders read the
    /// receiver as typed: `Coll7.addAll(nil9, 5, [])` returned a `Stk9[T = ?_]` over a stack
    /// holding `5` (MEASURED, review of this change). Nor where an argument holds a callable, a
    /// lambda written anywhere in it — a field's included, `fb(f: lambda x -> …)` (MEASURED) — or
    /// a variable still to be inferred: the hint typed a lambda's binder at a projection it could
    /// not read, a wildcard nothing checks again once the call reads it; and a binder solved by the
    /// call's unification is reported to the walk with the call's variable in it, which outlives
    /// the call.
    #[allow(clippy::too_many_arguments)]
    fn of(
        kb: &mut KnowledgeBase,
        subst: &Substitution,
        written_params: &[(Symbol, Value)],
        pos_call_params: &[Option<usize>],
        pos_results: &[Result<TypeResult, TypeError>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        named_results: &[Result<TypeResult, TypeError>],
        callee_parent_sort: Option<Symbol>,
    ) -> Option<CallOpening> {
        if callee_parent_sort.is_some_and(|s| spec_has_any_providers(kb, s)) {
            return None;
        }
        let args: Vec<&TypeResult> = pos_results
            .iter()
            .chain(named_results)
            .map(|res| {
                res.as_ref()
                    .expect("WI-1104: every argument result is `Ok` past `collect_arg_errors`")
            })
            .collect();
        if args.iter().any(|r| {
            type_contains_callable(kb, &r.ty) || type_mentions_flex_var(kb, &r.ty) || holds_a_lambda(&r.node)
        }) {
            return None;
        }
        // The parameter each argument fills, positional then named.
        let at: Vec<Option<usize>> = (0..pos_results.len())
            .map(|i| pos_call_params.get(i).copied().flatten())
            .chain(named_args.iter().map(|(label, _)| {
                let param = match_named_arg_param(kb, written_params, *label)?;
                written_params.iter().position(|p| std::ptr::eq(p, param))
            }))
            .collect();
        let constructed: Vec<bool> = args.iter().map(|r| is_construction(kb, &r.node)).collect();
        // The type parameter each parameter is written as whole, where the call has not fixed it.
        let whole: Vec<Option<VarId>> = written_params
            .iter()
            .map(|(_, ty)| written_type_param(kb, ty).filter(|v| var_is_free(kb, subst, *v)))
            .collect();
        let given_construction = |p: usize| (0..args.len()).any(|i| at[i] == Some(p) && constructed[i]);
        let mut opened: Vec<Option<(Value, Vec<OpenedSlot>)>> = (0..args.len()).map(|_| None).collect();
        let mut open: Vec<VarId> = Vec::new();
        for v in whole.iter().flatten() {
            if open.contains(v) {
                continue;
            }
            let read = written_params
                .iter()
                .any(|(_, ty)| reads_projection_off(kb, ty, *v, written_params));
            let only_whole = written_params.iter().enumerate().all(|(p, (_, ty))| {
                !writes_type_param(kb, ty, *v) || (whole[p] == Some(*v) && given_construction(p))
            });
            if !(read && only_whole) {
                continue;
            }
            // Every argument written `P` leaves a slot free, or none opens: one that leaves none
            // (`wrap(v: 1)`, `cons(h: 1, t: nil)`) says `P` as typed, and the join reads the
            // others beside it as typed too — opened, `nil` dropped out of that join, and `same(nil,
            // wrap(v: 1), 5)` was refused as an argument mismatch rather than "no common type".
            let at_v: Vec<usize> = (0..args.len()).filter(|i| at[*i].is_some_and(|p| whole[p] == Some(*v))).collect();
            for &i in &at_v {
                opened[i] = open_argument_slots(kb, &args[i].ty);
            }
            if at_v.iter().all(|i| opened[*i].is_some()) {
                open.push(*v);
            } else {
                for &i in &at_v {
                    opened[i] = None;
                }
            }
        }
        if open.is_empty() {
            return None;
        }
        // A construction at a parameter that reads a projection off an opened `P`, for the
        // deferred pass that binds it there.
        for (i, r) in args.iter().enumerate() {
            let reads = constructed[i]
                && opened[i].is_none()
                && at[i].is_some_and(|p| {
                    open.iter()
                        .any(|v| reads_projection_off(kb, &written_params[p].1, *v, written_params))
                });
            if reads {
                opened[i] = open_argument_slots(kb, &r.ty);
            }
        }
        // The results the binders read, cloned only now that something opened.
        let mut minted: Vec<OpenedSlot> = Vec::new();
        let mut bound: Vec<Result<TypeResult, TypeError>> = Vec::with_capacity(args.len());
        for (r, opened) in args.iter().zip(opened) {
            bound.push(Ok(match opened {
                Some((ty, slots)) => {
                    minted.extend(slots);
                    TypeResult { ty, ..(*r).clone() }
                }
                None => (*r).clone(),
            }));
        }
        let named = bound.split_off(pos_results.len());
        Some(CallOpening { pos: bound, named, minted })
    }

    /// The variables this call minted — a `requires` clause's member may be bound to one
    /// ([`bind_op_type_params_from_op_requires`]).
    fn minted_vars(&self) -> Vec<VarId> {
        self.minted.iter().map(|m| m.vid).collect()
    }

    /// Each class of the variables minted that the arguments left unbound, closed back to what the
    /// construction said there; `true` where it closed one. Asked once every binder of the
    /// arguments has run, before a projection is read again and the return is read: what leaves
    /// the call is then what the parent read. Left open, `let c = Cell.new(List.reverse([]))` took
    /// a list of `Int64` and was read as a list of `String` at run time (MEASURED, review of a
    /// first version).
    ///
    /// - A class holding a placeholder the construction WROTE closes to it — the first such the
    ///   call minted, whichever variable came first: the parent bound to it what met the
    ///   placeholder, the callee's own parameter included (`[]` at `xs: List[T = X]` is `X = ?T`).
    ///   Taken from the first variable, the class closed to `nil`'s `?_` or to `[]`'s `?T` by the
    ///   order of the arguments, and the verdict with it (MEASURED, review of this change).
    /// - A class of unwritten slots alone closes to the anonymous `?_` where no variable of the
    ///   callee's reaches it ([`callee_variables`]). One that does is the callee's: the parent bound
    ///   nothing there, and the binders after the arguments — the expected type, a default, a
    ///   sibling's placement — fix it, or WI-270 refuses it as unconstrained. Closed, each read it
    ///   as fixed at the placeholder: a requirement on it was refused "no impl provides", and a
    ///   crash (`DeferToRequirement`) and an unsound load went past WI-270 (MEASURED, review of this
    ///   change).
    fn close_unfixed(&self, kb: &mut KnowledgeBase, subst: &mut Substitution, callee: &[VarId]) -> bool {
        let end = |kb: &KnowledgeBase, subst: &Substitution, v: VarId| {
            resolved_var(kb, &walk_view(kb, subst, &Value::Var(Var::Global(v))))
        };
        let reached: Vec<VarId> = callee
            .iter()
            .filter(|v| !self.minted.iter().any(|m| m.vid == **v))
            .filter_map(|v| end(kb, subst, *v))
            .collect();
        // Each class once, by the variable it ends at: what it closes to, and whether a placeholder
        // the construction wrote said so.
        let mut classes: Vec<(VarId, &Value, bool)> = Vec::new();
        for m in &self.minted {
            let Some(e) = end(kb, subst, m.vid) else {
                continue;
            };
            match classes.iter_mut().find(|(x, _, _)| *x == e) {
                Some(class) if !class.2 && m.written => *class = (e, &m.closes_to, true),
                Some(_) => {}
                None => classes.push((e, &m.closes_to, m.written)),
            }
        }
        let mut closed = false;
        for (e, to, written) in classes {
            if !written && reached.contains(&e) {
                continue;
            }
            subst.bind_value(kb, e, to.clone());
            closed = true;
        }
        closed
    }
}

/// The callee's own variables at this call ([`CallOpening::close_unfixed`]): its type parameters,
/// its sort's — each by the canonical variable a reference to it walks to — and every variable its
/// signature holds as the call expanded it (`d: Stk` is `Stk[T = ?d]`).
fn callee_variables(kb: &KnowledgeBase, op: &OperationInfoFull, callee_parent_sort: Option<Symbol>) -> Vec<VarId> {
    let mut out: Vec<VarId> = op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(vid) => Some(*vid),
            _ => None,
        })
        .collect();
    if let Some(sort) = callee_parent_sort {
        out.extend(
            sort_type_params_as_pairs(kb, sort)
                .iter()
                .filter_map(|(q, _)| type_param_global_var(kb, *q)),
        );
    }
    for ty in op.params.iter().map(|(_, t)| t).chain(std::iter::once(&op.return_type)).chain(&op.effects) {
        out.extend(kb.collect_vars(ty));
    }
    out
}

/// The type parameter `ty` is written as WHOLE — an operation's, its variable; a sort's, its name,
/// by the canonical variable it walks to — or `None`.
fn written_type_param(kb: &KnowledgeBase, ty: &Value) -> Option<VarId> {
    if let Some(v) = resolved_var(kb, ty) {
        return Some(v);
    }
    let sym = view_ref_symbol(kb, ty)?;
    is_sort_param_symbol(kb, sym).then(|| type_param_global_var(kb, sym)).flatten()
}

/// Is `v` unbound under `subst` — a bracket wrote nothing for it?
fn var_is_free(kb: &KnowledgeBase, subst: &Substitution, v: VarId) -> bool {
    resolved_var(kb, &walk_view(kb, subst, &Value::Var(Var::Global(v)))) == Some(v)
}

/// Does `ty` read a projection off the type parameter `v` — written `P.Val`, or as the value path
/// `c.Val` off a parameter of the callee's (`params`) written `P` whole: kernel-language §8.7 reads
/// `x.Key` off `x: P` as `P.Key`, "the two spellings are one type", and a call opened at one
/// spelling and not the other refused `push2[P](c: P, v: c.Val)`'s `push2(nil, 5)` where
/// `push(nil, 5)` ran.
fn reads_projection_off(kb: &KnowledgeBase, ty: &Value, v: VarId, params: &[(Symbol, Value)]) -> bool {
    type_any_part(kb, ty, &|te| match te {
        TypeExtractor::RigidTypeProjection { sort, subject, .. } => {
            Some(projection_receiver(kb, *sort, subject) == Some(v))
        }
        TypeExtractor::ExprCarried { value, .. } => {
            let receiver = receiver_path_segs(kb, value).filter(|segs| segs.len() == 1).and_then(|segs| {
                params
                    .iter()
                    .find(|(name, _)| kb.local_name_of(*name) == kb.local_name_of(segs[0]))
            });
            Some(receiver.and_then(|(_, declared)| written_type_param(kb, declared)) == Some(v))
        }
        _ => None,
    })
}

/// The type parameter a rigid projection `P.Val` is read off: an operation's by its bracket
/// ([`declared_type_param_var`](crate::kb::op_info::declared_type_param_var), the variable the call
/// binds), a sort's by its canonical variable — as [`UnreadProjection`] reads its carrier.
fn projection_receiver(kb: &KnowledgeBase, sort: Symbol, subject: &Value) -> Option<VarId> {
    let subj = view_ref_symbol(kb, subject)?;
    if kb.has_kind(sort, crate::intern::SymbolKind::Operation) {
        match crate::kb::op_info::declared_type_param_var(kb, sort, kb.local_name_of(subj))? {
            Var::Global(v) => Some(v),
            _ => None,
        }
    } else {
        type_param_global_var(kb, subj)
    }
}

/// Does `ty` write the type parameter `v` other than as a projection's receiver — whole, or in a
/// slot (`Wrap[T = P]`), or applied?
fn writes_type_param(kb: &KnowledgeBase, ty: &Value, v: VarId) -> bool {
    let names = |s: Symbol| is_sort_param_symbol(kb, s) && type_param_global_var(kb, s) == Some(v);
    type_any_part(kb, ty, &|te| match te {
        TypeExtractor::RigidTypeProjection { .. } | TypeExtractor::ExprCarried { .. } => Some(false),
        TypeExtractor::FlexVar { id, .. } => Some(*id == v.raw()),
        TypeExtractor::SortRef(s) => Some(names(*s)),
        TypeExtractor::Parameterized { base, .. } if names(*base) => Some(true),
        _ => None,
    })
}

/// Does `occ` hold a lambda anywhere — the argument itself, or a field of a construction in it
/// ([`CallOpening`])?
fn holds_a_lambda(occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else {
            continue;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            return true;
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}

/// Is `occ` a CONSTRUCTION — a constructor applied or named, a literal — of such parts alone? The
/// value's type then says of a slot the construction leaves free only that it is of every instance
/// there ([`CallOpening`]).
fn is_construction(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else {
            return false;
        };
        let built = match expr {
            Expr::Apply { functor, .. } => kb.is_constructor_symbol(*functor),
            Expr::Constructor { .. }
            | Expr::ListLit(_)
            | Expr::SetLit(_)
            | Expr::TupleLit { .. }
            | Expr::Const(_) => true,
            Expr::VarRef { name } | Expr::Ref(name) | Expr::Ident(name) => {
                kb.is_constructor_symbol(*name)
            }
            _ => false,
        };
        if !built {
            return false;
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    true
}

/// [`check_apply_iter`]'s second check of its arguments. [`validate_arg_against_param`] checks
/// no argument whose parameter type is open when it runs, and the arguments do not fix every
/// one: `idW[Y](x: Wide[W = Y])` given a sort whose `requires` clauses give it `Wide[W =
/// Int64]` and `Wide[W = String]` leaves `Y` to the expected result. So once the call's
/// inference is done — the expected result, the clauses, the defaults — each argument of
/// `pairs` (`(parameter, declared type, argument type)`) whose parameter type was open under
/// `checked`, the σ the first check read, and reads otherwise under `subst` is checked at what
/// it reads now; the refusals. A wrap is what the first check decided for the parameters of
/// `wrapped`, whose argument the call's node holds wrapped, and a refusal for any other: its node
/// is built without one.
fn recheck_arguments_left_open(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    checked: &Substitution,
    fn_sym: Symbol,
    pairs: Vec<(Symbol, Value, Value)>,
    wrapped: &[Symbol],
    span: Option<Span>,
) -> Vec<TypeError> {
    let mut errors = Vec::new();
    for (param, declared, actual) in pairs {
        let was = walk_view(kb, checked, &declared);
        if resolved_type_is_determined(kb, &was) {
            continue;
        }
        let was = walk_type_deep_value(kb, checked, &was);
        if resolved_type_is_determined(kb, &was) {
            continue;
        }
        let now = walk_type_deep_value(kb, subst, &declared);
        if views_structurally_equal(kb, &was, &now) {
            continue;
        }
        let context = TypeErrorContext::OperationArgument {
            op_name: fn_sym,
            param,
        };
        match validate_arg_against_param(kb, subst, &actual, &declared, span, context.clone(), None) {
            ArgValidation::Ok => {}
            ArgValidation::Fail(err) => errors.push(err),
            ArgValidation::WrapSome { .. } if wrapped.contains(&param) => {}
            ArgValidation::WrapSome { declared } => {
                let actual = walk_type_deep_value(kb, subst, &actual);
                errors.push(conformance_error(kb, declared, actual, span, context, None));
            }
        }
    }
    errors
}

/// [`check_apply_iter`]'s argument unification: `arg` against `param`. A parameter typed by the
/// callee's OWN sort parameter (`mk(x: B)` inside `sort Pair`) of a call with no receiver
/// (`receiverless_sort`), given an argument whose type is still an open variable (a `lambda (o)
/// -> Pair.mk(o)` binder), takes that variable as its value rather than the reverse: bound the other way, the caller's variable named the callee's
/// canonical parameter, nothing named the caller's, and the call's type kept `A = B` unrelated
/// to `o` — `Pair[A = ?_, B = Int64]` on every build. A field read off it then took the leftover
/// at any type, and `String.length(g(7))` over `g = lambda (o) -> Pair.mk(o).l` loaded and failed
/// at run time once the field read stopped reading `B` as the result's own `Int64` (MEASURED:
/// review 9).
fn unify_arg_with_param(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    arg: &Value,
    param: &Value,
    receiverless_sort: Option<Symbol>,
) -> bool {
    let own_param = receiverless_sort.is_some_and(|sort| {
        let mut named = false;
        map_type_bottom_up(kb, param, &mut |kb, node| {
            named = named || {
                typaram_occurrence_sym(kb, node)
                    .is_some_and(|s| type_param_vid_in_sort(kb, sort, s).is_some())
            };
            None
        });
        named
    });
    let open_arg = own_param && {
        let arg = resolve_type_deep_value(kb, subst, arg);
        type_mentions_flex_var(kb, &arg)
    };
    if open_arg {
        unify_types(kb, subst, param, arg)
    } else {
        unify_types(kb, subst, arg, param)
    }
}

/// The argument loops' question after an argument's unify: `Err` naming the argument at
/// `param` where the unify failed because a binding would hold its own variable
/// ([`no_finite_type_since`]); every other outcome is the validation's to judge.
#[track_caller]
fn refuse_no_finite_type(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    unified: bool,
    refused_from: usize,
    op_name: Symbol,
    param: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    if unified {
        return Ok(());
    }
    let context = TypeErrorContext::OperationArgument { op_name, param };
    match no_finite_type_since(kb, subst, refused_from, context, span) {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

/// Is a call of spec operation `fn_sym` judged where it is typed, a provision that does not
/// answer it refused here, and not by the rule-body requirement check? An operation body's call
/// and a constant value's are; so is a rule body's call of a member with no argument at the
/// spec's carrier (`Z.zz()`, `Err2.reify(body)`), whose instance only its bracket or the type
/// expected of its result names. That check reads the carrier off the call's arguments, and
/// such a call has none for it to read ([`check_one_spec_op_requirement`]).
fn judged_at_the_call(kb: &KnowledgeBase, env: &TypingEnv, fn_sym: Symbol, spec_sort: Symbol) -> bool {
    env.in_evaluated_body()
        || (env.in_rule_body() && !op_has_spec_carrier_param(kb, fn_sym, spec_sort))
}

/// The refusal of `=` (`eq`, of `spec`) at the tuple type `tuple` where a component's type gives
/// it nothing to compare by: one stated in full that provides no `PartialEq`, as a sort or a
/// former is refused at a call of it, a tuple component asked again. `None` where every
/// component's type provides it or leaves a part open, which the components' own reading meets.
fn tuple_component_without_equality(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    tuple: &Value,
    op: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    for (_, component) in schema_fields(kb, tuple)? {
        if matches!(type_head(kb, &component), TypeHead::NamedTuple) {
            if let Some(refusal) = tuple_component_without_equality(kb, spec, &component, op, span) {
                return Some(refusal);
            }
            continue;
        }
        if !type_is_fixed(kb, &component)
            || matches!(resolve_spec_at(kb, spec, &component), Some(ResolutionResult::Resolved(_)))
        {
            continue;
        }
        let goal = spec_goal_at(kb, spec, &component)?;
        return match sort_functor_of_view(kb, &component) {
            Some(carrier) => unprovided_spec_at_carrier(kb, &goal, carrier, op, span),
            None => unprovided_spec_at_former(kb, &goal, op, span),
        };
    }
    None
}

/// WI-20261204-41GH9 (078 §3) — `ret`, a call's result typed at the provider `tree` chose,
/// with each of the provider's named slots `ret` leaves out bound to the provider the
/// resolution filled it with ([`synth`]'s `fill_silent_slots`): the slot's entry in the
/// dictionary's provider half, after the spec's own `spec_len` entries. `None` where `ret` is
/// not the provider's type, writes every slot, or a slot was answered from the caller's scope.
pub(super) fn provider_type_with_filled_slots(
    kb: &mut KnowledgeBase,
    ret: &Value,
    spec: Symbol,
    tree: &ResolvedRequiresNode,
) -> Option<Value> {
    let ResolvedRequiresNode::Conditional {
        impl_sort,
        sub_resolutions,
        ..
    } = tree
    else {
        return None;
    };
    let provider = *impl_sort;
    if same_sort_canonical(kb, provider, spec) {
        return None;
    }
    let slots = kb.named_requirement_slots(provider).to_vec();
    if slots.is_empty() {
        return None;
    }
    let (base, mut args) = match parametric_view_parts(kb, ret) {
        Some((base, args)) => (base, args),
        None => (sort_functor_of_view(kb, ret)?, SmallVec::new()),
    };
    if !same_sort_canonical(kb, base, provider) {
        return None;
    }
    let spec_len = direct_requires_chain_rc(kb, spec).len();
    let mut added = false;
    for slot in slots {
        // Written, or bound to a variable nothing has said anything about (a member's result
        // read at a call its arguments do not fix): only the second is the silence filled.
        let at = args.iter().position(|(k, _)| same_label(kb, *k, slot.binder));
        if at.is_some_and(|i| !matches!(args[i].1.head(kb), ViewHead::Var(_))) {
            continue;
        }
        let Some(filled) = sub_resolutions.get(spec_len + slot.slot).and_then(|n| n.impl_sort()) else {
            continue;
        };
        let filled = Value::term(kb.make_sort_ref(filled));
        match at {
            Some(i) => args[i].1 = filled,
            None => args.push((slot.binder, filled)),
        }
        added = true;
    }
    if !added {
        return None;
    }
    // In the order the sort declares its parameters, which a type application holds.
    let order = kb.type_params_of_sort(provider);
    let at = |kb: &KnowledgeBase, k: Symbol| {
        let name = short_name_of(kb.local_name_of(k));
        order.iter().position(|p| p == name).unwrap_or(usize::MAX)
    };
    let mut keyed: Vec<(usize, (Symbol, Value))> = args.into_iter().map(|a| (at(kb, a.0), a)).collect();
    keyed.sort_by_key(|(i, _)| *i);
    Some(kb.fn_value(base, Vec::new(), keyed.into_iter().map(|(_, a)| a).collect()))
}

/// The refusal of a rule body's call of a member with no argument at the spec's carrier, at an
/// instance nothing fixes (no bracket, no type the clause expects of its result), where the
/// clause supplies none: no guard of the spec at the call's own binding, and no `requires` of
/// the sort the rule is written in. No caller can pass the requirement, and nothing reads it
/// from a value when the call runs (proposal 073 §6.2), so it is refused as an operation body's
/// call is: `rule r(?t) :- ?t <=> Z.zz()` names `Z.T`, and so does `?t <=> Z.zz()` at a `?t: B`
/// beside a guard `Z[A]`, which holds `A`'s instance. `None` for any other call, and for a
/// callee the host implements, which serves every carrier.
fn open_result_only_call(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    held: &[HeldSpecView],
    sigma: &SigmaCtx,
    class: &CallClass,
) -> Option<TypeError> {
    let CallClass::UnresolvedSpecOp {
        spec_op_sym,
        spec_sort_sym,
        abstract_params,
        span,
        ..
    } = class
    else {
        return None;
    };
    let (op, spec) = (*spec_op_sym, *spec_sort_sym);
    if env.in_evaluated_body()
        || !judged_at_the_call(kb, env, op, spec)
        || kb.is_builtin(op)
        || host_implements(kb, op)
    {
        return None;
    }
    (!clause_holds_the_spec(kb, env, held, sigma, spec, abstract_params)).then(|| {
        TypeError::MissingRequiresForSpecOp {
            span: *span,
            spec_op_sym: op,
            spec_sort_sym: spec,
            abstract_params: abstract_params.clone(),
            site: RequiresSite::Clause,
        }
    })
}

/// Does the clause typed in `env` hold the requirement of `spec` a call leaving
/// `abstract_params` open reads: a guard of the spec at the call's own binding (`held`), or a
/// `requires` of the sort the rule is written in ([`rule_sort_requires`])?
fn clause_holds_the_spec(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    held: &[HeldSpecView],
    sigma: &SigmaCtx,
    spec: Symbol,
    abstract_params: &[Symbol],
) -> bool {
    // Each parameter the call leaves abstract is where the guard is: the two meet in one σ class.
    // One the call's typing ties to nothing (a result column, which the argument check does not
    // bind at an open type) says nothing of which guard it is at, and any guard of the spec
    // answers it, as before.
    let at_the_guard = |h: &HeldSpecView| {
        let map = held_view_subst_map(kb, h.spec_sort, &h.view);
        abstract_params.iter().all(|p| {
            let own = type_param_global_var(kb, *p);
            let call = own.and_then(|v| sigma_class_terminal(kb, sigma, &Value::Var(Var::Global(v))));
            let untied = call.is_none() || call.map(|(v, _)| v) == own;
            untied || call == map.get(p).and_then(|g| sigma_class_terminal(kb, sigma, g))
        })
    };
    held.iter().any(|h| same_sort_canonical(kb, h.spec_sort, spec) && at_the_guard(h))
        || rule_sort_requires(kb, env, spec)
}

/// Is the rule typed in `env` written in `spec`, or in a sort whose `requires` reach it — so that
/// its citation fixes the instance a call of `spec` in it is at?
fn rule_sort_requires(kb: &KnowledgeBase, env: &TypingEnv, spec: Symbol) -> bool {
    env.rule_domain().is_some_and(|d| {
        same_sort_canonical(kb, d, spec)
            || transitive_required_sorts(kb, d)
                .iter()
                .any(|s| same_sort_canonical(kb, *s, spec))
    })
}

/// The refusal of a rule body's call of a defaulted member that names no carrier — no argument at
/// the spec's carrier, nothing of it in its result (`Desc.dflt()` over `dflt() -> Int64`) — of a
/// spec whose call owes an instance ([`defaulted_member_owes_an_instance`]), where the clause
/// supplies none: no guard of the spec and no `requires` of the sort the rule is written in. Its
/// body is the spec's own (no provider overrides a static operation with a body,
/// [`is_static_with_a_body`]), but a sibling it calls, or a `requires` of the spec it reads, is
/// the instance's, as an operation body's call is refused for in these words. A static operation
/// that owes no instance does not reach here ([`static_call_owes_no_instance`]). `None` for any
/// other call.
fn open_defaulted_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    held: &[HeldSpecView],
    fn_sym: Symbol,
    spec: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    if env.in_evaluated_body()
        || !env.in_rule_body()
        || !signature_names_no_carrier(kb, fn_sym, spec)
        || kb.type_params_of_sort(spec).is_empty()
        || !defaulted_member_owes_an_instance(kb, spec)
        || host_implements(kb, fn_sym)
    {
        return None;
    }
    if held.iter().any(|h| same_sort_canonical(kb, h.spec_sort, spec)) || rule_sort_requires(kb, env, spec) {
        return None;
    }
    let spec_qn = kb.qualified_name_of(spec).to_string();
    let abstract_params: SmallVec<[Symbol; 2]> = kb
        .type_params_of_sort(spec)
        .iter()
        .filter_map(|short| kb.try_resolve_symbol(&format!("{spec_qn}.{short}")))
        .collect();
    Some(TypeError::MissingRequiresForSpecOp {
        span,
        spec_op_sym: fn_sym,
        spec_sort_sym: spec,
        abstract_params,
        site: RequiresSite::Clause,
    })
}

/// A projection-free return re-keyed to the caller in ONE substitution per position: an arrow's
/// effect row through `rows` where there is one (the variables and the field paths' heads, which
/// an effect names — `returned_rows` at the call), every other position through `vars` (a head
/// would lose the path, [`ArgPlaces::heads`]). Each position is substituted once, so the two maps
/// cannot compose: in two passes a self-recursive call's row was renamed twice, its caller's
/// variables being the callee's own parameters — `rec(q, h.c, h, n - 1)` inside `rec(p, q, h, n)`
/// read `Modify[p]` as `Modify[q]` and then that `q` as `h`, admitting a callback that writes `q`
/// where `{Modify[p], Modify[h]}` was declared (MEASURED: review 9's /simplify).
fn rekeyed_return(
    kb: &mut KnowledgeBase,
    ty: &Value,
    vars: &HashMap<Symbol, Symbol>,
    rows: Option<&HashMap<Symbol, Symbol>>,
) -> Value {
    let Some(rows) = rows else {
        return if vars.is_empty() {
            ty.clone()
        } else {
            substitute_ref_syms_value(kb, ty, vars)
        };
    };
    let changed = |kb: &mut KnowledgeBase, v: &Value, map: &HashMap<Symbol, Symbol>| {
        let r = substitute_ref_syms_value(kb, v, map);
        (!views_structurally_equal(kb, &r, v)).then_some(r)
    };
    // The walk reaches every position but an arrow's row and an effect-row binding, which it
    // hands over untouched with the form holding them: those two are substituted at that form,
    // every other position where the walk meets it as a leaf.
    map_type_bottom_up(kb, ty, &mut |kb, node| {
        let (sp, owner) = site_of(node);
        match extract_type(kb, node) {
            TypeExtractor::Arrow {
                param,
                result,
                effects,
                binders,
            } => {
                let e = changed(kb, &effects, rows)?;
                Some(arrow_value(kb, &param, &result, &e, binders, sp, owner))
            }
            TypeExtractor::Parameterized { base, bindings }
                if !is_sort_view_functor(kb, base) && kb.effect_ctor(base).is_none() =>
            {
                let mut any = false;
                let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(bindings.len());
                for (k, v) in bindings {
                    let rekeyed = if sort_param_sym_is_effect_row(kb, base, k) {
                        changed(kb, &v, vars)
                    } else {
                        None
                    };
                    any |= rekeyed.is_some();
                    out.push((k, rekeyed.unwrap_or(v)));
                }
                any.then(|| {
                    let base_ref = kb.make_sort_ref(base);
                    parameterized_value(kb, base_ref, &out, sp, owner)
                })
            }
            TypeExtractor::NamedTuple(_) => None,
            _ => changed(kb, node, vars),
        }
    })
    .unwrap_or_else(|| ty.clone())
}


/// The member of the sort with abstract values `through` that a call of `spec_op` answered
/// by `through`'s instance at the carrier is a call of (`Mid.get` for `Top.get` over `Mid
/// provides Top[C = Self]`) — what the call's refusal there names, since its bracket selects a
/// provider of `through` where `spec_op`'s cannot.
fn member_called_through(kb: &KnowledgeBase, through: Symbol, spec_op: Symbol) -> Option<Symbol> {
    resolve_op_target_at(kb, through, spec_op, None)
        .ok()
        .filter(|member| *member != spec_op)
}

/// Proposal 073 §2, §3 — is a call of `spec_op` on a value of the abstract sort
/// `abstract_sort` a call on the instance, the member its dictionary names: the sort writes
/// the operation or declares it again, or no body answers it but the carrier's (`Sp.size` on
/// a `Mid` that provides `Sp`). A spec's own default the sort does not write
/// (`FiniteCollection.foldLeft` on a `FiniteStream`) is not: it runs at the abstract sort as
/// the sort's provision of the spec gives it, through the call's dispatch, never the
/// carrier's own member, and its calls on the value run the instance's. A member the sort
/// cannot name (two suppliers) is the dispatch's to refuse, at load.
///
/// `Some` with that member, which the call's class carries (`CallClass::OnInstance`'s
/// `member`): it is chosen here, where the call is typed, and the instance's dictionary is read
/// for it when the call runs (WI-20261216-P0R3N).
pub(crate) fn instance_member(kb: &KnowledgeBase, abstract_sort: Symbol, spec_op: Symbol) -> Option<Symbol> {
    let member = resolve_op_target_at(kb, abstract_sort, spec_op, None).ok()?;
    (impl_parent_sort_of_op(kb, member).is_some_and(|owner| same_sort_canonical(kb, owner, abstract_sort))
        || kb.op_body_node(member).is_none())
    .then_some(member)
}

/// Proposal 073 §1 — the provision answering `spec_sort` at the call, asked of the goal the
/// call states with what it leaves open read as open: a carrier written as its bare sort
/// (`PBag.empty()`'s result) at its open slots, which a provision written at `PBag[T]`
/// answers, and a parameter the call does not bind (`Element`) a variable the provision
/// binds. The dispatch's own goal leaves such a parameter out, and a goal missing a binding
/// matches no provision (`candidates_at`).
#[allow(clippy::too_many_arguments)]
fn resolve_at_open_goal(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    op_short_sym: Symbol,
    carrier: Option<GoalCarrier>,
    selections: &[InstanceSelection],
    sigma: &SigmaCtx,
) -> (DispatchOutcome, Option<ResolvedRequiresNode>) {
    let mut goal = sort_goal_from_subst(kb, subst, spec_sort, carrier);
    for (_, v) in goal.bindings.iter_mut() {
        if let Some(open) = expand_sort_application(kb, v) {
            *v = open;
        }
    }
    open_unwritten_params(kb, spec_sort, &mut goal.bindings);
    let pin = pinned_selection_for(kb, selections, spec_sort);
    resolve_at_goal(
        kb,
        &goal,
        op_short_sym,
        env.enclosing_requires(),
        Some(sigma),
        pin,
        env.sub_goal_requires(),
    )
}


/// Does a call `fn_sym` of `spec_sort` with no carrier argument (`zero() -> T`) read the one
/// instance of `spec_sort` a rule clause holds (WI-20261117-V0RPW)? In a rule body whose calls
/// are woven through what the clause holds, where it holds exactly one such instance, and over
/// exactly one type variable — so the instance is at the one type every value of the clause's
/// comparisons can be of. With two (`rule r[A, B](?a: A, ?b: B) :- Additive[T = A], …,
/// neq(?b, zero)`), a rule's type variables still unify while its body is typed, and `zero`
/// would read `A`'s instance compared with a `B`: the call is decided as before, and refused.
fn held_instance_reads_carrierless_call(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    held_views: &[HeldSpecView],
    fn_sym: Symbol,
    spec_sort: Symbol,
) -> bool {
    if !env.in_rule_body() || !env.rule_reads_woven() || op_has_spec_carrier_param(kb, fn_sym, spec_sort) {
        return false;
    }
    let vars: HashSet<VarId> = env.rule_type_vars().iter().copied().collect();
    let spec = kb.canonical_sort_sym(spec_sort);
    vars.len() == 1
        && held_views
            .iter()
            .filter(|h| kb.canonical_sort_sym(h.spec_sort) == spec)
            .count()
            == 1
}

/// Proposal 074 stage 8 part 2 — the refusal of a sibling call at another instance
/// ([`sibling_at_another_instance`]): the parameters it fixes elsewhere, and what answers it.
fn sibling_at_another_instance_refusal(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    spec_sort: Symbol,
    elsewhere: &[(Symbol, Value)],
    span: Option<Span>,
) -> TypeError {
    let spec = short_name_of(kb.qualified_name_of(spec_sort)).to_string();
    let at = elsewhere
        .iter()
        .map(|(p, v)| format!("{} = {}", short_name_of(kb.local_name_of(*p)), type_display_name_value(kb, v)))
        .collect::<Vec<_>>()
        .join(", ");
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationTypeParams { op_name: fn_sym },
        expected: format!(
            "a call of `{spec}`'s own operation at the instance this body runs at, whose \
             provider answers it"
        ),
        actual: format!(
            "`{}` at `{spec}[{at}]`, another instance: this body is handed the provider of \
             its own instance alone, and nothing hands one at that — require `{spec}` at it, or \
             call where a provider at it is known",
            short_name_of(kb.qualified_name_of(fn_sym)),
        ),
    }
}

/// WI-20261124-H31PJ — the refusal of a call whose types are no application of an operation's
/// higher-kinded parameter: `let p: Pair[Int64, Int64] = lift(7)` over `lift[F[T]](x: Int64) ->
/// F[Int64]` — a constructor at `F` leaves `T` open by name, and `Pair` declares none. Read where
/// the result is an application of it at an expected type, and where a parameter is one at its
/// argument's (`size(m: Pair.pair(fst: 1, snd: 2))` over `size[F[T]](m: F[Int64])`). `None` where
/// `open` is no higher-kinded parameter or every such place has its constructor
/// ([`constructor_by_name`]). MEASURED before (by name, with this absent): refused "expected a
/// type for 'F', got unconstrained", naming neither the type nor what it lacks. Under proposal
/// 074's H4 such a type fitted two constructors by order, and the call was refused naming both.
#[allow(clippy::too_many_arguments)]
fn no_constructor_the_call_fits(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    open: (Symbol, Var),
    expected: Option<&Value>,
    args: &[(Value, Value)],
    fn_sym: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    let Var::Global(vid) = open.1 else {
        return None;
    };
    let carrier = kb.type_param_of_canonical_var(vid).filter(|p| is_higher_kinded_param(kb, *p))?;
    let at_result = expected.map(|e| (op.return_type.clone(), e.clone()));
    for (declared, actual) in at_result.iter().chain(args) {
        if !matches!(extract_type(kb, declared), TypeExtractor::Parameterized { base, .. } if base == carrier) {
            continue;
        }
        let actual = walk_type_deep_value(kb, subst, actual);
        let Some((other, other_bindings)) = sort_application_parts(kb, &actual) else {
            continue;
        };
        if genuine_concrete_sort(kb, other).is_none()
            || constructor_by_name(kb, carrier, other, &other_bindings).is_some()
        {
            continue;
        }
        let kind = param_kind(kb, carrier)?;
        let name = short_name_of(kb.local_name_of(carrier)).to_string();
        let slots: Vec<String> = kb
            .type_param_syms_of(carrier)
            .iter()
            .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
            .collect();
        let declared_by: Vec<String> = kb
            .type_param_syms_of(other)
            .iter()
            .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
            .collect();
        let lacking: Vec<String> = slots
            .iter()
            .filter(|s| !declared_by.contains(s))
            .map(|s| format!("`{s}`"))
            .collect();
        let other_short = short_name_of(kb.qualified_name_of(other)).to_string();
        let why = if lacking.is_empty() {
            format!(
                "it leaves another of `{other_short}`'s parameters unwritten, which no constructor at `{name}` writes"
            )
        } else {
            format!("`{other_short}` declares no parameter named {}", lacking.join(", "))
        };
        return Some(TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationTypeParams { op_name: fn_sym },
            expected: format!("an application of `{name}`, which takes {}", kind.takes(kb, carrier)),
            actual: format!("`{}`, no application of `{name}[{}]`: {why}", type_display_name_value(kb, &actual), slots.join(", ")),
        });
    }
    None
}
