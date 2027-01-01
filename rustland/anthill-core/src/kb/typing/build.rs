//! The iterative typer's BUILD half: `build_type` combines a node's child results into
//! its type; plus apply-site classification (`classify_pin_or_apply_within`).

use super::*;

/// The calls in tail position of a join's arms that wait for their slot ([`HeldCall`]), said by
/// the join's type.
fn say_held_arms(
    kb: &mut KnowledgeBase,
    solving: &mut WalkSolutions,
    arms: &[(Value, Option<Span>, Option<Rc<NodeOccurrence>>)],
    joined: &Value,
) -> Result<(), TypeError> {
    let arms: Vec<(Rc<NodeOccurrence>, Vec<Value>)> = arms
        .iter()
        .filter_map(|(_, _, node)| node.as_ref())
        .map(|node| (Rc::clone(node), vec![joined.clone()]))
        .collect();
    say_held_in_tails(kb, solving, &arms)
}

/// The receiver of a dot as the text writes it, for a refusal to name: `?a`, `?p.position`.
fn written_receiver(kb: &KnowledgeBase, receiver: &Rc<NodeOccurrence>) -> String {
    match (kb.source_text(receiver.span), receiver.as_expr()) {
        (Some(text), _) => text.split_whitespace().collect::<Vec<_>>().join(" "),
        (None, Some(Expr::Var(Var::Global(v)))) => format!("?{}", kb.local_name_of(v.name())),
        (None, _) => "the receiver".to_owned(),
    }
}

/// Assemble a Let / Match / Lambda result from its child results.
pub(super) fn build_type(
    kb: &mut KnowledgeBase,
    frame: TypeBuildFrame,
    simp_enabled: bool,
    simp_rids: &[RuleId],
    work: &mut Vec<TypeWorkOp>,
    results: &mut Vec<Result<TypeResult, TypeError>>,
    // WI-20260904-50B2K part (c): this walk's inference state — see [`WalkSolutions`].
    // Written by the `Apply` arm, read by `LambdaBody` and by the discharge at the work
    // loop's exit.
    solving: &mut WalkSolutions,
) {
    match frame {
        TypeBuildFrame::Stamp => {
            // The node's freshly-produced result is on top of `results`
            // (this frame sits just under its Visit). Peek — don't
            // consume — and record the inferred type onto the result's
            // (possibly-rewritten) node. Ill-typed nodes (`Err`) are
            // left unstamped (`inferred_type` stays `None`).
            if let Some(Ok(r)) = results.last() {
                // WI-342: `inferred_type` is carrier-agnostic — stamp the `ty`
                // directly (a `Value::Node` denoted-bearing type is preserved,
                // not re-grounded). `min_sort` widens it via `sort_functor_of_view`.
                r.node.set_inferred_type(r.ty.clone());
            }
        }
        // Proposal 055 §2 — drain a classified nominal type value. The node is already
        // known to be a type value, so there is nothing left to decide here; what this
        // frame does is VALIDATE its arguments. It is the ONE place a type value is typed:
        // the expectation-gated twin the `Apply` frame had (WI-707) is gone with the hint
        // that fed it (WI-20260824-JM6ZW).
        TypeBuildFrame::TypeValue {
            occ,
            head,
            pos_args,
            named_args,
            env,
        } => {
            let total = pos_args.len() + named_args.len();
            // WI-20260919-N31XX (proposal 065 §1) — THE LOWERING: a BARE read of a rigid
            // in value position IS a slot dispatch, and this is the leaf that changes.
            //
            // `B` becomes `TypeValue[T = B].type_value()`, classified
            // `DeferToRequirement` against the slot the enclosing frame already carries
            // for `requires TypeValue[T = B]`. Nothing else needs a new surface: a type
            // EXPRESSION mentioning `B` (`Cell[V = B]`) is evaluated by the argument
            // pump, whose leaves are these very nodes, so the pump was always the builder
            // 065 §1 says it is.
            //
            // CLASSIFIED HERE AND NOT RE-VISITED. The synthesized call's dispatch is
            // already decided ([`type_value_slot`] says which slot), so this typing does not
            // push it back through `check_apply_iter`. It carries the bracket an author
            // writes, `TypeValue.type_value[T = B]()`, so a body typed a second time — by a
            // later load, or by a rewrite — types it as that written call. Its type is
            // `Type` by declaration.
            //
            // NO SLOT MEANS NO LOWERING, AND THAT IS HOW THE RULE IS ENFORCED. A read the
            // frame cannot back is left as the `Expr::TypeValue` it was;
            // `check_operation_bodies` refuses whatever bare rigid read SURVIVES typing.
            // So "is there a slot" and "is this read well-formed" are ONE question asked
            // in ONE place, and the rule can never admit a read the lowering then fails
            // to back. It is also what keeps 065 §6's nineteenth census site working: a
            // `K` that `@[simp]` inlining moves into a TYPE position is not lowered here
            // (no slot) and then vanishes from the tree when the enclosing node is
            // rewritten, so the surviving-read pass never sees it.
            if total == 0 {
                if let Some(lowered) = lower_rigid_read_to_slot(kb, &env, &occ, head) {
                    let type_ty = kb.make_sort_ref_by_name("anthill.prelude.Type");
                    results.push(Ok(TypeResult::pure(type_ty, unwrap_env(env), lowered)));
                    return;
                }
            }
            let drain_start = results.len() - total;
            let arg_results: Vec<Result<TypeResult, TypeError>> = results.split_off(drain_start);
            // An ill-typed type argument is surfaced before the WI-709 fit check, the
            // same order the `Apply` arm uses: `Cell[V = <ill-typed>]` should report the
            // argument's own error, not "the arguments do not fit".
            if let Err(e) = collect_arg_errors(arg_results.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-709: the type ARGUMENTS must fit the head's declared params, by the same
            // rule the loader applies to the type written in TYPE position — so
            // `Cell[W = Int64]` (undeclared `W`) and `Cell[Int64, String]` (over-applied)
            // are rejected here rather than building a type term carrying a parameter the
            // sort never declared. Eval's `finish_sort_type` keeps its own guard as the
            // backstop for occurrences that never reach the typer (a rule body).
            //
            // A CONSTRUCTOR HEAD'S ARGUMENTS BIND ITS SORT'S PARAMETERS
            // ([`KnowledgeBase::type_arg_owner`]) — `Pair.left[R = String]`, the type value
            // a bracket's entry is — and are held to those.
            let named_keys: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
            let owner = kb.type_arg_owner(head).unwrap_or(head);
            let declared = kb.type_params_of_sort(owner);
            // ONE FIT, the check's and the keys': [`KnowledgeBase::check_sort_type_args`]
            // is this fit's `problem` at a `Sort` head, and the slots it found are what a
            // positional `?` left out below is named by.
            let written: Vec<Option<Symbol>> = named_keys
                .iter()
                .map(|k| Some(*k))
                .chain(std::iter::repeat_n(None, pos_args.len()))
                .collect();
            let fit = kb.fit_type_args(&declared, &[], &written);
            if let Some(problem) = fit
                .problem
                .clone()
                .filter(|_| kb.has_kind(owner, crate::intern::SymbolKind::Sort))
            {
                results.push(Err(TypeError::InvalidTypeArgument {
                    span: Some(occ.span.span),
                    sort: head,
                    problem,
                }));
                return;
            }
            // AN ARGUMENT WRITTEN `?` IS A SLOT LEFT UNWRITTEN (§8.1), as in a type position:
            // `Boom[Reason = ?]` and `Boom[?]` are `Boom` with `Reason` open. Left out HERE,
            // where the type value is typed, so every reader of the typed body — eval, the
            // printer, a specialization — reads one type. Evaluated, the `?` was a call of
            // `_`: the program loaded clean and died "unknown operation: _" (MEASURED). A
            // positional binds the next parameter no name took, so where one is left out
            // each positional is named by the parameter it binds first, and none moves.
            //
            // A `?_` WRITTEN AGAIN IS REFUSED: the parser reads `?_` as one variable over the
            // whole operation declaration — its signature and its body — and a bare `?` as a
            // fresh one at each occurrence, both named `_`. Written twice, it ties the places,
            // and a value of a type holds no variable; left out at each, the tie would be
            // dropped in silence (MEASURED, with the mentions counted in one bracket alone:
            // `Duo[L = Option[T = ?_], R = Option[T = ?_]]` built `Duo(L: Option, R:
            // Option)`). So its mentions are counted over the operation
            // ([`wildcard_mentions`]). A NAMED variable is no slot either way, and is left as
            // written: it is the frame's variable of that name, read when the body runs
            // (`operation wrap(t: Type) -> Type = Cell[V = ?t]` reads its parameter).
            let args: Vec<&Rc<NodeOccurrence>> = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .collect();
            let mut open: Vec<bool> = Vec::with_capacity(args.len());
            for a in &args {
                let v = Value::Node(Rc::clone(a));
                let ViewHead::Var(Var::Global(x)) = v.head(kb) else {
                    open.push(false);
                    continue;
                };
                if !value_is_anonymous_wildcard(kb, &v) {
                    open.push(false);
                    continue;
                }
                if wildcard_mentions(kb, env.enclosing_op(), &args, x) == 1 {
                    open.push(true);
                    continue;
                }
                results.push(Err(TypeError::InvalidTypeArgument {
                    span: Some(a.span.span),
                    sort: head,
                    problem: crate::kb::TypeArgProblem::VariableArgument,
                }));
                return;
            }
            let type_ty = kb.make_sort_ref_by_name("anthill.prelude.Type");
            if open.contains(&true) {
                let typed: Vec<Rc<NodeOccurrence>> = arg_results
                    .iter()
                    .map(|r| Rc::clone(&r.as_ref().expect("an ill-typed argument returned above").node))
                    .collect();
                // A positional's slot is the fit's, which bound every positional or refused
                // above — at a `Sort` head, the one a type value is built at.
                let Some(slots) = fit.slots[named_keys.len()..]
                    .iter()
                    .copied()
                    .collect::<Option<Vec<usize>>>()
                else {
                    results.push(Err(TypeError::InvalidTypeArgument {
                        span: Some(occ.span.span),
                        sort: head,
                        problem: fit.problem.expect("a positional the fit bound to no slot is its problem"),
                    }));
                    return;
                };
                let keys: Vec<Symbol> = slots.iter().map(|&k| kb.intern(&declared[k])).collect();
                let named_out: Vec<(Symbol, Rc<NodeOccurrence>)> = keys
                    .into_iter()
                    .chain(named_args.iter().map(|(key, _)| *key))
                    .zip(typed)
                    .zip(&open)
                    .filter(|(_, open)| !**open)
                    .map(|(kept, _)| kept)
                    .collect();
                let node = occ.rebuilt_expr(Expr::TypeValue {
                    head,
                    pos_args: Vec::new(),
                    named_args: named_out,
                });
                results.push(Ok(TypeResult::pure(type_ty, unwrap_env(env), node)));
                return;
            }
            let child_refs: Vec<&Result<TypeResult, TypeError>> = arg_results.iter().collect();
            let node = reassemble_children(&occ, &child_refs);
            results.push(Ok(TypeResult::pure(type_ty, unwrap_env(env), node)));
        }
        // WI-793: the staged projection-receiver arguments have been typed. Complete the
        // param→argument-type map with their types, build the hints for EVERY argument now
        // that the map is whole, then push the `Apply` frame and the Visits for the
        // arguments still untyped. This is the phase the single-pass "hint everything, then
        // visit everything" order could not express, and the reason a lambda's binder can
        // now read an element type off a literal receiver.
        TypeBuildFrame::ApplyHints {
            occ,
            fn_sym,
            pos_args,
            named_args,
            env,
            expected,
            fuel,
            staged,
            op_params,
            mut known,
            site,
            pos,
            openings,
        } => {
            // Staging is keyed off the callee's declared params, so reaching here with
            // none is not a degraded case to tolerate — it would silently give EVERY
            // argument a `None` hint, putting the lambda binder back on a fresh `?param`
            // and restoring WI-793's defect with no diagnostic at all. That is the WI-791
            // footgun by name (a required child left silently empty kept two tests green
            // while covering nothing), so assert the invariant rather than comment it.
            debug_assert!(
                !op_params.is_empty(),
                "WI-793: ApplyHints reached with no declared params, but staging is keyed \
                 off them — every argument hint would silently be None",
            );
            // The staged Visits were pushed in reverse, so their results sit at the top of
            // the stack in ASCENDING unified order — the order `staged` itself is in.
            let drain_start = results.len() - staged.len();
            let staged_results: Vec<Result<TypeResult, TypeError>> =
                results.drain(drain_start..).collect();
            let pos_slots = positional_param_indices(kb, &op_params, pos_args.len(), &named_args);
            for (k, &unified) in staged.iter().enumerate() {
                // A staged argument that FAILED to type contributes nothing to the map, and
                // that is not a silent skip: its `Err` rides `staged_results` into the
                // `Apply` frame below, whose `collect_arg_errors` reports it as the argument
                // error it is. The hints then fall back to the un-eliminated param type —
                // exactly what this call used before staging existed.
                if let Ok(r) = &staged_results[k] {
                    if let Some(psym) = param_sym_for_arg_index(
                        kb,
                        &op_params,
                        &pos_slots,
                        unified,
                        pos_args.len(),
                        &named_args,
                    ) {
                        known.insert(psym, r.ty.clone());
                    }
                }
            }
            let (mut pos_hints, mut named_hints) = apply_arg_hints(
                kb,
                fn_sym,
                Some(&op_params),
                &pos_args,
                &named_args,
                &known,
                Some(CallRecords {
                    caller: &env,
                    call: &openings,
                }),
                site.as_ref(),
            );
            put_option_payload_hints(
                kb,
                &occ,
                expected.as_ref(),
                &mut pos_hints,
                &mut named_hints,
            );
            let staged_pairs: Vec<(usize, Result<TypeResult, TypeError>)> =
                staged.iter().copied().zip(staged_results).collect();
            work.push(TypeWorkOp::Build(TypeBuildFrame::Apply {
                occ,
                fn_sym,
                pos_args: pos_args.clone(),
                named_args: named_args.clone(),
                env: env.clone(),
                expected,
                fuel,
                staged_results: staged_pairs,
                pos,
                openings,
            }));
            // Visit only what has NOT been typed — a staged argument is typed exactly once,
            // on this same work-stack, with this same fuel and `@[simp]` gate.
            for (k, (_, arg)) in named_args.iter().enumerate().rev() {
                if staged.contains(&(pos_args.len() + k)) {
                    continue;
                }
                push_visit(
                    work,
                    Rc::clone(arg),
                    env.clone(),
                    named_hints[k].clone(),
                    fuel,
                );
            }
            for (i, arg) in pos_args.iter().enumerate().rev() {
                if staged.contains(&i) {
                    continue;
                }
                push_visit(
                    work,
                    Rc::clone(arg),
                    env.clone(),
                    pos_hints[i].clone(),
                    fuel,
                );
            }
        }
        TypeBuildFrame::Apply {
            occ,
            fn_sym,
            pos_args,
            named_args,
            env,
            expected,
            fuel,
            staged_results,
            pos,
            openings,
        } => {
            let total = pos_args.len() + named_args.len();
            let drain_start = results.len() - (total - staged_results.len());
            let drained: Vec<Result<TypeResult, TypeError>> =
                results.drain(drain_start..).collect();
            // WI-793: splice back the arguments typed AHEAD of the rest (a staged
            // projection receiver — see `known_arg_types_and_staged`). Empty for every
            // ordinary call, where this is the identity and `drained` already IS the
            // arguments in order; the permutation exists only because a staged argument's
            // result necessarily lands on the results stack before its siblings', whatever
            // its position in the call.
            let mut arg_results: Vec<Result<TypeResult, TypeError>> = if staged_results.is_empty() {
                drained
            } else {
                let mut slots: Vec<Option<Result<TypeResult, TypeError>>> =
                    (0..total).map(|_| None).collect();
                for (unified, r) in staged_results {
                    slots[unified] = Some(r);
                }
                let mut rest = drained.into_iter();
                for slot in slots.iter_mut() {
                    if slot.is_none() {
                        *slot = rest.next();
                    }
                }
                debug_assert!(
                    rest.next().is_none(),
                    "WI-793: more visited results than unstaged arguments",
                );
                slots
                    .into_iter()
                    .map(|s| s.expect("WI-793: staged + visited results cover every argument"))
                    .collect()
            };
            let named_results = arg_results.split_off(pos_args.len());
            let pos_results = arg_results;
            // WI-283: reassemble this Apply from its children's (possibly-
            // rewritten) `.node`s, then — when `@[simp]` rules exist — fire a
            // rule at it *before* classifying (a fired node is discarded, so
            // classifying it would be wasted); on a fire, re-type the RHS so
            // chains/cascades reach fixpoint and the produced apply gets
            // classified for req_insertion. WI-408: the reassembly itself is
            // unconditional (a typer-inserted `some(...)` coercion below must
            // propagate even with no `@[simp]` rules); `reassemble`'s ptr-eq
            // short-circuit keeps the unchanged case allocation-free.
            let node = {
                // Surface an ill-typed child first — we need `Ok` children to
                // read their `.node` (check_apply_iter aggregates the same).
                if let Err(e) = collect_arg_errors(pos_results.iter().chain(named_results.iter())) {
                    results.push(Err(e));
                    return;
                }
                let child_refs: Vec<&Result<TypeResult, TypeError>> =
                    pos_results.iter().chain(named_results.iter()).collect();
                let node = reassemble_children(&occ, &child_refs);
                // On a fire, re-`Visit` the RHS with `fuel - 1` on this same
                // work-stack (no host recursion) so the chain is bounded: at fuel 0
                // an equation that still applies is refused
                // (`FireRefusal::RewriteLimit`), not a stack overflow, and not a
                // partial redex left as if no equation applied to it.
                if simp_enabled {
                    match fire_simp(kb, &node, simp_rids, fuel) {
                        Ok(Some(rhs)) => {
                            push_visit_at(work, rhs, env, expected, fuel - 1, pos);
                            return;
                        }
                        Ok(None) => {}
                        // WI-757: a macro REJECTED this redex's occurrences — report
                        // its own words at the sub-expression it named, and abandon
                        // the node (the residual template would only add a second,
                        // less informative error naming the lowering's parameter).
                        // So is a call the macro's expansion builds that no rewrite may.
                        Err(refusal) => {
                            results.push(Err(fire_refusal_error(kb, refusal, &node)));
                            return;
                        }
                    }
                }
                node
            };
            // WI-411: an UNQUALIFIED self-named spec-op call inside a provider's own
            // impl (`splitFirst(src)` in `MappedStream.splitFirst`) is bound at load to
            // the enclosing member, shadowing the spec op. When the receiver is NOT the
            // enclosing carrier, redirect to the spec op so the call value-dispatches on
            // the receiver's runtime carrier. Done as a tree-producing rewrite (synthesize
            // the spec-op Apply + re-Visit, like `fire_simp` and the dot form) so the
            // STORED occurrence carries the spec-op functor — req_insertion and eval
            // dispatch it, not just the typer. The re-Visit's `fn_sym` is the spec op
            // (`parent != enclosing`), so the redirect does not re-fire (no loop).
            if !pos_results.is_empty() {
                let recv_ty = pos_results
                    .first()
                    .and_then(|r| r.as_ref().ok())
                    .map(|tr| &tr.ty);
                if let Some(spec_op) = redirect_provider_self_spec_op(kb, &env, fn_sym, recv_ty) {
                    // `node` was `reassemble_children` of this Apply frame's occurrence,
                    // so it is always an `Expr::Apply` here — a non-Apply would be a
                    // build-frame invariant break, not a silent skip (which would
                    // resurface the bug as the original eval MatchFailed).
                    let NodeKind::Expr {
                        expr:
                            Expr::Apply {
                                pos_args: np,
                                named_args: nn,
                                type_args: ta,
                                recv_type: rt,
                                ..
                            },
                        ..
                    } = &node.kind
                    else {
                        unreachable!("WI-411: build_type Apply arm reassembled a non-Apply node");
                    };
                    let pass = crate::kb::simp_rewrite::simp_pass(kb);
                    let synth = NodeOccurrence::synthesized_expr(
                        Expr::Apply {
                            // WI-20260829-W6JH0: the spec-op re-dispatch is the SAME call
                            // with a resolved functor, so the receiver's type claim about
                            // its result survives it.
                            recv_type: rt.clone(),
                            functor: spec_op,
                            pos_args: np.clone(),
                            named_args: nn.clone(),
                            type_args: ta.clone(),
                        },
                        Rc::clone(&node),
                        pass,
                        node.owner,
                    );
                    push_visit_at(work, synth, env, expected, fuel.saturating_sub(1), pos);
                    return;
                }
            }
            // ONE TUPLE IS ALWAYS THE ARGUMENT LIST (kernel-language §4.4): a call handed one
            // tuple where it takes several arguments is typed again as the call of its
            // components ([`spread_one_tuple_argument`]). Decided here, where the argument's
            // type is known and the rewrite can be visited.
            let spread = match spread_one_tuple_argument(kb, &env, &node, &pos_results) {
                Ok(spread) => spread,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            if let Some(spread) = spread.or_else(|| gather_one_parameter_arguments(kb, &env, &node)) {
                push_visit_at(work, spread, env, expected, fuel.saturating_sub(1), pos);
                return;
            }
            let span = Some(node.span.span);
            let parks_before = kb.unsuppliable_requirements.len();
            let r = check_apply_iter(
                kb,
                &*env,
                &env.flow,
                &node,
                fn_sym,
                &pos_args,
                &named_args,
                &pos_results,
                &named_results,
                span,
                expected,
                pos,
                Some(solving),
                &openings,
            );
            // A call that left a slot of its result open and owes a requirement waits for what
            // its value meets to say the slot ([`HeldCall`]); the refusals its typing parked
            // wait with it.
            if let Ok(typed) = &r {
                let arg_nodes = pos_results.iter().chain(named_results.iter()).flatten().map(|a| &a.node);
                if call_waits_for_its_slot(kb, solving, fn_sym, &typed.ty, arg_nodes) {
                    let mut parked = Vec::new();
                    let mut k = parks_before;
                    while k < kb.unsuppliable_requirements.len() {
                        if kb.unsuppliable_requirements[k].span == span {
                            parked.push(kb.unsuppliable_requirements.remove(k));
                        } else {
                            k += 1;
                        }
                    }
                    let copy = |r: &Result<TypeResult, TypeError>| {
                        r.as_ref().expect("a call typed Ok had every argument typed Ok").clone()
                    };
                    solving.hold_call(HeldCall {
                        node: Rc::clone(&typed.node),
                        fn_sym,
                        pos_args: pos_args.clone(),
                        named_args: named_args.clone(),
                        pos_results: pos_results.iter().map(copy).collect(),
                        named_results: named_results.iter().map(copy).collect(),
                        env: env.clone(),
                        pos,
                        openings: openings.clone(),
                        ty: typed.ty.clone(),
                        parked,
                    });
                }
            }
            // Proposal 050.1: a callee clause relating two of its parameters connects the
            // arguments' memory (`MutableStack.push(s, v)`).
            if let Ok(typed) = &r {
                if let Some(Expr::Apply {
                    functor,
                    pos_args,
                    named_args,
                    ..
                }) = typed.node.as_expr()
                {
                    record_call_stores(kb, &env.types, &env.flow.branch, *functor, pos_args, named_args);
                }
            }
            results.push(r);
        }
        TypeBuildFrame::Constructor {
            occ,
            ctor_sym,
            pos_args,
            named_args,
            env,
            span,
            expected,
            fuel,
        } => {
            let total = pos_args.len() + named_args.len();
            let drain_start = results.len() - total;
            let mut arg_results: Vec<Result<TypeResult, TypeError>> =
                results.drain(drain_start..).collect();
            let named_results = arg_results.split_off(pos_args.len());
            let pos_results = arg_results;
            // WI-283: reassemble + fire (gated on `@[simp]` rules existing) —
            // mirrors the Apply arm (a `@[simp]` rule may target a domain
            // constructor too, e.g. `transpose(transpose(?m)) = ?m`).
            //
            // WI-1104: this frame carries no [`NodePos`] and its re-Visit is an ordinary
            // [`push_visit`], because an `Expr::Constructor` never reaches the typer AS a
            // rule-body goal: [`call_dispatch_shape`] admits `Expr::Apply` and
            // `Expr::DotApply` only, and a goal-position ENTITY head arrives as an
            // `Expr::Apply` that [`check_apply_iter`] routes to `check_constructor_iter`
            // inline (no frame). A constructor has no declared RETURN for a relational
            // column to be, so the tolerance would mean nothing here either.
            let node = {
                // WI-20260818-7X7NK — BEFORE the aggregator, and only ever INSTEAD of it.
                // THIS is where a `.( )` projection's field failure short-circuits: the
                // marked tuple never reaches `check_constructor_iter` at all, so the
                // author's projection is never consulted and dot dispatch's "no such
                // member" — about a question they did not ask — is what surfaces. It
                // returns `None` for every field failure that is not that (see its gates),
                // leaving the aggregator below the general owner.
                if let Some(errors) = projection_column_errors(
                    kb,
                    &env,
                    pos_args.len(),
                    &named_args,
                    &named_results,
                    &occ,
                ) {
                    results.push(Err(aggregate_errors(errors)));
                    return;
                }
                if let Err(e) = collect_arg_errors(pos_results.iter().chain(named_results.iter())) {
                    results.push(Err(e));
                    return;
                }
                let child_refs: Vec<&Result<TypeResult, TypeError>> =
                    pos_results.iter().chain(named_results.iter()).collect();
                let node = reassemble_children(&occ, &child_refs);
                if simp_enabled {
                    match fire_simp(kb, &node, simp_rids, fuel) {
                        Ok(Some(rhs)) => {
                            push_visit(work, rhs, env, expected, fuel - 1);
                            return;
                        }
                        Ok(None) => {}
                        // WI-757 — same contract as the Apply arm above.
                        Err(refusal) => {
                            results.push(Err(fire_refusal_error(kb, refusal, &node)));
                            return;
                        }
                    }
                }
                node
            };
            let is_set_literal = kb.qualified_name_of(ctor_sym) == dt::qualified(dt::SET_LITERAL);
            let pos_results = match is_set_literal {
                true => untyped_query_variables_join(kb, &env, pos_results),
                false => pos_results,
            };
            // WI-20260926-QCJ0B — a set literal in an operation body's text is built by the
            // provider of `Set` its element type selects: typed again as that construction.
            if env.written_as_an_operation_body()
                && !env.in_a_quote
                && is_set_literal
                && literal_is_a_set_value(kb, expected.as_ref())
            {
                let whole = env.in_rule_body_evaluation();
                match desugar_set_literal(kb, &pos_results, expected.as_ref(), &node, whole) {
                    Ok(built) => push_visit(work, built, env, expected, fuel),
                    Err(e) => results.push(Err(e)),
                }
                return;
            }
            let r = check_constructor_iter(
                kb,
                &*env,
                &env.flow,
                ctor_sym,
                &pos_args,
                &named_args,
                &pos_results,
                &named_results,
                span,
                expected,
                &node,
                Some(solving),
            );
            results.push(r);
        }
        TypeBuildFrame::DotApply {
            occ,
            member,
            pos_args: pos_nodes,
            named_args: named_nodes,
            type_args,
            env,
            expected,
            fuel,
            pos,
        } => {
            // Only the receiver was pre-typed (WI-443) — pop its result.
            let recv = match results.pop().expect("DotApply: missing receiver result") {
                Ok(r) => r,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            let receiver_node = Rc::clone(&recv.node);
            // WI-732: record the receiver's type on the RAW receiver occurrence too (the one
            // the dot's own `Expr::DotApply` holds — `recv.node` is the typer's rewritten
            // twin, a different `Rc`). [`projection_receiver_type`]'s third rung — "a
            // computed relation the receiver node already carries stamped" — was written for
            // this and had NO producer, which is why a multi-column projection over a
            // computed receiver silently fell through to a tuple of independent relations.
            // Cheap and local: an occurrence's inferred type is exactly what was just
            // computed for it, so recording it cannot disagree with a later re-read.
            if let Some(Expr::DotApply { receiver: raw, .. }) = occ.as_expr() {
                if !Rc::ptr_eq(raw, &recv.node) {
                    raw.set_inferred_type(recv.ty.clone());
                }
                // WI-762: record the LOWERED twin, so a consumer that must splice
                // this receiver elsewhere reads it rather than re-deriving it.
                // UNCONDITIONAL, unlike the type stamp above: when `raw` IS
                // `recv.node` the record is the identity, and the reader needs to
                // tell "the leaf lowers to itself" from "no dot was ever typed
                // here" — the guard above collapses those two. Storing it WEAKLY is
                // what makes that safe: the identity case would otherwise put an
                // `Rc` to `raw` inside `raw`. The TYPE is not recorded with it —
                // it is on this node either from the stamp above or, in the identity
                // case, from the `Stamp` frame that typed `recv.node` (the same node).
                raw.set_lowered_receiver(&recv.node);
            }
            // `min_sort`: widen the receiver to its least declared sort. Read
            // the child's result type directly (don't depend on the receiver's
            // `Stamp` frame ordering). WI-342: widen the carrier-agnostic `ty`
            // in place — a `Value::Node` receiver type need not be re-grounded.
            // WI-20260924-SNJPR — a receiver typed by a type ALIAS dispatches on the sort
            // the alias stands for: `c.bump()` with `c: CA` over `sort CA = Counter` is
            // `Counter`'s `bump`, as it is with `c: Counter`. Only the sort searched for
            // members is read through (`resolve_alias_shape`, which keeps an alias opaque
            // where it has no finite ground shape); a field read does the same in
            // `resolve_projected_member`, and the call built below checks the receiver
            // against the member's parameter, where the alias already meant its type.
            let recv_sort = sort_functor_of_view(kb, &recv.ty).map(|s| {
                resolve_alias_shape(kb, s)
                    .and_then(|shape| sort_functor_of_view(kb, &TermIdView(shape)))
                    .unwrap_or(s)
            });
            let dot_span = Some(occ.span.span);

            // A receiver that denotes a sort — a written type, or a name a `let` bound to
            // one — is not dispatched as a value: its dot is the call the written
            // `Sort[…].member(…)` makes, resolved among that sort's members only. Asked
            // before every rung below, which all key on the receiver's own sort (`Type`).
            match denoted_sort_dot(
                kb,
                &env,
                &recv.node,
                recv_sort,
                member,
                &pos_nodes,
                &named_nodes,
                &type_args,
                &occ,
            ) {
                DenotedDot::NotDenoting => {}
                DenotedDot::Call(synth) => {
                    push_visit_at(work, synth, env, expected, fuel.saturating_sub(1), pos);
                    return;
                }
                DenotedDot::Refused(e) => {
                    results.push(Err(e));
                    return;
                }
            }
            // `pos_nodes` / `named_nodes` are the RAW arg occurrences — used
            // by both the dot-rule override and the default method fallback,
            // and typed once inside the synthesized call (with the callee's
            // param hints).

            // Owned: `kb` is mutated below (alloc / find_operation_in_scope),
            // so the borrowed name can't be held across it.
            let short = short_name_of(kb.local_name_of(member)).to_string();
            // The dot is the call of the operation it resolves to, and an `internal`
            // operation is hidden from it where its written name would be
            // ([`hidden_dot_member`]). Asked of the operation the ladder settles on, and
            // of the receiver's own member before a dispatch decision can hand the call
            // on from it.
            let from_scope = written_scope(kb, &env, &occ);
            // The call shape is the SYNTHESIZED call's, receiver included — the same
            // `(receiver, …pos_nodes)` list built below when a member is found.
            let call_shape = (1 + pos_nodes.len(), named_nodes.len());

            // INC2: a sort-specific `@[simp]` dot rule (declared in the
            // receiver's sort) OVERRIDES the default. Fire it first; only fall
            // to the default fallback when none fires. Gated on `@[simp]` rules
            // existing and a resolved receiver sort (the firing guard's key). The
            // fire-fuel bounds the fire→re-Visit chain as in the Apply/Ctor arms:
            // at 0 a rule that still applies is refused (`FireRefusal::RewriteLimit`).
            if simp_enabled {
                if let Some(rs) = recv_sort {
                    match try_fire_dot_rule(
                        kb,
                        rs,
                        member,
                        &receiver_node,
                        &pos_nodes,
                        &named_nodes,
                        &occ,
                        simp_rids,
                        fuel,
                    ) {
                        Ok(Some(_)) if !type_args.is_empty() => {
                            results.push(Err(TypeError::DotBracketUnread {
                                span: dot_span,
                                member,
                                reading: UnreadDotBracket::DotRule,
                            }));
                            return;
                        }
                        Ok(Some((synth, rule))) => {
                            // The rule replaces the call this dot makes without it, and
                            // that call is held to the rule's effect refusal as a call
                            // the rule names is.
                            match dot_method_operation(
                                kb, &env, recv_sort, &recv.ty, &short, from_scope, dot_span,
                                call_shape, &type_args,
                            ) {
                                Ok(Some(replaced)) => {
                                    if let Some(e) = replaced_call_refusal(kb, rule, &occ, replaced) {
                                        results.push(Err(e));
                                        return;
                                    }
                                }
                                // Without the rule the dot reaches no operation — a field, a
                                // column, or nothing — so the rule replaces no call.
                                Ok(None) => {}
                                // Without the rule the dot's dispatch is refused (a hidden
                                // member, rival suppliers), so it makes no call to replace;
                                // that refusal is the default's, which the rule overrides.
                                Err(_) => {}
                            }
                            push_visit_at(work, synth, env, expected, fuel - 1, pos);
                            return;
                        }
                        Ok(None) => {}
                        // WI-902 — same contract as the Apply arm above (WI-757);
                        // falling through would instead take the default dispatch,
                        // whose diagnostic names neither the macro nor the reason.
                        Err(refusal) => {
                            results.push(Err(fire_refusal_error(kb, refusal, &occ)));
                            return;
                        }
                    }
                }
            }

            // DEFAULT method fallback: resolve `member` to an operation declared
            // on the receiver's sort ([`dot_method_operation`]), then synthesize
            // `op(receiver, ...args)` — `x.m(a)` becomes `m(x, a)`. This is engine
            // logic (functor resolved dynamically), not a writable rule.
            let op_sym = match dot_method_operation(
                kb, &env, recv_sort, &recv.ty, &short, from_scope, dot_span, call_shape,
                &type_args,
            ) {
                Ok(op_sym) => op_sym,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            if let Some(op_sym) = op_sym {
                // Asked of the operation the ladder settled on, so every rung above
                // answers to it without asking for itself: a spec's operation reached
                // through `provides`, through `requires` or through a clause on a type
                // parameter, the parent sort's member, and the operation a dispatch
                // decision handed the call to.
                if let Some(e) = hidden_dot_member(kb, op_sym, from_scope, dot_span) {
                    results.push(Err(e));
                    return;
                }
                // A dot in a rewrite's text reaches its operation only here, so the
                // rule's effect refusal is asked of it here too.
                if let Some(e) = effectful_rewrite_call(kb, &occ, op_sym) {
                    results.push(Err(e));
                    return;
                }
                let mut synth_pos: Vec<Rc<NodeOccurrence>> =
                    Vec::with_capacity(1 + pos_nodes.len());
                synth_pos.push(receiver_node);
                synth_pos.extend(pos_nodes);
                let pass = crate::kb::simp_rewrite::simp_pass(kb);
                // The dot's bracket is the call's, as written applicatively.
                let synth = NodeOccurrence::synthesized_expr(
                    Expr::Apply {
                        recv_type: None,
                        functor: op_sym,
                        pos_args: synth_pos,
                        named_args: named_nodes,
                        type_args,
                    },
                    Rc::clone(&occ),
                    pass,
                    occ.owner,
                );
                // Re-type the synthesized call: it rides normal Apply typing +
                // type-param inference + req_insertion, and its result becomes
                // this DotApply node's result.
                push_visit_at(work, synth, env, expected, fuel.saturating_sub(1), pos);
                return;
            }

            // WI-759 (was INC 1b + WI-638's separate THIRD mode): a zero-arg member
            // naming a MEMBER of the receiver — an entity/sort FIELD, a NAMED-TUPLE
            // component (`(x: A, y: B).x`, the positional `t._1`), or a runtime named arg
            // of a `Term`. The method fallback ran first (an operation of that name wins),
            // so only a non-operation member reaches here. Synthesize
            // `field_access(receiver, "member")` — the reflect field-access desugaring
            // (reflect.anthill) whose eval-side twin reads the named field off the runtime
            // `Value::Entity` / `Value::Tuple`.
            //
            // The synth is RE-TYPED via `push_visit`, exactly as the method fallback above
            // is: `field_access`'s declared return `FieldOf[T = R, Name = Name]` reduces to
            // the member's type at the ordinary return-type normalization boundary, so this
            // FORWARD direction and a later RE-TYPE of the stored node are ONE decision
            // procedure. Until WI-759 this stamped the member's type directly and the
            // reverse direction was a separate pair of typer hatches keyed on
            // `field_access`'s own identity — which had already drifted apart exactly as a
            // duplicated procedure does: the entity arm existed on both sides, the
            // named-tuple arm only on this one (WI-758).
            if pos_nodes.is_empty() && named_nodes.is_empty() {
                // The surface `?o.value` interns `value` in the use-site scope, which need
                // not equal the declaring entity's field symbol, so members resolve by SHORT
                // name. (Inherits `resolve_field_type`'s contract that a given field name is
                // the same symbol across a sort's constructors; a multi-variant short-name
                // collision resolves via the first.)
                let member_short = short_name_of(kb.local_name_of(member)).to_string();
                // The SAME resolution the `FieldOf` reduction runs — here only to decide
                // that `member` names a member AT ALL. `NoSuchMember` falls through to the
                // relation-projection mode below and then to `DotDispatchNoMatch`, exactly
                // as before; `Unresolvable` means the member EXISTS but its type does not
                // resolve, which is a real diagnostic and must never degrade into a
                // fall-through reporting "no such member" for a field that is right there.
                match resolve_projected_member(kb, &recv.ty, &member_short, dot_span) {
                    Err(MemberMiss::NoSuchMember) => {}
                    Err(MemberMiss::Unresolvable(msg)) => {
                        results.push(Err(projection_type_error(
                            &TypeErrorContext::DotProjection { member },
                            dot_span,
                            &msg,
                        )));
                        return;
                    }
                    Ok(_) if !type_args.is_empty() => {
                        results.push(Err(TypeError::DotBracketUnread {
                            span: dot_span,
                            member,
                            reading: UnreadDotBracket::Field,
                        }));
                        return;
                    }
                    Ok(m) => {
                        // WI-369: a cross-scope projection of a field whose owning entity is
                        // `internal` would alias encapsulated state — reject it HERE, at the
                        // dot's own span and with the precise diagnostic, rather than let the
                        // reduction report it against the rewritten node. (The reduction
                        // checks too, off this same resolution, which is what closes the
                        // hand-written desugared form that never passes through dot dispatch.)
                        if let Some((ctor, fsym)) = hidden_field_owner(kb, &m, from_scope) {
                            results.push(Err(TypeError::ForbiddenInternalField {
                                span: dot_span,
                                entity: ctor,
                                field: fsym,
                                from_scope,
                            }));
                            return;
                        }
                        match synthesize_field_access(kb, &receiver_node, &member_short, &occ) {
                            Ok(synth) => {
                                push_visit_at(
                                    work,
                                    synth,
                                    env,
                                    expected,
                                    fuel.saturating_sub(1),
                                    pos,
                                );
                                return;
                            }
                            // Reflect is not loaded, so the desugaring does not exist —
                            // fall through to the remaining modes, as before.
                            Err(None) => {}
                            // Reflect IS loaded but `field_access`'s declaration is
                            // malformed. Loud: degrading to `DotDispatchNoMatch` would
                            // report "no such member" for every projection in every
                            // program, pointing at the user's code instead of the
                            // declaration.
                            Err(Some(e)) => {
                                results.push(Err(e));
                                return;
                            }
                        }
                    }
                }
            }

            // WI-714 (proposal 052) — FOURTH dot-dispatch mode: a zero-arg member naming
            // a COLUMN of a RELATION receiver is a single-column PROJECTION `r.f`. Select
            // that column: `person_row.name : Relation[T = (name: String)]`.
            //
            // WI-20260818-YQB1Y — `r.(f)` NO LONGER ARRIVES HERE. It used to 1-collapse at
            // convert time into exactly this member access, which is why this arm was
            // documented as the single-member leaf of the `.( )` form. It now builds a
            // marked one-field tuple and is recognized at the tuple checker's pre-check
            // with every other arity. Both routes end at `build_relation_projection`, so
            // `r.f` and `r.(f)` still yield the SAME schema.
            //
            // Sits last: an ordinary op/field member already resolved above.
            if pos_nodes.is_empty() && named_nodes.is_empty() {
                let member_short = short_name_of(kb.local_name_of(member)).to_string();
                if let Some(r) = build_relation_projection(
                    kb,
                    &env,
                    &env.flow,
                    &recv.ty,
                    &recv.effects,
                    &receiver_node,
                    &[(member, member_short)],
                    &occ,
                ) {
                    results.push(if type_args.is_empty() {
                        r
                    } else {
                        Err(TypeError::DotBracketUnread {
                            span: dot_span,
                            member,
                            reading: UnreadDotBracket::Column,
                        })
                    });
                    return;
                }
            }

            // A type member of the receiver's sort read as a value is the type value of the
            // type the projection off the receiver is — `List[T = x.T]` under `x: P[T =
            // Int64]` holds `Int64` — as a type member's written name read as a value is its
            // type value. One the receiver's type leaves open names no value known here.
            if let Some(sort) = recv_sort {
                let member_short = short_name_of(kb.local_name_of(member)).to_string();
                // A bracket is written with parentheses only, so a bracketed dot reaching
                // here is refused as a call of a type below, and its bracket with it.
                if declared_type_member(kb, sort, &member_short).is_some() {
                    // Proposal 074 stage 6: the stable path the receiver is, for a member the
                    // receiver's type leaves open (`x.T` under `x: Additive`).
                    let receiver_path = stable_receiver_path(kb, &receiver_node)
                        .map(|path| env.canonicalize_receiver_path(path));
                    match type_member_as_value(
                        kb,
                        &recv.ty,
                        sort,
                        &member_short,
                        member,
                        !occ.is_paren_less() || !pos_nodes.is_empty() || !named_nodes.is_empty(),
                        receiver_path.as_deref(),
                        env.param_rigids(),
                        &occ,
                    ) {
                        Ok(node) => {
                            push_visit_at(work, node, env, expected, fuel.saturating_sub(1), pos)
                        }
                        Err(e) => results.push(Err(e)),
                    }
                    return;
                }
            }

            // No method and no field matched → clear diagnostic at the dot span.
            // WI-1119: when the receiver is a type PARAMETER, name it and the specs that
            // do constrain it. Recomputing the constraint set here rather than threading it
            // down from the rung is deliberate — the rung returns `None` on the ordinary
            // "not a member of any of them" path, and every arm between it and here can
            // also decline, so the refusal must be able to say what was searched no matter
            // which arm fell through last.
            let receiver_param = constrained_param_receiver_type(kb, &env, &recv.ty).map(|tid| {
                ConstrainedParamReceiver {
                    param: type_display_name(kb, tid),
                    specs: constraining_specs_for_param(kb, &env, tid),
                }
            });
            let untyped = recv_sort.is_none() && receiver_param.is_none();
            let untyped_in_clause =
                (untyped && env.in_rule_body()).then(|| written_receiver(kb, &receiver_node));
            results.push(Err(TypeError::DotDispatchNoMatch {
                span: dot_span,
                member,
                receiver_sort: recv_sort,
                receiver_param,
                untyped_in_clause,
            }));
        }
        TypeBuildFrame::LetAfterValue {
            occ,
            pattern,
            annotation,
            body_occ,
            body_expected,
            fuel,
            outer_flow,
        } => {
            let value_r = results.pop().expect("LetAfterValue: missing value result");
            // Propagate failure up rather than typing the body under a
            // synthesized env — see WI-204 feedback (no fallbacks).
            let r = match value_r {
                Ok(r) => r,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            // WI-283: keep the value's (possibly-rewritten) node to
            // reassemble the `Let` at `LetFinal` (its result is consumed here).
            let value_node = Rc::clone(&r.node);
            // WI-342: the env binds a carrier-agnostic `Value` — carry the let
            // value's `ty` (and a `Value` annotation) without re-grounding.
            let value_ty = Some(r.ty);
            let (value_effects, mut ext_env) = (r.effects, r.env);
            // WI-379: a let with an explicit annotation must have its value
            // CONFORM to that annotation — the let-binding counterpart of the
            // operation-return check in `check_operation_bodies`. The
            // args-before-expected reorder makes the value's inferred type
            // authoritative, so a contradicting annotation
            // (`let v: List[String] = id_list(ys: List[Int])`) is a real
            // mismatch and must be rejected rather than silently rebinding the
            // value as the annotated type. (When the annotation merely fills a
            // still-free param it was threaded in as `expected` when the value
            // was typed, so `value_ty` already matches and this check passes.)
            // WI-20261001-80ZV8 — A `?` THE ANNOTATION WRITES IS THE VALUE'S TO SAY, as a
            // slot it leaves out is ([`unroll_annotation_with_inferred`], just below): the
            // two are one type. The relation is structural about a variable, so `let t:
            // Other[W = ?] = o` was refused, `expected Other[W = ?_], got Other[W = Int64]`
            // (MEASURED), where `let t: Other = o` loaded. Unified first, on a probe, and
            // read back: the annotation the check and the binder see is the one with its
            // holes filled.
            let annotation = match (annotation, value_ty.as_ref()) {
                (Some(ann), Some(vty)) if !kb.collect_vars(&ann).is_empty() => {
                    let mut probe = Substitution::new();
                    if unify_types(kb, &mut probe, vty, &ann) {
                        Some(walk_type_deep_value(kb, &probe, &ann))
                    } else {
                        Some(ann)
                    }
                }
                (annotation, _) => annotation,
            };
            if let (Some(ann), Some(vty)) = (annotation.as_ref(), value_ty.as_ref()) {
                let mut subst = Substitution::new();
                if !types_compatible(kb, &mut subst, vty, ann)
                    // As at an operation's result (proposal 077.1 §5).
                    || function_takes_less(kb, &mut Substitution::new(), vty, ann)
                {
                    let var = extract_pattern_var_name(&pattern).unwrap_or_else(|| kb.intern("_"));
                    // WI-801: through the shared renderer — `let f: Function[A =
                    // (Int64, Int64), B = Int64] = lambda (p, q, r) -> p` is the
                    // same arity disagreement as the op-arg channel's, and
                    // rendered raw it prints the two sides identically.
                    //
                    // WI-20260829-6RBPD: AT THE VALUE AS WRITTEN. It had no span, and the
                    // message names only the variable, so two operations' `let r` were one
                    // sentence. The written value, not `value_node`: a `@[simp]` rule fired
                    // there keeps its right-hand side's span, the rule's file, and the error
                    // is stamped with the body's (the op-return check reads the written
                    // body for the same reason, `result_position`).
                    let Some(Expr::Let { value: written, .. }) = occ.as_expr() else {
                        unreachable!("`LetAfterValue` is pushed over a `let` alone")
                    };
                    let written = written.span.span;
                    let (ann, vty) = (ann.clone(), vty.clone());
                    let err = conformance_error(
                        kb,
                        ann,
                        vty,
                        Some(written),
                        TypeErrorContext::LetBinding { var },
                        Some(&value_node),
                    );
                    results.push(Err(err));
                    return;
                }
            }
            // Prefer an explicit annotation (already `Value`, S4a) over the value type —
            // but a bare/partial parametric annotation is first REWRITTEN to keep the
            // value's inferred params (WI-374; conformance already checked above).
            // WI-20261001-80ZV8: WHOSE TYPE THE NAME IS BOUND AT ([`BinderOf`]). The value's,
            // unless an annotation stands over a value whose own type is not known — a
            // variable, as an un-annotated lambda binder's is. A slot that annotation leaves
            // out is then not one the VALUE left open, and `lambda (x) -> let xs: List = x`
            // must not read `xs` as a list of nothing.
            let bound = match (annotation.as_ref(), value_ty.as_ref()) {
                (Some(_), None) => BinderOf::Declaration,
                (Some(_), Some(vty)) if is_type_variable(kb, vty) => BinderOf::Declaration,
                _ => BinderOf::Value,
            };
            let bound_ty = match (annotation, value_ty) {
                (Some(ann), Some(vty)) => {
                    let written =
                        unroll_annotation_with_inferred(kb, &ann, &vty, occ.span, occ.owner)
                            .unwrap_or(ann);
                    // WI-20261221-0H36M (user, 2026-12-24) — AN ANNOTATED `let` OF A STABLE
                    // PATH STILL NAMES THE PATH'S VALUE (§8.1): a slot its annotation writes
                    // `?` is what the value holds there, the path's own unknown, and not one the
                    // name closes to an unknown of its own — so `let s: Strm[T = List[T = ?]] =
                    // h.s` makes `s.t` `h.s.t`. Closed at the name instead, the alias is read at
                    // a type of its own whose field holds an unknown of the name's, and
                    // `same_list(s.t, h.s.t)` is refused (MEASURED 2026-12-24, this part backed
                    // out; before the record read each type on its own, the debug CLI panicked).
                    // A value that is no path is its own, and its annotation's `?` is closed at
                    // the name as before.
                    Some(if stable_receiver_path(kb, &value_node).is_some() {
                        open_slots_said_by(kb, &written, &vty).unwrap_or(written)
                    } else {
                        written
                    })
                }
                // Proposal 069 §2 — an unannotated `let` finalizes the value's inferred type:
                // a slot a construction left free takes its sort's default here
                // ([`fill_inferred_defaults`]).
                (None, Some(vty)) => Some(fill_inferred_defaults(kb, &vty)),
                (ann, vty) => ann.or(vty),
            };
            // WI-20260904-50B2K part (c), step 3 — GENERALIZE AT THE BINDING, the half of the
            // standard rule step 2 shipped without. A reference instantiates
            // ([`check_bare_ref`]), so `let h = g` binds a MONOTYPE with a fresh carrier and
            // an obligation on it; quantifying that carrier here is what makes the alias as
            // polymorphic as the thing it aliases, and it is why an UNUSED alias no longer
            // refuses a program that loads without it.
            //
            // `ext_env` is still the OUTER environment at this point — the pattern binds
            // below — which is exactly the side condition's subject.
            // A SINGLE BINDER ONLY, and the destructuring case is a MEASURED regression, not
            // a scruple. `let (h, k) = (g, g)  h(2) + k(3)` loads without this generalization
            // and was refused with it: the bound type is the TUPLE, so quantifying it puts a
            // ∀ where `bind_and_label_pattern` reads component types, every component falls
            // to the unnameable `?pat` form, and both names report "unknown functor" — for
            // names that are in fact bound. The standard rule is stated for a VARIABLE
            // binding and that is where it is applied; pushing the ∀ inside the components is
            // a different construct and is not this slice's.
            let single_binder = extract_pattern_var_name(&pattern).is_some();
            let bound_ty = match bound_ty {
                Some(t) if !single_binder => Some(t),
                Some(t) => Some(
                    match solving.generalize_at_binding(kb, &t, &ext_env, occ.span, occ.owner) {
                        Some((binders, context)) => {
                            let binder_terms: Vec<Value> = binders
                                .iter()
                                .map(|v| Value::term(type_param_var_term(kb, Var::Global(*v))))
                                .collect();
                            let binder_list = crate::kb::load::build_value_list(kb, binder_terms);
                            let context_list = crate::kb::load::build_value_list(kb, context);
                            let body = value_to_type_child(kb, &t);
                            Value::Node(kb.make_poly_type_occ(
                                binder_list,
                                context_list,
                                body,
                                occ.span,
                                occ.owner,
                            ))
                        }
                        None => t,
                    },
                ),
                None => None,
            };
            // WI-794: a destructuring binder may carry its own annotation
            // (`let (a: String, b) = intPair`); report a contradiction rather than
            // dropping the annotation. Same rule as the lambda-binder case — the value's
            // type wins for the binding, the false claim is what is rejected.
            let mut binder_errors = Vec::new();
            // WI-803: the relabelled pattern replaces the written one in the
            // reassembled `Let` below, so a destructuring `let` over a permuted
            // value binds by label like every other binder list.
            // WI-20260827-EJ5F5: `PatternRole::Binder` — a `let` is irrefutable; a name
            // colliding with one of the bound value's constructors still binds, so
            // there is nothing to re-point either. Asserted, for the same reason the
            // lambda site asserts it.
            let mut let_repoints: Vec<(Symbol, Symbol)> = Vec::new();
            // WI-400 increment C (eager let-alias): a STABLE receiver path (a var / field-access
            // chain — immutable `let` ⟹ one runtime value) is what the binder aliases, so a later
            // projection off it canonicalizes to the aliased receiver (`let y = z ⟹ y.M ≡ z.M`),
            // and what a destructuring binder reads its field at. An unstable value (`let y =
            // f()`) is no path: the binder is its own neutral receiver, and a re-bind clears an
            // outer `let`'s alias of the same name — else `let y = p; let y = f(); … : y.M` would
            // canonicalize `y.M` to `p.M` (a false accept).
            let value_path = stable_receiver_path(kb, &value_node)
                .map(|path| ext_env.canonicalize_receiver_path(path));
            // Proposal 050.1: the regions of the value, which each binder of the pattern lies
            // in where the value is no path (a path's binder aliases it instead).
            let value_memory: Rc<[Region]> =
                value_regions(kb, &ext_env, &value_node, bound_ty.as_ref()).into();
            let outer_binding = ext_env.set_binding_regions(Some(value_memory));
            let mut let_shapes = Vec::new();
            // WI-20260904-34J8Z: a tuple taken apart from a binder an earlier call decided is
            // bound against that call's type ([`WalkSolutions::decided_for_pattern`]).
            let bound_ty = match pattern.as_pattern() {
                Some(Pattern::Tuple { .. }) => bound_ty.map(|t| solving.decided_for_pattern(kb, t)),
                _ => bound_ty,
            };
            let pattern = bind_and_label_pattern(
                kb,
                &mut ext_env,
                &pattern,
                bound_ty,
                value_path.as_deref(),
                PatternRole::Binder,
                bound,
                &mut let_repoints,
                // WI-20260904-50B2K: the seed, as at the lambda site. A `let` whose bound
                // value has NO type (`bound_ty` is `None`) keeps the inert form
                // deliberately — the evidence would have to come from the value's own
                // expression, which is a different channel from this one and is not
                // measured here.
                UnpinnedBinder::Unnameable,
                &mut binder_errors,
                &mut let_shapes,
                None,
            );
            solving.shapes.extend(let_shapes);
            ext_env.set_binding_regions(outer_binding);
            debug_assert!(
                let_repoints.is_empty(),
                "WI-20260827-EJ5F5: `PatternRole::Binder` must never rewrite",
            );
            if let Some(e) = binder_errors.into_iter().next() {
                results.push(Err(e));
                return;
            }
            if let Some(var_name) = extract_pattern_var_name(&pattern) {
                // The binder's alias of `value_path` was recorded where the pattern bound it.
                // If the value is a WRITTEN TYPE, record what `var_name` denotes, so a
                // later `t.m(…)` is the call the written `Sort[…].m(…)` makes
                // ([`denoted_sort_dot`]). A `Type` that is not written here — a call's
                // result, `let t = id_ty(Box[V = Int64])` — records nothing: the value
                // carries no head to read, and its dot is `Type`'s.
                //
                // The clear arm pairs the record as `clear_receiver_alias` pairs its
                // own, and no test drives it: a re-binding `let t = 1` mints a fresh
                // binder symbol, so this map, keyed by symbol, cannot collide today.
                // It is what keeps a stale denotation from resolving `t.m` in a sort
                // the current `t` has nothing to do with, should that freshness change.
                match value_node.as_expr() {
                    Some(Expr::TypeValue { .. }) => {
                        ext_env.bind_type_denotation(var_name, Rc::clone(&value_node))
                    }
                    _ => ext_env.clear_type_denotation(var_name),
                }
            }
            // WI-550 / proposal 050: the binding rule `let x = e ⟹ Γ ∪ { x ≡ e }`,
            // re-enabled now that a binder reference reads as its indexable
            // `var_ref(x)` term twin (WI-537) AND each binding site carries a
            // shadowing-correct fresh identity (WI-550) — so `let x = 0; let x = 1`
            // add `x₁ ≡ 0`, `x₂ ≡ 1` over DISTINCT symbols, and the inner body
            // references only `x₂`, never matching the stale `x₁ ≡ 0`: no Γ-retract
            // (the type-level `clear_receiver_alias` analog) is needed.
            //
            // Gated on a PURE value (`value_effects.is_empty()`): `x` denotes the
            // VALUE of `e`, so `x ≡ e` is a sound logical fact only when `e` is
            // referentially transparent — an effectful `let x = Cell.get(c)` could
            // re-read differently than `x`. A non-var (destructuring) pattern
            // contributes no single-binder equality here. Whichever pure form `e`
            // takes — a literal, a binder, a constructor, or a (pure) call/dot-call,
            // all of which `occ_head` indexes — enters Γ soundly; `assume` only
            // drops a genuinely `Opaque`-headed value (a lambda, a collection
            // literal, an `if`/`match` expression) losslessly.
            let body_flow = match extract_pattern_var_name(&pattern) {
                Some(var_name) if value_effects.is_empty() => {
                    let value_v = Value::Node(Rc::clone(&value_node));
                    let fact = binding_gamma_fact(kb, var_name, value_v, occ.span, occ.owner);
                    outer_flow.assume(kb, fact)
                }
                _ => outer_flow,
            };
            // WI-539 (proposal 050 "operation call" rule, `ensures` half): if the
            // value is a direct call bound to `var_name`, assume the callee's
            // postconditions into the body's Γ with `result ↦ var_name`. This is
            // the canonical Γ populator — `let y = op(); …` where `op ensures
            // neq(result, 0)` puts `neq(y, 0)` in Γ, discharging a later
            // `div(_, y)` guard with no branch test written. Not gated on the
            // purity above: a postcondition holds after the call regardless of
            // effects (the binding fact, in contrast, needs `e` referentially
            // transparent).
            let body_flow = match extract_pattern_var_name(&pattern) {
                Some(var_name) => assume_call_ensures(kb, body_flow, &value_node, var_name),
                None => body_flow,
            };
            work.push(TypeWorkOp::Build(TypeBuildFrame::LetFinal {
                occ,
                value_node,
                value_effects,
                pattern,
            }));
            // WI-537: the body's types come from the value result (`ext_env`),
            // its Γ from the let-site flow narrowed by the binding fact above.
            push_visit(
                work,
                body_occ,
                Env {
                    types: Rc::new(ext_env),
                    flow: body_flow,
                    typed_at: None,
                },
                body_expected,
                fuel,
            );
        }
        TypeBuildFrame::LetFinal {
            occ,
            value_node,
            value_effects,
            pattern,
        } => {
            let body_r = results.pop().expect("LetFinal: missing body result");
            let body_r = match body_r {
                Ok(r) => r,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            let effects = merge_effects(kb, &value_effects, &body_r.effects);
            // WI-283: reassemble the `Let` from [pattern, value, body]
            // (`for_each_child(Let)` order, WI-318 added pattern) so a
            // rewrite in any of them propagates. WI-803: the pattern is no longer
            // "passed through unchanged" — `bind_and_label_pattern` returned it
            // relabelled, and THAT is the one that has to land in the stored tree.
            let node = crate::kb::simp_rewrite::reassemble(
                &occ,
                &[Rc::clone(&pattern), value_node, Rc::clone(&body_r.node)],
            );
            results.push(Ok(TypeResult {
                ty: body_r.ty,
                env: body_r.env,
                effects,
                node,
            }));
        }
        TypeBuildFrame::MatchAfterScrutinee {
            occ,
            branches,
            outer_env,
            body_expected,
            fuel,
        } => {
            let scr_r = results
                .pop()
                .expect("MatchAfterScrutinee: missing scrutinee result");
            // WI-20260829-1SSXM — A SCRUTINEE THAT DID NOT TYPE FAILS THE MATCH, and it
            // is the LAST frame to learn that. Every other build frame propagates a child
            // failure (`LambdaBody` re-pushes it; `IfExpr` / `Apply` / `Constructor` run
            // their children through `collect_arg_errors`); this one used to read the
            // result through `.ok()` three times and never re-push the `Err`, which typed
            // the arms against no scrutinee type at all and — worse — put the
            // UN-REWRITTEN scrutinee node back into the stored tree. The whole match then
            // reported nothing and the program LOADED, so a `match find(rs, lambda r ->
            // r.nosuchfield) …` died at eval with `Internal("unhandled Expr variant")`,
            // which is not a `Raised` payload and so cannot be caught.
            //
            // The early return is safe exactly here: this frame has pushed no work and
            // drained no results yet (the arm-body `Visit`s and `MatchFinal` go on the
            // stack at the very bottom), so one `Err` is the match's single result and
            // the stack stays balanced — the same shape the `binder_error` /
            // `guard_error` short-circuits below already rely on.
            //
            // WI-342: the scrutinee's `ty` rides as a `Value` — the sort lookup and the
            // pattern env binding read it carrier-agnostically (no re-ground). WI-283:
            // `node` is the scrutinee as any `@[simp]` rewrite left it, which is what
            // `MatchFinal` reassembles the stored `Match` from. The scrutinee's own `env`
            // is deliberately not threaded (the branch envs extend `outer_env`), as it
            // was not before.
            let (scr_ty, mut scr_effects, scr_node) = match scr_r {
                Ok(TypeResult {
                    ty, effects, node, ..
                }) => (ty, effects, node),
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };

            // Coverage / exhaustiveness inputs are derived purely from
            // pattern terms, independent of body type-checks — compute
            // here so MatchFinal can run the check without re-walking.
            let mut covered_entities: Vec<Symbol> = Vec::new();
            let mut has_wildcard = false;
            // WI-803: relabelled branch patterns, in branch order.
            let mut branch_patterns: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(branches.len());
            // WI-20260827-EJ5F5: each arm's body and guard with references to the binders
            // the constructor rewrite REMOVED re-pointed at those constructors
            // ([`repoint_arm_binders`]). Both must be carried, and for the same reason
            // twice over: the body is what `push_visit` type-checks below, and the guard
            // is what pass 2 types and `reassemble_match` puts back into the stored tree
            // — a guard checked in one spelling and stored in another would pass the load
            // and then read an unbound name at eval. Same `Rc` as the written one on
            // every arm that rewrote nothing, which is every arm in the corpus today.
            let mut branch_bodies: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(branches.len());
            let mut branch_guards: Vec<Option<Rc<NodeOccurrence>>> =
                Vec::with_capacity(branches.len());
            // Constructors of the scrutinee sort. A bare `case red` parses as a
            // var_pattern (the name could be a binding or a nullary
            // constructor); recognizing it as a constructor needs the
            // candidate set. The scrutinee sort's own constructors are that
            // set — resolving against them replaces the removed global
            // short→qualified fallback the late lookup relied on.
            // WI-374: read the BASE sort through `sort_functor_of_view`, not
            // `extract_sort_ref_sym` — a parameterized scrutinee type
            // (`Option[T = Int64]`, now also produced by the let-annotation
            // rewrite) must resolve its constructor set exactly like a bare
            // one; the bare-ref-only read silently skipped it.
            let scrutinee_ctors: Vec<Symbol> = sort_functor_of_view(kb, &scr_ty)
                .map(|s| sort_constructor_syms(kb, s))
                .unwrap_or_default();
            let mut branch_envs: Vec<Env> = Vec::with_capacity(branches.len());
            // WI-537: the arm guard's effects (merged into the match's effects)
            // and the first guard type-error (short-circuits the match).
            let mut guard_effects: Vec<Value> = Vec::new();
            let mut guard_error: Option<TypeError> = None;
            // WI-794: the first arm-pattern binder whose written annotation contradicts
            // the scrutinee component it destructures (`case (a: String, b) -> …` over an
            // `(Int64, Int64)` scrutinee). Short-circuits the match exactly as
            // `guard_error` does, and is reported AHEAD of it: the binder types feed the
            // guard, so a contradicting annotation is the root cause of anything the
            // guard would go on to report.
            let mut binder_error: Option<TypeError> = None;
            // WI-20260827-EJ5F5 — TWO PASSES, and the split is the point. EVERY reader of
            // an arm pattern must read the one the rewrite produced, not the one the
            // author wrote, or the resolution has two answers again. Coverage and the Γ
            // facts used to run off `branch.pattern` while the matcher ran off the
            // rewritten one, and the disagreement showed exactly where the rewrite is
            // deepest: `case some(red)` stored `some(red())` yet emitted
            // `eq(s, some(var_ref(red)))` — a `var_ref` at a binder that no longer
            // exists — and gave later arms no `neq` although the arm had become ground.
            // Reading the rewritten pattern also means nothing here has to re-derive the
            // NESTED candidate set: `bind_and_label_pattern` already threaded each
            // position's type (through the scrutinee's substitution, which a second
            // derivation would have had to duplicate), and a rewritten sub-pattern is a
            // plain `Pattern::Constructor` every reader already handles.
            //
            // PASS 1 — rewrite each arm's pattern, extend its env, and re-point its body
            // and guard. Nothing here reads another arm.
            let mut branch_env_types: Vec<TypingEnv> = Vec::with_capacity(branches.len());
            // The scrutinee as a path, where it is one: each arm's binders alias it and read
            // the fields they take out at it.
            let scr_path = stable_receiver_path(kb, &scr_node)
                .map(|path| outer_env.canonicalize_receiver_path(path));
            // Proposal 050.1: each arm types a branch of its own, and its binders lie in the
            // scrutinee's regions where the scrutinee is no path.
            let scr_memory: Rc<[Region]> =
                value_regions(kb, &outer_env, &scr_node, Some(&scr_ty)).into();
            let fork = outer_env.new_fork();
            let arm_mark = outer_env.memory_mark();
            for branch in branches.iter() {
                let mut branch_env = (*outer_env).clone();
                branch_env.set_binding_regions(Some(Rc::clone(&scr_memory)));
                let mut branch_binder_errors = Vec::new();
                // The ONE refutable position — a bare name naming one of the scrutinee's
                // own nullary constructors is rewritten to that constructor here, which
                // is what makes the arm actually match it at run time and what lets
                // `folded_call_match` see disjoint arms.
                let mut repointed: Vec<(Symbol, Symbol)> = Vec::new();
                let mut arm_shapes = Vec::new();
                // WI-20260904-34J8Z: as at the `let`.
                let arm_scr_ty = match branch.pattern.as_pattern() {
                    Some(Pattern::Tuple { .. }) => solving.decided_for_pattern(kb, scr_ty.clone()),
                    _ => scr_ty.clone(),
                };
                let pattern = bind_and_label_pattern(
                    kb,
                    &mut branch_env,
                    &branch.pattern,
                    Some(arm_scr_ty),
                    scr_path.as_deref(),
                    PatternRole::MatchArm,
                    // WI-20261001-80ZV8: a scrutinee is a value.
                    BinderOf::Value,
                    &mut repointed,
                    // WI-20260904-50B2K: the seed. The scrutinee type is always present
                    // here, so the tuple arm answers from it and this is never read.
                    UnpinnedBinder::Unnameable,
                    &mut branch_binder_errors,
                    &mut arm_shapes,
                    None,
                );
                solving.shapes.extend(arm_shapes);
                branch_env.set_binding_regions(None);
                // WI-511: coverage reads the Pattern occurrence directly — no
                // `pattern_to_term` bridge. WI-20260827-EJ5F5: and it reads the REWRITTEN
                // one, so a resolved bare name reaches the `Constructor` arm rather than
                // being resolved a second time here.
                // WI-20260907-0QV5A: a GUARDED arm covers NOTHING — neither its
                // constructor nor, for a binder, the whole scrutinee. Its guard decides
                // at RUN TIME whether the arm is entered, so counting its pattern here
                // would let `case red | g -> …  case green -> …` pass exhaustiveness and
                // then raise `MatchFailed` on a `red` whose guard was false. The count
                // was RIGHT until that ticket — eval entered a guarded arm
                // unconditionally, so a guarded arm really did cover — and this is the
                // load-time twin of `eval/eval.rs::scan_match_arms`' fallthrough into
                // `raise_match_failed`. Same reading a written `: T` annotation already
                // gets (spec §"Nullary only, and at every depth": an annotated arm covers
                // nothing), for the same reason: what runs decides what covers.
                if branch.guard.is_none() {
                    collect_covered_entities(
                        kb,
                        &pattern,
                        &scrutinee_ctors,
                        &mut covered_entities,
                        &mut has_wildcard,
                    );
                }
                branch_patterns.push(pattern);
                // The rewrite removed those binders, so the arm's own text has to stop
                // naming them. Done HERE, before the guard is checked and before the body
                // is pushed, so both are checked in the form they will be STORED in.
                branch_bodies.push(repoint_arm_binders(&branch.body, &repointed));
                branch_guards.push(
                    branch
                        .guard
                        .as_ref()
                        .map(|g| repoint_arm_binders(g, &repointed)),
                );
                if binder_error.is_none() {
                    binder_error = branch_binder_errors.into_iter().next();
                }
                branch_env_types.push(branch_env);
            }
            // WI-537 / proposal 050 `match` rule: the per-arm pattern fact +
            // earlier-arm negations. Computed once over all arms (negations
            // accumulate across earlier arms) — which is why it cannot live inside
            // pass 1; the scrutinee value is the scrutinee occurrence, exactly as the
            // `if`-fork uses its condition.
            let scrutinee_value = Value::Node(Rc::clone(&scr_node));
            let arm_inputs: Vec<(Rc<NodeOccurrence>, bool)> = branch_patterns
                .iter()
                .zip(branches.iter())
                .map(|(p, b)| (Rc::clone(p), b.guard.is_some()))
                .collect();
            let arm_facts =
                match_arm_gamma_facts(kb, &scrutinee_value, &arm_inputs, &scrutinee_ctors);
            // PASS 2 — the per-arm Γ and its guard, both of which need pass 1 finished.
            for (arm, ((branch_env, branch_guard), facts)) in branch_env_types
                .into_iter()
                .zip(branch_guards.iter_mut())
                .zip(arm_facts.into_iter())
                .enumerate()
            {
                // Arm Γ = the outer Γ + this arm's pattern fact + earlier-arm
                // negations (+ the guard predicate below). `assume` is a set, so
                // a fact `view_is_indexable` rejects (an `Opaque`-headed
                // scrutinee/value) is dropped losslessly. Proposal 050.1: the arm is a
                // branch of its own ([`FlowEnv::in_branch`]).
                let mut arm_flow = outer_env.flow.in_branch(fork, arm, arm_mark);
                for fact in facts {
                    arm_flow = arm_flow.assume(kb, fact);
                }
                // WI-537: type-check the arm guard (it was dropped at parse→IR
                // before WI-537, so never visited) under the arm's type env — pattern
                // vars are in scope — and narrow the arm Γ with the guard
                // predicate. No `Bool` hint (matching how `if` treats its
                // condition); the visit catches real errors in the guard.
                // WI-20260829-1SSXM: the `scr_ty.is_some()` half of this gate is GONE
                // with the swallow — it skipped the guard visit when the scrutinee
                // didn't type, to keep pattern vars typed as nothing from producing
                // cascading noise. That case no longer reaches here at all: the frame
                // returns the scrutinee's own `Err` above.
                // The guard as it is checked; what typing makes of it takes its slot.
                let checked_guard = branch_guard.clone();
                let mut with_sets = None;
                if let Some(g) = &checked_guard {
                    if guard_error.is_none() {
                        // WI-657(9): reuse the gate build_type already holds.
                        // WI-K88TN: under `arm_flow`, NOT an empty Γ. The arm's Γ is
                        // the outer one (which carries the enclosing operation's own
                        // preconditions) plus this arm's pattern facts; the guard
                        // predicate itself is assumed only AFTER this check, since a
                        // guard may not discharge itself.
                        match type_check_node_gated_in_gamma(
                            kb,
                            &branch_env,
                            g,
                            None,
                            simp_enabled,
                            simp_rids,
                            arm_flow.clone(),
                        ) {
                            Ok(r) => {
                                merge_effects_into(kb, &mut guard_effects, &r.effects);
                                // WI-20260824-Q0093: and its DESTINATION — the `if`
                                // condition's twin, through the one predicate. The
                                // comment above ("No `Bool` hint") is still true and is
                                // still not a check; this is the check.
                                guard_error = boolean_position_error(
                                    kb,
                                    &r.ty,
                                    Some(g),
                                    Some(g.span.span),
                                    "match",
                                    "guard",
                                );
                                // THE GUARD IS STORED AS IT WAS TYPED. What typing it
                                // rewrote — a call a `@[simp]` equation defines, a dot
                                // resolved to its operation — is the guard the arm runs;
                                // the written one, put back, ran the call no equation had
                                // replaced and died `OperationBodyMissing` on a program
                                // that loaded clean, where the same call in the arm's
                                // body, or in an `if` condition, ran.
                                *branch_guard = Some(Rc::clone(&r.node));
                                with_sets = condition_with_its_sets(kb, g, Some(&r));
                            }
                            Err(e) => guard_error = Some(e),
                        }
                    }
                    arm_flow = arm_flow.assume(kb, Value::Node(Rc::clone(g)));
                    if let Some(fact) = with_sets {
                        arm_flow = arm_flow.assume(kb, fact);
                    }
                }
                branch_envs.push(Env {
                    types: Rc::new(branch_env),
                    flow: arm_flow,
                    typed_at: None,
                });
            }
            // A guard that doesn't type-check fails the whole match (the
            // scrutinee result was already popped, so one Err is the match's
            // single result — no MatchFinal / body visits).
            if let Some(e) = binder_error {
                results.push(Err(e));
                return;
            }
            if let Some(e) = guard_error {
                results.push(Err(e));
                return;
            }
            // WI-657(8): fold the guard effects into the owned scrutinee row in place.
            merge_effects_into(kb, &mut scr_effects, &guard_effects);

            let branch_count = branches.len();
            // Materialize Visit envs first (clone from branch_envs),
            // then move branch_envs into the MatchFinal frame.
            let visit_envs: Vec<Env> = branch_envs.iter().cloned().collect();
            work.push(TypeWorkOp::Build(TypeBuildFrame::MatchFinal {
                occ,
                scr_node,
                scr_effects,
                branch_envs,
                branch_count,
                outer_env,
                scr_ty,
                covered_entities,
                has_wildcard,
                branch_patterns,
                branch_guards,
                body_expected: body_expected.clone(),
            }));
            for (body, env) in branch_bodies.iter().zip(visit_envs.into_iter()).rev() {
                push_visit(work, Rc::clone(body), env, body_expected.clone(), fuel);
            }
        }
        TypeBuildFrame::MatchFinal {
            occ,
            scr_node,
            scr_effects,
            branch_envs,
            branch_count,
            outer_env,
            scr_ty,
            covered_entities,
            has_wildcard,
            branch_patterns,
            branch_guards,
            body_expected,
        } => {
            let drain_start = results.len() - branch_count;
            let branch_results: Vec<Result<TypeResult, TypeError>> =
                results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(branch_results.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble the `Match` from the (rewritten) scrutinee
            // and branch bodies (guards re-read from `occ`, unchanged) before
            // `branch_results` is consumed below.
            let node = reassemble_match(
                &occ,
                &scr_node,
                &branch_patterns,
                &branch_guards,
                &branch_results,
            );
            let mut effects = scr_effects;
            // WI-342: branch types are carrier-agnostic `Value`s — a branch may be
            // a `Value::Node` lambda arrow; the join carries it (no re-grounding).
            let mut branch_tys: Vec<(Value, Option<Span>, Option<Rc<NodeOccurrence>>)> =
                Vec::with_capacity(branch_count);
            for (i, body_r) in branch_results.into_iter().enumerate() {
                let body_r = body_r.expect("aggregator");
                branch_tys.push((
                    body_r.ty.clone(),
                    Some(body_r.node.span.span),
                    Some(Rc::clone(&body_r.node)),
                ));
                // Filter effects against this branch's locals so
                // pattern-bound resources don't leak past the case
                // arm (their bindings live only inside the branch).
                let branch_external = charge_local_writes(
                    kb,
                    &branch_envs[i].types,
                    &branch_envs[i].flow.branch,
                    ScopeEnd::Arm,
                    branch_envs[i].flow.scope_mark,
                    &body_r.effects,
                );
                merge_effects_into(kb, &mut effects, &branch_external);
            }

            // WI-287: the match's result type accounts for *every* branch,
            // not just branch 0. In checked mode (an expected type flowed
            // in) each branch must conform to it; in synthesis mode the
            // result is the join (a common supertype) of the branch types,
            // and branches with no common supertype are a type error rather
            // than being silently typed as branch 0.
            let result_ty: Value =
                match compute_branch_join_type(kb, &branch_tys, body_expected, "match") {
                    Ok(ty) => ty,
                    Err(e) => {
                        results.push(Err(e));
                        return;
                    }
                };
            // An arm whose call left a slot open is said by the join ([`HeldCall`]).
            if let Err(e) = say_held_arms(kb, solving, &branch_tys, &result_ty) {
                results.push(Err(e));
                return;
            }

            let mut result_env = (*outer_env).clone();
            if !has_wildcard {
                // WI-374: base sort via `sort_functor_of_view` so a
                // PARAMETERIZED scrutinee keeps its exhaustiveness check
                // (the bare-ref-only read silently skipped it).
                if let Some(sort_sym) = sort_functor_of_view(kb, &scr_ty) {
                    if kb.sort_kind(sort_sym) == Some(SortKind::Enum) {
                        let all_entities = sort_constructor_syms(kb, sort_sym);
                        let missing: Vec<String> = all_entities
                            .iter()
                            .filter(|e| {
                                // WI-672: `covered_entities` are now resolved scrutinee
                                // ctors (via `pattern_var_ctor_sym` / `resolve_pattern_ctor`),
                                // so compare by canonical identity, not `same_symbol`.
                                !covered_entities
                                    .iter()
                                    .any(|c| same_sort_canonical(kb, *c, **e))
                            })
                            .map(|s| kb.local_name_of(*s).to_string())
                            .collect();
                        if !missing.is_empty() {
                            let sort_name = kb.local_name_of(sort_sym);
                            result_env.diagnostics.push(format!(
                                "non-exhaustive match on {}: missing {}",
                                sort_name,
                                missing.join(", ")
                            ));
                        }
                    }
                }
            }
            results.push(Ok(TypeResult {
                ty: result_ty,
                env: result_env,
                effects,
                node,
            }));
        }
        TypeBuildFrame::LambdaBody {
            occ,
            param_type,
            outer_env,
            binder_error,
            param,
            memory_mark,
            shape_mark,
        } => {
            let body_r = results.pop().expect("LambdaBody: missing body result");
            // WI-794: a contradicting binder annotation is reported ahead of any body
            // error. The body was typed with the binder bound to the CONTEXT type, so
            // when both fire the body's complaint is a CONSEQUENCE of the false
            // annotation (WI-517's `needs_str(a)` fixture is exactly this shape) —
            // reporting the annotation points at the line the user has to change. The
            // body result is popped first either way, keeping the stack balanced.
            if let Some(e) = binder_error {
                results.push(Err(e));
                return;
            }
            // Build arrow(param, result, effects) type term. `param_type`
            // is the exact type the param was bound to in the body env
            // (see the `Expr::Lambda` visit case), so the arrow's param
            // slot and the body's view of the param agree.
            let body_ty: Value = body_r
                .as_ref()
                .ok()
                .map(|r| r.ty.clone())
                .unwrap_or_else(|| {
                    let fresh = kb.intern("?result");
                    Value::term(kb.make_type_var(fresh))
                });
            let body_effects = body_r
                .as_ref()
                .ok()
                .map(|r| r.effects.clone())
                .unwrap_or_default();
            // Proposal 050.1 §3: a lambda's body is a scope too — its row names only its own
            // parameters and what is in scope where it is written, so a write through a name
            // bound inside the body is charged where that name's memory lies.
            let body_effects = charge_local_writes(
                kb,
                &outer_env.types,
                &outer_env.flow.branch,
                ScopeEnd::Arm,
                memory_mark,
                &body_effects,
            );
            // WI-470: the lambda's arrow type is minted as an occurrence
            // (`Value::Node`, occurrence-primary). A denoted-bearing child (a
            // `Modify[c]` body effect) is CARRIED as a poisoned child rather than
            // re-grounded; a ground child rides as `TypeChild::Interned`. The
            // op-boundary return check compares it cross-carrier via `TermView`.
            // WI-20260904-50B2K part (c) — THE ARROW REFLECTS WHAT THE BODY SOLVED.
            //
            // `param_type` is the value minted at VISIT time, before the body ran, so an
            // un-annotated binder's arrow said `?param` however thoroughly the body had
            // pinned it — and `TypeResult` carries no substitution to correct it with.
            // The body's calls DO solve it (measured: `let f = lambda v -> twice(v)` binds
            // `?param` to `Int64` inside `twice`'s own σ); `body_solutions` is where that
            // now lands, and this is the first reader of it.
            //
            // `resolve_type_deep_value` replaces exactly the variables this walk has
            // solved and leaves every other one alone. THAT IS NOT ITSELF A SCOPING RULE,
            // and the first cut treated it as one — "a callee's variable is not IN
            // `param_type`" constrains the σ's DOMAIN and says nothing about its RANGE, so
            // a binding `?param := ?T_callee` substituted a callee variable straight into
            // the arrow. The gate lives on the WRITING side now
            // ([`report_call_solutions`]); this read is a plain resolution again.
            //
            // A BINDER THE BODY DID NOT PIN IS UNCHANGED, which is the case part (c)'s
            // generalization is for — it stays a variable here and has no ∀ to live in
            // yet.
            // BOTH HALVES, AND THE EFFECTS — resolving only the domain SPLITS a variable
            // occurring in both, and the split is a WRONG ACCEPT rather than a lost
            // refusal. /code-review drove it: `lambda v -> (a: twice(v), b: v)` against a
            // declared `B = (a: Int64, b: String)` LOADED, because once the domain was
            // `Int64` the codomain's still-raw `??param` no longer conflicted and the
            // op-return's declaration-solve bound it to `String`. This is the invariant
            // the frame's own comment above states ("the arrow's param slot and the body's
            // view of the param agree"); Path 1's rule is the precedent — resolve the
            // return type AND the effect row, "or one call reports two states of one σ".
            let param_type = resolve_type_deep_value(kb, &solving.solved, &param_type);
            let body_ty = resolve_type_deep_value(kb, &solving.solved, &body_ty);
            // WI-20260904-34J8Z: and the tuple shapes this lambda's patterns recorded, read the
            // same way and kept so ([`WalkSolutions::freeze_shapes`]).
            solving.freeze_shapes(kb, shape_mark);
            let body_effects: Vec<Value> = body_effects
                .into_iter()
                .map(|e| resolve_type_deep_value(kb, &solving.solved, &e))
                .collect();
            // The lambda's own binders, which its arrow records where its type names one, so a
            // label over one is read as its position wherever the value goes.
            let binders = lambda_binder_slots(&param);
            let fn_ty = make_arrow_value(
                kb,
                &param_type,
                &body_ty,
                &body_effects,
                &binders,
                occ.span,
                occ.owner,
            );
            // WI-20260904-50B2K part (c) — GENERALIZATION IS NOT HERE, AND THE FIRST CUT
            // PUT IT HERE. Quantifying at every LAMBDA gives a ∀ to a lambda written
            // DIRECTLY in an argument slot, where no reader eliminates it: measured,
            // `addI(a: lambda x -> x + x, b: 1)` against `addI(a: Int64, b: Int64)` LOADED —
            // a function value in an `Int64` slot — while its requirement-free twin
            // `lambda x -> x` was correctly refused, which is what isolates the ∀ as the
            // cause. `validate_arg_against_param` has no arm for a `PolyType` and
            // `type_head_is_callable` answers `false` for one, so nothing objected.
            //
            // THE STANDARD RULE GENERALIZES AT THE `let`, NOT AT THE LAMBDA, and moving it
            // there fixes this BY CONSTRUCTION rather than by teaching every consumer to
            // eliminate: a lambda in an argument position simply keeps its arrow and is
            // checked as one. See `WalkSolutions::generalize_at_binding`, now the only
            // producer — which also makes the wrong-frame capture defect (review finding 20)
            // structurally impossible, since there is one frame. /code-review found it.
            // Creating a lambda is itself pure — body effects live in the type.
            // If the body itself errored, propagate that error rather than
            // synthesizing a lambda over an ill-typed body.
            match body_r {
                // WI-283: reassemble the lambda from its [param, body]
                // (WI-318 added param) so a `@[simp]` rewrite in either
                // propagates up. WI-803: the param is NO LONGER passed through
                // unchanged — the frame carries the relabelled one, and a lambda
                // rebuilt from `occ`'s written param would drop the labels and
                // silently destructure by slot again.
                Ok(ref r) => {
                    let node = crate::kb::simp_rewrite::reassemble(
                        &occ,
                        &[Rc::clone(&param), Rc::clone(&r.node)],
                    );
                    results.push(Ok(TypeResult {
                        ty: fn_ty,
                        env: unwrap_env(outer_env),
                        effects: Vec::new(),
                        node,
                    }))
                }
                Err(e) => results.push(Err(e)),
            }
        }
        TypeBuildFrame::IfBranches {
            condition,
            then_branch,
            else_branch,
            env,
            expected,
            fuel,
        } => {
            // WI-537 / proposal 050: fork Γ at the branch — the then-branch
            // assumes the condition, the else-branch its negation — so a guard
            // refutable from the flow (`if neq(b, 0) then div(a, b)`) finds the
            // fact in its env's Γ. The condition rides as a carrier-agnostic
            // `Value::Node` goal ("start raw", open Q A); it is read only by
            // the resolver bridge (WI-067 discharge), so narrowing is additive
            // — the branches' *types/effects* are unchanged from before.
            let typed = results.last().and_then(|r| r.as_ref().ok());
            let with_sets = condition_with_its_sets(kb, &condition, typed);
            let mut then_flow = env.flow.clone();
            let mut else_flow = env.flow.clone();
            for cond_fact in std::iter::once(Value::Node(condition)).chain(with_sets) {
                then_flow = then_flow.assume(kb, cond_fact.clone());
                if let Some(is_true) = variable_condition_is(kb, &cond_fact, true) {
                    then_flow = then_flow.assume(kb, is_true);
                }
                if let Some(neg) = negate_goal(kb, &cond_fact) {
                    else_flow = else_flow.assume(kb, neg);
                }
                if let Some(is_false) = variable_condition_is(kb, &cond_fact, false) {
                    else_flow = else_flow.assume(kb, is_false);
                }
            }
            // Proposal 050.1: each branch is an arm of a fork of its own, so a connection a
            // store makes in one is not read in the other ([`FlowEnv::in_branch`]).
            let fork = env.types.new_fork();
            // An `if` binds nothing of its own, so its branches keep the enclosing scope's mark.
            let mark = env.flow.scope_mark;
            let then_env = env.with_flow(then_flow.in_branch(fork, 0, mark));
            let else_env = env.with_flow(else_flow.in_branch(fork, 1, mark));
            // Both branches share the if's `expected` (WI-270), now under their narrowed Γ.
            push_visit(work, else_branch, else_env, expected.clone(), fuel);
            push_visit(work, then_branch, then_env, expected, fuel);
        }
        TypeBuildFrame::IfExpr { occ, env, expected } => {
            // Children drained in [condition, then, else] order.
            let drain_start = results.len() - 3;
            let group: Vec<Result<TypeResult, TypeError>> = results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(group.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble from [cond, then, else] (before consuming
            // `group`) so a `@[simp]` rewrite inside a branch propagates up.
            let node = reassemble_group(&occ, &group);
            let mut it = group.into_iter().map(|r| r.expect("aggregator"));
            let cond_r = it.next().unwrap();
            let then_r = it.next().unwrap();
            let else_r = it.next().unwrap();
            // WI-20260824-Q0093: the condition's DESTINATION, which nothing checked — see
            // [`boolean_position_error`] for what that admitted and for the control that
            // says it was never a type-value question. Reported ahead of the branch join,
            // which would otherwise answer about the arms while the condition is the thing
            // that is wrong.
            if let Some(e) = boolean_position_error(
                kb,
                &cond_r.ty,
                Some(&cond_r.node),
                Some(cond_r.node.span.span),
                "if",
                "condition",
            ) {
                results.push(Err(e));
                return;
            }
            let mut effects = Vec::new();
            merge_effects_into(kb, &mut effects, &cond_r.effects);
            merge_effects_into(kb, &mut effects, &then_r.effects);
            merge_effects_into(kb, &mut effects, &else_r.effects);
            // WI-287: the if's type is the join of both branches (checked
            // against `expected` when present), not just the then-branch
            // type — an `if` with incompatible arms is otherwise silently
            // typed as its then-branch.
            // WI-342: branch types are carrier-agnostic `Value`s (a branch may be
            // a `Value::Node` lambda arrow); the join carries it (no re-grounding).
            let branch_tys = [
                (
                    then_r.ty.clone(),
                    Some(then_r.node.span.span),
                    Some(Rc::clone(&then_r.node)),
                ),
                (
                    else_r.ty.clone(),
                    Some(else_r.node.span.span),
                    Some(Rc::clone(&else_r.node)),
                ),
            ];
            let ty: Value = match compute_branch_join_type(kb, &branch_tys, expected, "if") {
                Ok(ty) => ty,
                Err(e) => {
                    results.push(Err(e));
                    return;
                }
            };
            // An arm whose call left a slot open is said by the join ([`HeldCall`]).
            if let Err(e) = say_held_arms(kb, solving, &branch_tys, &ty) {
                results.push(Err(e));
                return;
            }
            results.push(Ok(TypeResult {
                ty,
                env: unwrap_types(env),
                effects,
                node,
            }));
        }
        TypeBuildFrame::ProofDischarge {
            target,
            derivation,
            has_conclude,
            body,
            env,
            expected,
            fuel,
        } => {
            // Built only for `derivation`: building the goal interns its term twin into the
            // hash-consed store for the KB's lifetime (CLAUDE.md — transient terms are
            // deliberately not interned). The conclusion is read as typed: the occurrence the
            // proof's body will hold, its calls classified. One that does not type is proved
            // of nothing; its error reaches `ProofStmt`.
            let goal = match (derivation, has_conclude) {
                (false, _) => None,
                (true, false) => Some(in_body_proof_goal(kb, target, None)),
                (true, true) => match results.last() {
                    Some(Ok(r)) => {
                        let typed = Rc::clone(&r.node);
                        Some(in_body_proof_goal(kb, target, Some(&typed)))
                    }
                    _ => None,
                },
            };
            let body_env = match goal.filter(|goal| prove_from_gamma(kb, &env.flow, goal)) {
                Some(goal) => env.with_flow(env.flow.assume(kb, goal)),
                None => env,
            };
            push_visit(work, body, body_env, expected, fuel);
        }
        TypeBuildFrame::ProofStmt {
            occ,
            env,
            has_conclude,
        } => {
            // WI-538: children drained in [conclude?, body] order.
            let n = if has_conclude { 2 } else { 1 };
            let drain_start = results.len() - n;
            let group: Vec<Result<TypeResult, TypeError>> = results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(group.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble so a `@[simp]` rewrite inside the goal or
            // body propagates up.
            let node = reassemble_group(&occ, &group);
            let mut it = group.into_iter().map(|r| r.expect("aggregator"));
            let (conclude_r, body_r) = if has_conclude {
                let c = it.next().unwrap();
                let b = it.next().unwrap();
                (Some(c), b)
            } else {
                (None, it.next().unwrap())
            };
            let mut effects = Vec::new();
            if let Some(cr) = &conclude_r {
                merge_effects_into(kb, &mut effects, &cr.effects);
            }
            merge_effects_into(kb, &mut effects, &body_r.effects);
            // The proof is transparent to types: its type is the
            // continuation's.
            let ty = body_r.ty.clone();
            results.push(Ok(TypeResult {
                ty,
                env: unwrap_types(env),
                effects,
                node,
            }));
        }
        TypeBuildFrame::ListLit {
            occ,
            env,
            element_hint,
            count,
        } => {
            let drain_start = results.len() - count;
            let group: Vec<Result<TypeResult, TypeError>> = results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(group.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble from the (possibly-rewritten) elements.
            let node = reassemble_group(&occ, &group);
            let (span, owner) = (occ.span, occ.owner);
            // WI-20260826-7JDWY: the element type, and the CHECK of the elements against a
            // hint, are [`seq_literal_element_type`] — shared with the `SetLit` frame and
            // with the constructor carrier a source `[…]` actually arrives on.
            let (t_val, effects) =
                match seq_literal_element_type(kb, SeqLiteral::List, element_hint, &group) {
                    Ok(v) => v,
                    Err(e) => {
                        results.push(Err(e));
                        return;
                    }
                };
            let list_type = seq_literal_type(kb, SeqLiteral::List, t_val, span, owner);
            results.push(Ok(TypeResult {
                ty: list_type,
                env: unwrap_types(env),
                effects,
                node,
            }));
        }
        TypeBuildFrame::SetLit {
            occ,
            env,
            element_hint,
            count,
        } => {
            let drain_start = results.len() - count;
            let group: Vec<Result<TypeResult, TypeError>> = results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(group.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble from the (possibly-rewritten) elements.
            let node = reassemble_group(&occ, &group);
            let (span, owner) = (occ.span, occ.owner);
            // WI-20260826-7JDWY: as the `ListLit` frame above — one owner for both surfaces.
            let (t_val, effects) =
                match seq_literal_element_type(kb, SeqLiteral::Set, element_hint, &group) {
                    Ok(v) => v,
                    Err(e) => {
                        results.push(Err(e));
                        return;
                    }
                };
            let set_type = seq_literal_type(kb, SeqLiteral::Set, t_val, span, owner);
            results.push(Ok(TypeResult {
                ty: set_type,
                env: unwrap_types(env),
                effects,
                node,
            }));
        }
        TypeBuildFrame::TupleLit {
            occ,
            env,
            pos_count,
            named_names,
        } => {
            let total = pos_count + named_names.len();
            let drain_start = results.len() - total;
            let group: Vec<Result<TypeResult, TypeError>> = results.drain(drain_start..).collect();
            if let Err(e) = collect_arg_errors(group.iter()) {
                results.push(Err(e));
                return;
            }
            // WI-283: reassemble from [positional…, named…] elements.
            let node = reassemble_group(&occ, &group);
            let (span, owner) = (occ.span, occ.owner);
            let mut effects = Vec::new();
            // WI-342: keep field types carrier-agnostic so a `Value::Node` field
            // (a tuple element that is an effectful lambda) is CARRIED, not re-grounded.
            let mut field_types: Vec<(Symbol, Value)> = Vec::new();
            let mut it = group.into_iter();
            for i in 0..pos_count {
                let r = it.next().unwrap().expect("aggregator");
                // WI-355: positional field names are 1-based `_1`, `_2`, … (spec
                // §4.5), matching the type surface (`convert.rs`) and arrow params.
                // WI-788: that match is what lets a POSITIONAL literal's type relate
                // to a positional tuple type or a multi-param arrow — slot by slot
                // with the names agreeing, `_N` to `_N`. It no longer bridges to a
                // NAMED param (`_1` does not relate to `a`), which is deliberate:
                // proposal 004 rule 4 makes those different types. Eval/patterns
                // treat `_N` positionally, so the base is invisible to them.
                let field_name = kb.intern(&positional_label(i));
                field_types.push((field_name, r.ty.clone()));
                merge_effects_into(kb, &mut effects, &r.effects);
            }
            for name in named_names {
                let r = it.next().unwrap().expect("aggregator");
                field_types.push((name, r.ty.clone()));
                merge_effects_into(kb, &mut effects, &r.effects);
            }
            let tuple_type = named_tuple_value(kb, &field_types, span, owner);
            results.push(Ok(TypeResult {
                ty: tuple_type,
                env: unwrap_types(env),
                effects,
                node,
            }));
        }
    }
}

/// Attach a call-site `CallClass` to its NodeOccurrence's `RefCell`
/// — the canonical channel for downstream consumers post-WI-251.
/// `req_insertion::run` walks `kb.op_bodies` and reads the
/// classification off each Apply NodeOccurrence; eval reads it
/// directly from the same RefCell at dispatch time.
pub(super) fn classify(_kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>, class: CallClass) {
    occ.set_classification(class);
}

/// Tag a concrete-dispatch call site: `ConcreteApplyWithin` when the impl's own
/// sort declares `requires` (its dict must thread at eval), else a plain `PinNow`.
/// The shared tail of every concrete spec-op dispatch arm — the carrier-override
/// (WI-444), HK instance-fact (WI-453), unqualified-concrete-carrier (WI-606), and
/// `Unique` arms — which differ only in the impl symbol and whether a `resolved_-
/// tree` was resolved (`None` except on the `Unique` arm). `dispatch_dict` is
/// `None` for a SAME-SORT call (the callee inherits the caller's frame
/// requirements at eval) and for a `resolved_tree`-less arm; WI-829 sets it for a
/// CROSS-SORT call that CONSTRUCTS a dictionary (the resolved tree emitted AS the
/// dict via `emit_tree_as_projection`, since eval threads `dispatch_dict`, not the
/// diagnostic-only `resolved_tree`). The WI-415 compile-built dict is the
/// Direct-call (non-spec-op) dual.
pub(crate) fn classify_pin_or_apply_within(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    impl_op: Symbol,
    enclosing_sort: Option<Symbol>,
    resolved_tree: Option<ResolvedRequiresNode>,
    // WI-822 LEG 1: the call-site context the OP-SCOPED half of the callee's frame is
    // built from — the per-call substitution that pins its elements, the caller's own
    // chain a forward reads, its rigids, and the call's selections. `None` at the
    // arms that have no substitution in hand; those supply no op slots, so a callee
    // that reads one raises at the read rather than being handed a wrong dictionary.
    op_supply: Option<&OpSupplyCtx<'_>>,
    // WI-1091: `Err` for the ONE absence in the op half that is a verdict rather than a
    // gap — a TIE, which no other pass will ever report (058 tier 3 admits the pair on
    // purpose). Every other unprojectable slot still classifies with the slot absent.
) -> Result<(), TypeError> {
    let impl_sort = impl_parent_of_op(kb, impl_op);
    let needs_reqs = impl_sort.is_some() && op_reads_requirement_slots(kb, impl_op);
    // WI-822 LEG 1: an operation whose OWN `requires` names slots needs the
    // requirements channel too, even when its sort declares none — that is the
    // `Holder.probe requires Zeroable[HT]` shape, which used to be `PinNow` and
    // therefore had no channel at all.
    // WI-20260921-28TAT: STAMPED, not folded into the class below. This build used to
    // feed `ConcreteApplyWithin`'s `op_dicts` field and was DISCARDED on the `PinNow`
    // arm; the stamp is read on every apply route, so a pinned callee with an op-scoped
    // clause now gets its evidence too.
    if let Some(ctx) = op_supply {
        // The call was written for `fn_sym`, and its substitution and selections are in
        // that operation's parameters and names. A member it is handed to reads its own
        // requirements in its own ([`call_at_member`]).
        let at_member = (impl_op != fn_sym)
            .then(|| call_at_member(kb, ctx.subst, ctx.selected, fn_sym, impl_op))
            .flatten();
        let (subst, selected) = match &at_member {
            Some((subst, selected)) => (subst, selected.as_slice()),
            None => (ctx.subst, ctx.selected),
        };
        stamp_op_scoped_dicts(
            kb,
            occ,
            subst,
            impl_op,
            ctx.caller_requires,
            ctx.param_rigids,
            selected,
            OpSlotParkSite::for_call(kb, impl_op, ctx.enclosing_op, Some(occ.span.span), occ.span.source),
            ctx.param_arg_types,
            ctx.held,
            Some(occ.span.span),
            RequirementUse::Call,
        )?;
    }
    // WI-822 LEG 1: … but only where there IS a parent to name as the callee's
    // `callee_spec_sort`. `needs_reqs` implied `impl_sort.is_some()`; `has_op_slots` is
    // read off the operation alone and does not, so an operation with no resolvable
    // parent and a `requires` of its own would have panicked the `unwrap` below.
    let has_op_slots = impl_sort.is_some() && !op_requires_chain_rc(kb, impl_op).is_empty();
    // WI-20260921-R10KC — …OR THE TREE PINS A PROVIDER THE CALLEE'S OWN PARENT IS NOT,
    // which is the case the two tests above cannot see: the dictionary is then the
    // callee's DISPATCH ENVIRONMENT rather than a source of its own named slots, and a
    // callee that reads no slot of its own still resolves a body-less SIBLING out of it
    // (`Dictionary.resolveOp` — `dispatch_via_sort_ops_table` plus
    // [`Interpreter::expand_dispatching_dict`] in eval).
    //
    // THE SHAPE, and it is why the two tests above are blind to it: a spec that declares
    // NO `requires` of its own, whose DEFAULT BODY calls a body-less member. `needs_reqs`
    // counts only [`op_owner_dict_entries`] — the SPEC half — so it is 0, the class was
    // `PinNow`, and the instance the defaulted fall-through arm had just resolved
    // (`Dictionary(<the carrier's own requires>, impl: carrier)`, whose PROVIDER half
    // `dict_layout` reserves) was dropped on this line. The body then reached the
    // carrier's member by VALUE, and a value carries its sort and none of its type
    // parameters — so a named requirement slot chosen at construction could not be
    // recovered and the dispatch was refused. Both routes find the same implementation;
    // only this one brings the evidence.
    //
    // GATED BY [`dictionary_covers_target`] — ASKED OF THE OP EVAL WILL ENTER, which is
    // not `impl_op`. A first cut asked it of `impl_op` with `spec := impl_parent_of_op(
    // impl_op)`, and /code-review showed that is a TAUTOLOGY: that function's own first
    // line is `impl_parent_of_op(target)`, so `owner == spec` and `slots_for` always takes
    // the self branch; and its `names.is_empty()` early return is the very reader
    // `needs_reqs` already consulted, so it could only ever answer `true` on the branch
    // where this disjunct decides anything. The guard described below did not exist.
    //
    // WHAT IT GUARDS, now that it does: eval resolves the dictionary's OWN member for this
    // op (`dispatch_via_sort_ops_table` → `resolve_op_target(provider, fn_sym)`), and that
    // can land on a THIRD sort — `FiniteCollection.filter` at a carrier that INHERITS
    // `filter` from `Iterable`. A dictionary laid out for `(spec, provider)` carries
    // nothing for such an owner, so handing it one is `expand_dispatching_dict`'s WI-857
    // raise deferred to run time. Such a call keeps the `PinNow` it has today.
    //
    // THE SPEC IS THE DISPATCHED ONE, not the callee's parent — `dispatch_spec_of_op`'s
    // collapse, so this reader and `expand_dispatching_dict`'s agree about the layout
    // (WI-866 gave that question one owner precisely so two readers could not drift).
    //
    // THIS ALSO NARROWS THE BLAST RADIUS, which the tautology did not: `threads_instance`
    // is reached at every arm that resolves a tree, including WI-1093's supplier-pinned
    // one, whose own doc records that the `impl_op`/tree pairing is UNGUARDED and
    // "examined and NOT driven". Where the two diverge the layout no longer covers the
    // resolved member, so the promotion declines instead of selecting on the divergence.
    //
    // AND NOT WHERE THE CALLEE WOULD INHERIT ANYWAY. `dispatch_dict` is `None` on the
    // same-sort arm below, so promoting there would NOT thread the instance — it would
    // hand the callee the CALLER's frame, which is the unguarded frame inheritance WI-456
    // backed out, reached by a class promotion instead of a frame read. The promotion
    // fails its own purpose there, so it declines: `PinNow` is what such a call has today.
    // Read with `same_sort_canonical`, unlike the `inherits` test below, because two
    // interned copies of one sort are one sort for this question (WI-864).
    // A provider that gives the operation no single implementation (WI-20261025-ZAWX9) is
    // refused here, where the call is typed: eval would refuse the same dispatch at the call.
    // NO PROGRAM REACHES THE REFUSAL, argued and measured (its back-out fails no row): every
    // arm that hands this a defaulted spec operation with a resolved instance asked the same
    // resolution first and refused there (`defaulted_call_target`), and a supplier the typer
    // pinned is no defaulted operation the provider supplies twice. It is the loud form of
    // an answer that would otherwise be read as "do not thread".
    let threads_instance_at = impl_sort
        .filter(|&parent| !enclosing_sort.is_some_and(|encl| same_sort_canonical(kb, parent, encl)))
        .and_then(|parent| {
            let tree = resolved_tree.as_ref()?;
            let provider = tree.impl_sort().filter(|&p| !same_sort_canonical(kb, p, parent))?;
            Some((tree, provider))
        });
    let threads_instance = match threads_instance_at {
        Some((tree, provider)) => {
            let spec = dispatch_spec_of_op(kb, fn_sym).or_provider(provider);
            let entered = resolve_op_target_at(kb, provider, impl_op, tree_application(kb, tree).as_ref())
                .map_err(|refusal| refusal.type_error(kb, fn_sym, Some(occ.span.span)))?;
            dictionary_covers_target(kb, spec, provider, entered)
        }
        None => false,
    };
    let third_sort_dict = third_sort_member_dict(
        kb,
        occ,
        fn_sym,
        impl_op,
        enclosing_sort,
        resolved_tree.as_ref(),
        op_supply,
    )?;
    let class = if let Some(dict) = third_sort_dict {
        CallClass::ConcreteApplyWithin {
            fn_target_sym: impl_op,
            callee_spec_sort: impl_sort.expect("a member with a frame of its own has a sort"),
            spec_op_sym: impl_op,
            enclosing_sort,
            resolved_tree: None,
            frame: CalleeFrame::Dict(dict),
            enclosing_op: op_supply.and_then(|c| c.enclosing_op),
        }
    } else if needs_reqs
        || has_op_slots
        || threads_instance
        // A tuple's member reads its components' sub-dictionaries off the tuple's dictionary,
        // though `NamedTuple` requires nothing itself.
        || resolved_tree
            .as_ref()
            .and_then(|t| t.impl_sort())
            .is_some_and(|p| kb.is_named_tuple_sort(p))
    {
        // WI-829: a CROSS-SORT spec-op dispatch that CONSTRUCTS its callee's
        // requirement dictionary (a `resolved_tree` with a `FromScope` — the
        // deeper dict built around the enclosing frame's own requirement) cannot
        // be threaded at eval by same-sort inheritance (the callee's parent is
        // not the enclosing sort). The eval `ConcreteApplyWithin` path installs a
        // `dispatch_dict` TermId, not the `resolved_tree` (diagnostic-only), so
        // emit the tree AS that dict here — the same `emit_tree_as_projection`
        // req-insertion uses; its `FromScope` `var_ref(__req_*)` reads the
        // enclosing frame at eval. A same-sort call keeps `None` (eval inherits
        // the caller's frame requirements). `None` on `emit`/no-tree preserves
        // the pre-WI-829 behaviour (inherit or the WI-415 Direct-call dict).
        // Proposal 066 §7.4: a SAME-sort callee inherits the caller's frame only where
        // that frame serves it; a member of a provision the caller is not in holds
        // conditions the caller's frame does not, and gets its dictionary here.
        // Proposal 073 §2 — and only where the call is at the caller's own instance: a
        // tree whose condition is answered other than from the caller's frame is another
        // instance of the sort (`filtered(rest, pred)` over a `Stream` inside a
        // `FilteredStream` running over a `List`), whose dictionary the tree is.
        let inherits = impl_sort == enclosing_sort
            && resolved_tree.as_ref().is_none_or(|tree| {
                !matches!(tree, ResolvedRequiresNode::Conditional { sub_resolutions, .. }
                    if sub_resolutions.iter().any(|s| !matches!(s, ResolvedRequiresNode::FromScope { .. })))
            })
            && op_supply.is_none_or(|ctx| {
                let key = callee_frame_key(kb, impl_op);
                frame_serves_callee(ctx.caller_requires, key)
            });
        let dispatch_dict = match &resolved_tree {
            Some(tree) if !inherits => {
                // WI-1033: the enclosing sort's DICTIONARY chain, which is the list
                // this tree's `FromScope` indices point into.
                // WI-822 LEG 1: the sort's chain is the PREFIX the resolution was
                // seeded from (`enclosing_requires()`), and WI-20260918-CKD4J adds the
                // op half past it — a conditional provision's SUB-goal answered by the
                // operation's own `requires` is `FromScope` at `sort_len + j`. So the
                // tree is named off the FRAME chain the call site hands in, whose
                // prefix is that same sort chain (`TypingEnv::sub_goal_requires`
                // asserts it). With no supply context the resolution had no op half
                // either, and the sort chain is exact.
                let caller = match op_supply {
                    Some(ctx) => ctx.caller_requires.clone(),
                    // Proposal 066 §7: the sort-level chain — the one prefix every
                    // chain of the sort shares, so a name read off it is right whatever
                    // provision the body belongs to.
                    None => enclosing_sort
                        .map(|s| provider_dict_entries(kb, s, None))
                        .unwrap_or_else(DictChain::empty),
                };
                // WI-20261216-P0R3N — a provider in the tree that gives an operation of its spec
                // no single implementation builds no dictionary: refused here, at the call that
                // would build it, whichever operation the callee dispatches.
                if let Some((op, tie)) = instance_supplier_tie(kb, tree) {
                    let dep = kb.qualified_name_of(tree.spec_sort()).to_string();
                    return Err(tie.type_error(op, Some(occ.span.span), Some(dep)));
                }
                let dict = ProjectionSyms::resolve(kb)
                    .and_then(|syms| emit_tree_as_projection(kb, &caller, tree, &syms));
                // A cross-sort constructing tree that fails to emit would degrade
                // to `None` → plain apply → the callee's own `requires` reads an
                // absent frame dict at eval — the wrong-dict class WI-829 fixes.
                // Every input here is well-formed (reflect is loaded and a
                // resolved `FromScope`'s scope_index names a real chain slot), so
                // a `None` is an internal inconsistency, not a supported case:
                // surface it loudly rather than silently reintroduce the bug.
                debug_assert!(
                    dict.is_some(),
                    "WI-829: cross-sort constructing tree for {} failed to emit a \
                     dispatch dict (ProjectionSyms / emit_tree_as_projection)",
                    kb.local_name_of(impl_op),
                );
                dict
            }
            _ => None,
        };
        CallClass::ConcreteApplyWithin {
            fn_target_sym: impl_op,
            callee_spec_sort: impl_sort.unwrap(),
            spec_op_sym: fn_sym,
            enclosing_sort,
            resolved_tree,
            // WI-20261001-80ZV8: the rule eval applied to this class until the frame was
            // the typer's to state — no dictionary, and the callee's parent is the
            // enclosing sort — written where it is decided. It asks the SORT and not the
            // instance: a dispatched call lands on the carrier's own member, and whether
            // that carrier is the caller's instance is the carrier binding's to say, which
            // this arm does not read.
            frame: match dispatch_dict {
                Some(dict) => CalleeFrame::Dict(dict),
                None if impl_sort == enclosing_sort => CalleeFrame::Inherited,
                None => CalleeFrame::Absent,
            },
            enclosing_op: op_supply.and_then(|c| c.enclosing_op),
        }
    } else {
        CallClass::PinNow {
            spec_op_sym: fn_sym,
            impl_op_sym: impl_op,
        }
    };
    classify(kb, occ, class);
    Ok(())
}

/// The dictionary a dispatched call carries into a member of a THIRD sort — neither the spec
/// the call is dispatched through nor the provider the resolution found — whose sort reads
/// requirement slots of its own, where the provider's dictionary carries nothing for that
/// sort. A member a provision binds is carried (`bound_member_requirements_of_row`), so what
/// reaches here is a member the provider's table holds from another sort (measured:
/// `MappedStream.map` in `wi_2nmxa_denoted_provision_binding_test`). The call is then the direct call of the
/// member and takes the dictionary the direct call builds: the member's sort at the types the
/// call gives the member's parameters, each read off the spec operation's parameter at the
/// same place. `None` where the dispatched dictionary serves the member, or nothing pins it.
fn third_sort_member_dict(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    impl_op: Symbol,
    enclosing_sort: Option<Symbol>,
    resolved_tree: Option<&ResolvedRequiresNode>,
    op_supply: Option<&OpSupplyCtx<'_>>,
) -> Result<Option<TermId>, TypeError> {
    let (Some(tree), Some(ctx)) = (resolved_tree, op_supply) else {
        return Ok(None);
    };
    let Some(parent) = impl_parent_of_op(kb, impl_op) else {
        return Ok(None);
    };
    if impl_op == fn_sym
        || !op_reads_requirement_slots(kb, impl_op)
        || enclosing_sort.is_some_and(|encl| same_sort_canonical(kb, parent, encl))
    {
        return Ok(None);
    }
    let Some(provider) = tree.impl_sort().filter(|&p| !same_sort_canonical(kb, p, parent)) else {
        return Ok(None);
    };
    let spec = dispatch_spec_of_op(kb, fn_sym).or_provider(provider);
    if dictionary_covers_target(kb, spec, provider, impl_op) {
        return Ok(None);
    }
    let (Some(spec_info), Some(member_info)) = (
        crate::kb::op_info::lookup_operation_info(kb, fn_sym),
        crate::kb::op_info::lookup_operation_info(kb, impl_op),
    ) else {
        return Ok(None);
    };
    let mut at_member = ctx.subst.clone();
    for ((_, spec_ty), (_, member_ty)) in spec_info.params.iter().zip(&member_info.params) {
        if !unify_types(kb, &mut at_member, spec_ty, member_ty) {
            return Ok(None);
        }
    }
    build_concrete_dispatch_dict(
        kb,
        None,
        ctx.held,
        &at_member,
        parent,
        op_owner_provision(kb, impl_op),
        enclosing_sort,
        ctx.caller_requires,
        ctx.param_rigids,
        &[],
        RequirementUse::Call,
        None,
    )
    .map_err(|refusal| {
        refusal.into_type_error(Some(occ.span.span), fn_sym, parent, RequirementUse::Call)
    })
}

/// A call of a spec operation whose member is chosen when the call RUNS — deferred to a
/// requirement the caller holds, left to the receiver's value, or unresolved — owes the
/// operation's own `requires` as any call does, and is stamped for the SPEC operation:
/// the call's substitution and its selections are that operation's, and no member is
/// known. The member that answers reads the slots under its own names
/// ([`member_slots_at_spec_op`]).
///
/// A call handed to a member where it is written was stamped for that member
/// ([`classify_pin_or_apply_within`]) and is left as it is. So is a rule-body goal: this
/// is the supply of a frame the evaluator pushes, and a goal's member is found by the
/// bridge from the argument values.
#[allow(clippy::too_many_arguments)]
pub(crate) fn stamp_spec_op_supply(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    fn_sym: Symbol,
    subst: &Substitution,
    selected: &[InstanceSelection],
    param_arg_types: &HashMap<Symbol, Value>,
    held: &[HeldSpecView],
    span: Option<Span>,
) -> Result<(), TypeError> {
    use crate::kb::node_occurrence::ApplyDispatch;
    if !env.in_evaluated_body()
        || !matches!(occ.apply_dispatch(), ApplyDispatch::Unclassified)
        || op_dict_entries(kb, fn_sym).op_entries().is_empty()
    {
        return Ok(());
    }
    let park = OpSlotParkSite::for_call(kb, fn_sym, env.enclosing_op(), span, occ.span.source);
    stamp_op_scoped_dicts(
        kb,
        occ,
        subst,
        fn_sym,
        env.enclosing_frame_chain(),
        env.param_rigids(),
        selected,
        park,
        param_arg_types,
        held,
        span,
        RequirementUse::Call,
    )
}

/// WI-822 LEG 1 — the call-site context [`build_op_scoped_dicts`] needs, bundled so
/// the five concrete-dispatch arms that share [`classify_pin_or_apply_within`] pass
/// it as one thing. Every field is what the surrounding `check_apply_iter` frame
/// already holds; none is re-derived.
pub(crate) struct OpSupplyCtx<'a> {
    /// The per-call substitution — what pins a callee op-scoped element concretely.
    pub(crate) subst: &'a Substitution,
    /// The CALLER's own frame chain (sort half then op half), which a forwarded slot
    /// reads by name at eval.
    pub(crate) caller_requires: &'a DictChain,
    /// The body's param→rigid bridge, for the σ gate on forwarding (WI-821).
    pub(crate) param_rigids: &'a [(VarId, TermId)],
    /// The call's explicit provider selections (058 §4.5).
    pub(crate) selected: &'a [InstanceSelection],
    /// The caller's operation — recorded on the classification so eval can name the
    /// caller's op slots when a forward reads one.
    pub(crate) enclosing_op: Option<Symbol>,
    /// WI-20260909-S8CBV — each callee PARAMETER symbol → the type of the argument this
    /// call binds to it. [`build_op_scoped_dicts`] δ-grounds a projection-carried
    /// requirement against it, and the answer decides a REFUSAL: a projection that
    /// grounds here needs nothing further, one that does not can only be forwarded, and
    /// forwarding is what this ticket does not build.
    pub(crate) param_arg_types: &'a HashMap<Symbol, Value>,
    /// WI-20260921-3G1YT — the held route's slot source: the spec instances the clause's
    /// guards declare ([`held_spec_views`]). Rides here for the
    /// same reason every field above does —
    /// it is call-site information the op half's verdict needs and the dep cannot see.
    pub(crate) held: &'a [HeldSpecView],
}

/// WI-606: the carrier's GENUINE self-receiver override of the spec op
/// `fn_sym` (short name `op_short_sym`), or `None`. `carrier_override_op` already
/// filters to a runnable carrier member of that short name; this additionally
/// requires that member to declare a self-receiver parameter typed by the carrier
/// — so a member sharing only the short name (`C.foo(x, y)` vs the spec op
/// `S.foo(s: S)`) is rejected rather than `PinNow`'d and applied at a mismatched
/// arity. Shared by both WI-606 sites (the return-threading fallback and the
/// `NoCandidates` classification) so they cannot disagree about what counts as the
/// override.
///
/// WI-1010 deliberately did NOT widen this to [`carrier_override_suppliers`], though
/// it is the last reader of `carrier_override_op`. Not because a default cannot reach
/// it — a first draft of this note claimed both callers were body-less-gated and that
/// is FALSE, measured: the `classify_pin_or_apply_within` caller is inside
/// `lookup_spec_op_dispatch`'s block, but the other, reached through
/// [`concrete_override_threaded`], sits in the projection-elimination fallback, gated
/// only on `self_recv_spec` — which comes from the deliberately BODY-AGNOSTIC
/// `self_receiver_spec_sort`. A defaulted spec op with a projection-laden return does
/// reach here.
///
/// The reasons it stays route-1 are:
///   * declining here RE-RAISES the projection error rather than selecting anything,
///     so no supplier can be shadowed by a default — the failure mode WI-1010 exists
///     to close cannot occur at this site whatever it reads;
///   * the question is narrower: which member's RETURN to thread, gated on a
///     self-receiver parameter typed by the carrier;
///   * for a SELF-RECEIVER spec a route-2 supplier now DOES reach the carrier, and this
///     site is still route-1 by choice rather than by unreachability. WI-1076 retired
///     the premise this bullet used to state — that `provision_carrier_sort` files such
///     a provision under the spec's FIRST TYPE PARAM, so nothing reached it (058 §12,
///     WI-450's carrier-as-artifact problem). It now answers `None` for a
///     self-representing spec and the provision keys at its provider, i.e. at the
///     carrier. The two reasons above stand on their own; only the "inert" one is gone.
///
/// WI-20260929-0RP29 — AND THE MEMBER TAKES THE SPEC OP'S ARITY. Its parameters align with the
/// call's by position; a member of another arity is not this call's override, and positional
/// pairing would truncate silently. Here rather than in one caller, so the two sites cannot
/// disagree about it either. Such a member was reachable beside a DEFAULTED spec op, which the
/// member-fit check does not compare; since WI-20260930-FB53M (decided with the user
/// 2026-11-21) it supplies nothing there, and [`carrier_override_op`] does not return it — the
/// test stands as this function's own statement of what it threads.
pub(super) fn concrete_self_receiver_override(
    kb: &mut KnowledgeBase,
    carrier_sym: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    spec_arity: usize,
) -> Option<(Symbol, OperationInfoFull)> {
    let impl_op = carrier_override_op(kb, carrier_sym, fn_sym, op_short_sym)?;
    let info = lookup_operation_info_full(kb, impl_op)?;
    self_receiver_param_index(kb, &info.params, carrier_sym)?;
    (info.params.len() == spec_arity).then_some((impl_op, info))
}

/// WI-606: the return type a self-receiver spec op's call should thread when the
/// spec op's OWN (projection-laden) return or effects do not eliminate against the call.
///
/// A body-less self-receiver spec op types its return at the abstract SPEC carrier
/// with path-dependent projections — `Stream.splitFirst(s: Stream) -> Option[Pair[A
/// = s.T, B = Stream[T = s.T, E = s.E]]]`. Against a receiver whose carrier is a
/// concrete provider that realizes the spec's members only INDIRECTLY (`Mapped
/// provides Stream[E = {ES, EF}]` — no direct `.E` on `Mapped`), `s.E` fails to
/// eliminate; because elimination is all-or-nothing that poisons the whole return,
/// leaving the destructured tail a bare `Var` → a downstream dispatch on it
/// (`cons(h, collect(rest))`) cannot ground (`expected List[T = ?T], got List[T =
/// ?_]`). The call value-dispatches to that provider's override at eval, whose
/// return is projection-FREE (`Mapped.splitFirst -> Option[Pair[A = T, B =
/// Mapped[…]]]`) — thread THAT, exactly what a qualified static `Mapped.split-
/// First(m)` computes (the ticket's "ground + thread the return from that impl's
/// signature like the qualified path").
///
/// Returns BOTH the impl's threaded return AND its threaded effects — the spec op's
/// OWN projected effects (`effects s.E`) likewise fail to eliminate against the
/// indirect-provision carrier, so the impl's effects (which the runtime target
/// actually incurs) replace them rather than being silently dropped; this keeps the
/// call's effect row sound on EVERY downstream dispatch arm (incl. the WI-239 defer
/// / NoMatch-covers early returns, which do not re-derive `dispatched_impl_effects_of`).
///
/// `None` — leaving the spec op's own (loudly-failing) elimination to stand — unless
/// the call is a self-receiver spec op (`self_recv_spec`) on a GENUINE concrete
/// provider (not an abstract spec, whose runtime value is some other provider
/// resolved dynamically; not the spec sort itself, an abstract self-receiver) that
/// declares a runnable self-receiver override. The impl's params are bound by
/// unifying the call's arguments against the impl's parameters in a THROWAWAY subst: a
/// bare carrier param (`m: Mapped`) binds the carrier's canonical sort params via
/// `unify_parameterized_with_sort_ref`; a parameterized one (`f: FilteredStream[T = Elem,
/// …]`) binds the op's own `[Elem, …]` params.
///
/// WI-20260929-0RP29 — AND THE OVERRIDE'S OWN PROJECTIONS ARE ELIMINATED, against this
/// call's arguments. An override may write its return with projections on ITS parameters
/// (`Cnt.splitFirst(c: Cnt) -> Option[Pair[A = c.T, …]]`), and those were threaded as
/// written: a pattern binder then held `c.T` — a projection off a parameter of an operation
/// the caller is not inside — and the refusal the caller saw named neither the call nor the
/// cause ("expected Buf[T = Int64, N = Bool], got c.T", MEASURED; a projection across a
/// provider hop, `w.Out`, likewise). The rules, each MEASURED against a wrong answer:
///
/// * δ ON THE DECLARED TYPES. The return and effects are eliminated as written, and σ is
///   applied to the result. σ applied first put the CALLER's projections into the type (`T ↦
///   x.T` for a receiver that leaves `T` to its WI-1059 slot), which are not this call's to
///   eliminate, and the fallback declined a program it used to thread — the stdlib's own
///   `Stream.splitFirst(MappedStream.map(s, f))` over `s: Stream[T = Int64]`.
/// * BY POSITION, EVERY ARGUMENT. The call's arguments arrive keyed by the SPEC op's
///   parameters (`param_to_arg_type`, `arg_syms`, whether passed by position or by name), and
///   the override's parameters align with those by position — the run-time binding, and how
///   [`dispatched_impl_effects_of`] reads the same call. σ starts from the override's OWN type
///   parameters as the call binds them, and the declaring sort's its effects name
///   ([`override_at_call`]: a bracket written at the call reaches an override parameter only
///   the return names, WI-20260930-JPSDH, and a parameter two arguments bind takes the call's
///   join), then unifies
///   each argument with the override's parameter at its position, a FOREIGN sort's unwritten
///   slot expanded per occurrence at any depth on BOTH sides first (WI-374, as the qualified
///   call expands it: two bare `List`s are two lists, so are two `nil`s and the `List`s of `Pair[A
///   = List, B = List]`, not one list's `T` bound twice). Tying the receiver alone left free an
///   override parameter only another argument binds (`pick[W](x: Car[V = W, …], s: Car)`
///   threaded `A = ?W`), and tying it to the first carrier-typed override parameter tied the
///   wrong one whenever that was not the receiver: either way, a program adding 1 to a `String`
///   loaded and failed at run time.
/// * THE OVERRIDE IS WHAT RUNS, SO IT JUDGES THE ARGUMENTS, with the qualified call's three
///   verdicts: a callback's row ([`validate_callback_effect_row`]), then subtyping
///   ([`validate_arg_against_param`], not the unifier's equality, whose `false` the loop above
///   only threads) — and an argument the override takes as an OPTION is refused, since the call
///   was elaborated against the spec's parameter and nothing wraps it in `some(…)` on this path.
///   The declaration checks judge a projection over THIS instance (`k: s.T` against `k: c.V`)
///   and leave one over another argument to the call — this one: `Sp.put(x, ks)` over `Car.put(c:
///   Car, k: c.V)` with `ks` a list loaded and died adding 1 to it; a pure override's callback
///   wrote a cell. A variable two arguments bind two ways — the override's own type parameter
///   (the carrier's own parameter beside a spec DEFAULT body was the other, until a member there
///   had to fit the spec to be threaded, WI-20260930-FB53M) — is refused the same way
///   ([`conflicting_bindings_error`]). Each is the CALL's error: the spec's own elimination
///   failure beside them names an unrelated cause.
/// * WHAT σ CANNOT DECIDE, IT DECLINES (`Ok(None)`): an override type parameter the return
///   mentions and nothing binds would thread `?W`, and a projection that does not eliminate
///   leaves the call the refusal it had rather than a type naming another operation's
///   parameter. ONE SUCH PARAMETER IS THE CALL'S ERROR INSTEAD: one standing where the spec
///   writes a type parameter of its own that the call left open too (`Sp.pick2(a, b)` over
///   `pick2[W]`, WI-20260930-JPSDH) — the spec's parameter is unconstrained, and the call is
///   refused naming it and the bracket that fixes it.
/// * A `denoted` naming an override parameter is re-keyed ONCE: by the elimination, which
///   re-keys the denoteds of a type holding a projection, or directly for a type holding none
///   — [`dispatched_impl_effects_of`]' rule for the same override at the same call. The RETURN is
///   re-keyed to the caller's arguments. The EFFECTS are re-keyed to the SPEC op's parameters,
///   so the call site's effect re-key (a field-path head, a placeless argument), keyed by the
///   spec's parameters, applies to them. A GUARD's binders are not renamed by a re-key
///   (WI-592); the call's guard σ is extended with the override's parameters instead, through
///   [`ThreadedOverride::impl_to_spec`].
pub(super) fn concrete_override_threaded(
    kb: &mut KnowledgeBase,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    self_recv_spec: Option<Symbol>,
    call: &CallToOverride,
    call_subst: &Substitution,
    arg_syms: Option<&HashMap<Symbol, Symbol>>,
    eff_rekey: &HashMap<Symbol, Symbol>,
    span: Option<Span>,
) -> Result<Option<ThreadedOverride>, TypeError> {
    let Some((impl_op, impl_info)) =
        self_receiver_override_of_call(kb, op, fn_sym, self_recv_spec, call)
    else {
        return Ok(None);
    };
    // The override's parameters keyed as the call's arguments are: by position. Its arity is
    // the spec's ([`concrete_self_receiver_override`]).
    let mut impl_arg_types: HashMap<Symbol, Value> = HashMap::new();
    let mut impl_arg_syms: HashMap<Symbol, Symbol> = HashMap::new();
    let mut impl_eff_rekey: HashMap<Symbol, Symbol> = HashMap::new();
    let mut impl_to_spec: HashMap<Symbol, Symbol> = HashMap::new();
    let mut passed: Vec<(usize, Value)> = Vec::with_capacity(op.params.len());
    for (i, ((spec_p, _), (impl_p, _))) in op.params.iter().zip(impl_info.params.iter()).enumerate()
    {
        if let Some(t) = call.passed(kb, &op.params, i) {
            impl_arg_types.insert(*impl_p, t.clone());
            passed.push((i, t));
        }
        if let Some(&a) = arg_syms.and_then(|m| m.get(spec_p)) {
            impl_arg_syms.insert(*impl_p, a);
        }
        if let Some(&a) = eff_rekey.get(spec_p) {
            impl_eff_rekey.insert(*impl_p, a);
        }
        impl_to_spec.insert(*impl_p, *spec_p);
    }
    let ctx = TypeErrorContext::OperationReturn {
        op_name: impl_op,
        surface: None,
    };
    // δ on a DECLARED type (see the doc): a projection's receiver re-keyed to caller variables,
    // a `denoted` through `denoted` in the same pass; `None` when a projection does not
    // eliminate.
    let reading = OverrideReading::at_call(
        kb,
        call,
        &op.params,
        &impl_info.params,
        &impl_arg_types,
        &impl_arg_syms,
        &impl_eff_rekey,
    );
    let discharge = |kb: &mut KnowledgeBase, ty: &Value, denoted: &HashMap<Symbol, Symbol>| {
        override_declared_at_call(kb, ty, &reading, denoted, &ctx, span)
    };
    // σ: the override's own type parameters as the call binds them, and the declaring sort's its
    // effects name ([`override_at_call`] — the bracket, the arguments' join, the arguments),
    // then every argument against the override's parameter at its position, for the rest (the
    // carrier's other parameters, through the receiver).
    // The parameter is the one the call's EFFECT re-key reads (a callback row naming a field
    // path's head, WI-506), eliminated first if it projects another (WI-398); a foreign sort's
    // unwritten slot is expanded per occurrence on both sides for σ (WI-374: two `nil`s are two
    // lists) — never for the validation below, which reads the parameter as WRITTEN, as the
    // qualified call validates it (an expanded callable's fresh row reads non-ground, and the
    // check passed a wrong argument, MEASURED). WI-20260904-60143: `unify_types` binds every
    // component that agreed and answers `false` for the rest — the validation judges that.
    let mut subst =
        override_at_call(kb, impl_op, &impl_info, op, call, call_subst, &reading, span)?;
    let mut bound: Vec<(usize, Value, Value)> = Vec::with_capacity(passed.len());
    for (i, passed_ty) in passed {
        let Some(written) = discharge(kb, &impl_info.params[i].1, &impl_eff_rekey) else {
            return Ok(None);
        };
        let passed_x =
            expand_sorts_deep(kb, &passed_ty, SlotVar::Flexible);
        let written_x =
            expand_sorts_deep(kb, &written, SlotVar::Flexible);
        // As the qualified call does before it unifies an argument with its slot, and
        // [`override_at_call`] before this loop, whose substitution this one continues. NOT
        // DRIVEN here: backed out at this site alone, no test and none of 42 programs written
        // to reach it changed a verdict or a refusal — it is kept because the act is the one
        // every other site that meets an argument with a slot is measured at.
        let at_slot = call.arg(kb, &op.params, i).and_then(|_| {
            let impl_p = impl_info.params[i].0;
            callback_at_slot(kb, call.env, &mut subst, impl_p, &written_x, &passed_x)
        });
        unify_types(kb, &mut subst, at_slot.as_ref().unwrap_or(&passed_x), &written_x);
        bound.push((i, passed_ty, written));
    }
    if let Some((vid, prior, attempted)) = first_genuine_contradiction_since(kb, &subst, 0) {
        let what = override_variable_name(kb, impl_op, &impl_info, vid);
        return Err(conflicting_bindings_error(
            kb, &subst, &prior, &attempted, &what, impl_op, span,
        ));
    }
    for (i, passed_ty, written) in &bound {
        let impl_p = impl_info.params[*i].0;
        // The qualified call's three verdicts, in its order: a callback's row first (it names
        // the offending label), then subtyping.
        if let Some((_, occ)) = call.arg(kb, &op.params, *i) {
            if let Some(err) = validate_callback_effect_row(
                kb, call.env, &subst, impl_op, impl_p, written, occ, passed_ty, span,
            ) {
                return Err(err);
            }
        }
        let context = TypeErrorContext::OperationArgument {
            op_name: impl_op,
            param: impl_p,
        };
        match validate_arg_against_param(kb, &mut subst, passed_ty, written, span, context, None) {
            ArgValidation::Ok => {}
            ArgValidation::Fail(err) => return Err(err),
            // The argument as the override receives it — wrapped where the call wrapped it
            // against an option the SPEC declares — is a bare value where the override takes an
            // option: the call was elaborated against the spec's parameter, so nothing wraps it.
            ArgValidation::WrapSome { declared } => {
                return Err(TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: TypeErrorContext::OperationArgument {
                        op_name: impl_op,
                        param: impl_p,
                    },
                    expected: format!(
                        "{} — the override this call dispatches to takes an option there, \
                         where the spec's parameter does not, so nothing wraps the argument in \
                         `some(…)`",
                        type_display_name_value(kb, &declared)
                    ),
                    actual: type_display_name_value(kb, passed_ty),
                });
            }
        }
    }
    let Some(ret) = discharge(kb, &impl_info.return_type, &impl_arg_syms) else {
        return Ok(None);
    };
    let unbound_in_return: SmallVec<[VarId; 2]> = impl_info
        .type_params
        .iter()
        .filter_map(|(_, var)| match var {
            Var::Global(vid)
                if subst.resolve_as_value(*vid).is_none() && occurs_in_view(kb, *vid, &ret) =>
            {
                Some(*vid)
            }
            _ => None,
        })
        .collect();
    if !unbound_in_return.is_empty() {
        // WI-20260930-JPSDH: one that stands where the spec writes a type parameter of its own
        // the call left open as well is the call's error — the spec's parameter unconstrained,
        // as the spec's own path refuses it over a receiver whose projections eliminate, and
        // as `Car.pick2(a, b)` refuses the override's. Declined, the call kept "Car has no
        // member E", which names nothing the bracket it lacks would fix (MEASURED). Not in a
        // rule body, where an open type parameter is no violation (WI-622).
        if call.env.in_rule_body() {
            return Ok(None);
        }
        let related = DeclarationsRelated::new(kb, op, &impl_info);
        let open_in = |kb: &mut KnowledgeBase, subst: &Substitution| -> Vec<(Symbol, Var)> {
            op.type_params
                .iter()
                .copied()
                .filter(|(_, v)| {
                    matches!(v, Var::Global(u)
                        if unbound_in_return.iter().any(|&w| related.stands_at(kb, w, *u))
                            && resolved_var(kb, &walk_view(kb, subst, &Value::Var(*v))).is_some())
                })
                .collect()
        };
        let open = open_in(kb, call_subst);
        if open.is_empty() {
            return Ok(None);
        }
        // Proposal 069 §2: the bracket, the arguments and the expected result (which σ above
        // read through `call`) left these open, so each takes its declared default, as the
        // spec's own path takes it below this fallback (`install_type_param_defaults`), and
        // the override is threaded again at them. Only one with no default is the call's
        // error — and one whose default did not take, which threading again would not move.
        let mut defaulted = call_subst.clone();
        install_type_param_defaults_of(kb, &mut defaulted, &open);
        if let Some(&still) = open_in(kb, &defaulted).first() {
            return Err(unconstrained_type_param_error(kb, call_subst, fn_sym, still, span));
        }
        return concrete_override_threaded(
            kb,
            op,
            fn_sym,
            self_recv_spec,
            call,
            &defaulted,
            arg_syms,
            eff_rekey,
            span,
        );
    }
    let Some(effs) = impl_info
        .effects
        .iter()
        .map(|e| discharge(kb, e, &impl_to_spec))
        .collect::<Option<Vec<Value>>>()
    else {
        return Ok(None);
    };
    let ret = resolve_type_deep_value(kb, &subst, &ret);
    let effects = effs
        .iter()
        .map(|e| resolve_type_deep_value(kb, &subst, e))
        .collect();
    // WI-1063: `impl_op`, not the spec op the CALL named. The returned type is the
    // OVERRIDE's declaration, so every question asked about it downstream must be asked of
    // its owner — which variables its signature binds, for one ([`open_existential_return`]).
    Ok(Some(ThreadedOverride {
        ret,
        effects,
        impl_op,
        impl_to_spec,
    }))
}

/// What [`concrete_override_threaded`] threads for a call: the override's return and effects
/// at the call, the override, and each override parameter with the spec parameter at its
/// position.
pub(super) struct ThreadedOverride {
    pub(super) ret: Value,
    pub(super) effects: Vec<Value>,
    pub(super) impl_op: Symbol,
    /// Each override parameter's spec parameter, by position — the effects' re-key, and the
    /// call's guard σ (keyed by the spec's parameters) is extended with the override's through
    /// it, since a re-key does not rename a guard's binders (WI-592).
    pub(super) impl_to_spec: HashMap<Symbol, Symbol>,
}

/// How [`conflicting_bindings_error`] names a variable of `impl_op` two arguments bound two
/// ways: the carrier's own type parameter, or the operation's own.
pub(super) fn override_variable_name(
    kb: &mut KnowledgeBase,
    impl_op: Symbol,
    impl_info: &OperationInfoFull,
    vid: VarId,
) -> String {
    if let Some((name, _)) = impl_info
        .type_params
        .iter()
        .find(|(_, v)| matches!(v, Var::Global(g) if *g == vid))
    {
        return format!(
            "the type parameter `{}` of `{}`",
            type_param_display_name(kb, *name),
            kb.local_name_of(impl_op)
        );
    }
    "the sort's shared type parameter".to_string()
}

/// WI-606 — the concrete override a self-receiver spec-op call runs, with its signature:
/// `None` unless the receiver (the argument bound to the spec's self-receiver parameter,
/// passed by position or by name) is typed by a GENUINE concrete provider — not an abstract
/// spec, not the spec sort itself — that declares a runnable self-receiver override.
fn self_receiver_override_of_call(
    kb: &mut KnowledgeBase,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    self_recv_spec: Option<Symbol>,
    call: &CallToOverride,
) -> Option<(Symbol, OperationInfoFull)> {
    // Self-receiver spec ops only (`splitFirst(s: Stream)`): the carrier-param
    // shape (`collect(c: C)`) does not write a receiver-projected return.
    let spec_sort = self_recv_spec?;
    let idx = self_receiver_param_index(kb, &op.params, spec_sort)?;
    let recv_ty = call.passed(kb, &op.params, idx)?;
    let carrier_sym = sort_functor_of_view(kb, &recv_ty)?;
    if carrier_is_abstract_spec(kb, carrier_sym)
        || kb.canonical_sort_sym(carrier_sym) == kb.canonical_sort_sym(spec_sort)
    {
        return None;
    }
    let op_qn = kb.qualified_name_of(fn_sym).to_string();
    let op_short_sym = kb.intern(short_name_of(&op_qn));
    concrete_self_receiver_override(kb, carrier_sym, fn_sym, op_short_sym, op.params.len())
}

/// How many times the variable `x` — a `?_` written as a type argument of a type value — is
/// written in the operation `op` the value is built in: in its signature's types, and in its
/// body, a call's bracket and receiver type included. A `?_` is one variable over the
/// declaration, and a bare `?` a fresh one at each occurrence, so `1` is a slot left open.
/// Outside an operation the type value's own arguments are what is counted, and they are
/// counted in any case, for a node a rewrite is building that the stored body does not hold.
fn wildcard_mentions(
    kb: &KnowledgeBase,
    op: Option<Symbol>,
    args: &[&Rc<NodeOccurrence>],
    x: VarId,
) -> usize {
    let in_value = |v: &Value| usize::from(kb.collect_vars(v).contains(&x));
    let in_args = args.iter().map(|a| in_value(&Value::Node(Rc::clone(a)))).sum::<usize>();
    let Some(op) = op else {
        return in_args;
    };
    let mut mentions = 0;
    if let Some(info) = crate::kb::op_info::lookup_operation_info(kb, op) {
        mentions += info.params.iter().map(|(_, ty)| in_value(ty)).sum::<usize>();
        mentions += in_value(&info.return_type);
    }
    let mut stack: Vec<Rc<NodeOccurrence>> = kb.op_body_node(op).into_iter().cloned().collect();
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else {
            continue;
        };
        if let ViewHead::Var(Var::Global(v)) = Value::Node(Rc::clone(&node)).head(kb) {
            mentions += usize::from(v == x);
            continue;
        }
        match expr {
            Expr::Apply {
                type_args,
                recv_type,
                ..
            }
            | Expr::Constructor {
                type_args,
                recv_type,
                ..
            } => {
                mentions += type_args.iter().map(|(_, v)| in_value(v)).sum::<usize>();
                mentions += recv_type.iter().map(in_value).sum::<usize>();
            }
            Expr::ApplyWithin { type_args, .. } => {
                mentions += type_args.iter().map(|(_, v)| in_value(v)).sum::<usize>();
            }
            _ => {}
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    // At least the type value's own: it is in the stored body unless a rewrite is building it.
    mentions.max(in_args)
}

