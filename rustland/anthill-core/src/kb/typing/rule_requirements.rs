//! Rule-body requirement checks: find-dictionary grounding, spec-op requirements,
//! covered calls.

use super::*;

/// The operation an application calls, where `call` is one.
fn call_functor(call: &NodeOccurrence) -> Option<Symbol> {
    match call.as_expr() {
        Some(Expr::Apply { functor, .. }) => Some(*functor),
        _ => None,
    }
}

/// The pass that synthesizes a clause's reads of its written requirements' dictionaries: every
/// clause with a written requirement holds one once woven, which is how a later run knows the weave
/// ran on it ([`super::rules`]'s `body_was_woven`).
pub(super) const CARRIER_PROVIDER_DICTIONARY_PASS: &str = "anthill.kb.passes.carrier_provider_dictionary";

/// Compile carrier obligations into reads of their separate dictionary slots.
/// Written dictionary calls have already been woven and retain their selection.
pub(super) fn install_rule_provider_dictionaries(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut errors = Vec::new();
    let Some(fd) = find_dictionary_symbol(kb) else {
        return errors;
    };
    let pass = kb.register_pass(CARRIER_PROVIDER_DICTIONARY_PASS);
    let member_pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    let out_label = kb.intern("out");
    let carrier_label = kb.intern(PROVIDER_CARRIER_TYPE_LABEL);
    for rid in kb.live_rule_ids() {
        let requirements = kb.rule_provider_requirements(rid).to_vec();
        if requirements.is_empty() {
            continue;
        }
        let equation = kb.is_directional_equation(rid);
        // An equation an earlier load wove: the resolver's copy is built.
        if equation && kb.rule_equation_rhs_is_woven(rid) {
            continue;
        }
        let body = if equation {
            vec![kb
                .rule_equation_rhs_node(rid)
                .expect("a source equation retains its RHS")]
        } else {
            kb.rule_body_nodes(rid).to_vec()
        };
        if body.iter().any(|n| n.synthesized_by() == Some(pass)) {
            continue;
        }
        let anchor = body.first().cloned().unwrap_or_else(|| {
            NodeOccurrence::new_expr(
                Expr::Bottom,
                kb.rule_head_span(rid)
                    .expect("a typed source clause has a span"),
                Some(kb.rule_domain(rid)),
            )
        });
        let mut goals = Vec::new();
        let mut targets: Vec<WeaveTarget> = Vec::new();
        // The instance each target's dictionary is a requirement at, and its name.
        let mut target_instances: Vec<(TermId, Option<Symbol>)> = Vec::new();
        for requirement in requirements {
            let instance = requirement.instance;
            let spec = sort_functor_of_view(kb, &Value::term(instance))
                .expect("provider obligation names a spec");
            let out = NodeOccurrence::new_expr(
                Expr::Var(Var::DeBruijn(requirement.dictionary)),
                anchor.span,
                anchor.owner,
            );
            let at: Vec<_> = kb.rule_type_bounds(rid).iter().filter_map(|(v,t)|
                matches!(t.head(kb), ViewHead::Var(Var::DeBruijn(i)) if i == requirement.carrier)
                    .then(|| NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(*v)), anchor.span, anchor.owner))).collect();
            let spec_canon = kb.canonical_sort_sym(spec);
            let mut covered: Vec<(Rc<NodeOccurrence>, Weave)> = collect_covered_calls(kb, &body, spec_canon, &at, instance)
                .into_iter()
                .map(|call| (call, Weave::Within(None)))
                .collect();
            // Proposal 077 S2c — and the spec's RULE MEMBER goals: `Pick.pick(?x)` under `Pick[T =
            // A]` is read through the requirement's dictionary (`apply_member`).
            for (goal, member) in collect_covered_member_goals(kb, &body, spec_canon) {
                // An equation's side is a term the rewriter builds, and a member is a goal: a
                // dispatch woven there would run nowhere.
                if equation {
                    errors.push((
                        TypeError::Other {
                            site: TypeError::here(),
                            span: Some(goal.span.span),
                            context: TypeErrorContext::Rule {
                                name: member,
                                field: RuleField::Body,
                            },
                            expected: "a rule member written as a goal of the guard".into(),
                            actual: format!(
                                "`{}` is a rule of `{}`, a goal, and an equation's side is a term \
                                 nothing runs as one",
                                kb.qualified_name_of(member),
                                kb.local_name_of(spec_canon),
                            ),
                        },
                        Some(goal.span.source),
                    ));
                    continue;
                }
                match member_weave(kb, spec_canon, member, member_pass) {
                    Ok(weave) => covered.push((goal, weave)),
                    Err(why) => errors.push((
                        TypeError::Other {
                            site: TypeError::here(),
                            span: Some(goal.span.span),
                            context: TypeErrorContext::Rule {
                                name: member,
                                field: RuleField::Body,
                            },
                            expected: "a `fill` read through a `SortDomain` requirement".into(),
                            actual: why,
                        },
                        Some(goal.span.source),
                    )),
                }
            }
            for (call, weave) in covered {
                if let Some(at) = targets
                    .iter()
                    .position(|(previous, _, _)| Rc::ptr_eq(previous, &call))
                {
                    // Two requirements of one spec at one type, written twice: either is the
                    // call's, as in an operation's body under two equal `requires` lines
                    // (060.1 §8.5). The first stands.
                    let (first_instance, first_name) = target_instances[at];
                    if first_instance == instance && first_name.is_none() && requirement.name.is_none() {
                        continue;
                    }
                    // Two names are two dictionaries (§8.6), and the call says neither, as an
                    // operation's body call under two named `requires` lines is refused.
                    if let (Some(first), Some(second)) = (first_name, requirement.name) {
                        let member = kb.local_name_of(call_functor(&call).unwrap_or(spec)).to_string();
                        errors.push((TypeError::Other {
                            site: TypeError::here(),
                            span: Some(call.span.span),
                            context: TypeErrorContext::Rule {
                                name: spec,
                                field: RuleField::Body,
                            },
                            expected: "a call that names the requirement it reads".into(),
                            actual: format!(
                                "two requirements of the clause cover it, `{f}` and `{s}`, and \
                                 the call names neither: write `{f}.{member}(…)` or \
                                 `{s}.{member}(…)`",
                                f = kb.local_name_of(first),
                                s = kb.local_name_of(second),
                            ),
                        }, Some(call.span.source)));
                        continue;
                    }
                    errors.push((TypeError::Other {
                        site: TypeError::here(),
                        span: Some(call.span.span),
                        context: TypeErrorContext::Rule {
                            name: spec,
                            field: RuleField::Body,
                        },
                        expected: "one carrier requirement to select this call's dictionary".into(),
                        actual: {
                            let member = kb.local_name_of(call_functor(&call).unwrap_or(spec)).to_string();
                            format!(
                                "the call is covered by distinct carrier requirements: name the \
                                 one it reads, `require s: {spec}[…]`, and call `s.{member}(…)`",
                                spec = short_name_of(kb.qualified_name_of(spec)),
                            )
                        },
                    }, Some(call.span.source)));
                } else {
                    targets.push((call, vec![out.clone()], weave));
                    target_instances.push((instance, requirement.name));
                }
            }
            let spec_node = NodeOccurrence::new_expr(
                Expr::Spliced(Value::term(kb.alloc(Term::Ref(spec)))),
                anchor.span,
                anchor.owner,
            );
            let mut read_args = vec![
                NodeOccurrence::new_expr(Expr::Spliced(Value::term(instance)), anchor.span, anchor.owner),
                spec_node,
                NodeOccurrence::new_expr(
                    Expr::Var(Var::DeBruijn(requirement.carrier)),
                    anchor.span,
                    anchor.owner,
                ),
            ];
            // The clause's other type parameters the instance names at elements (`B = U` of
            // `Conv[A = X, B = U]`): the read waits until each is known, as it does for its
            // carrier, so the element selects the instance.
            read_args.extend(
                guard_element_vars(kb, rid, instance, requirement.carrier)
                    .into_iter()
                    .map(|v| NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(v)), anchor.span, anchor.owner)),
            );
            goals.push(NodeOccurrence::synthesized_expr(
                Expr::Apply {
                    recv_type: None,
                    functor: fd,
                    pos_args: read_args,
                    named_args: vec![
                        (out_label, out),
                        (
                            carrier_label,
                            NodeOccurrence::new_expr(
                                Expr::Const(Literal::Bool(true)),
                                anchor.span,
                                anchor.owner,
                            ),
                        ),
                    ],
                    type_args: Vec::new(),
                },
                anchor.clone(),
                pass,
                anchor.owner,
            ));
        }
        // WI-20261216-P0R3N — a covered call's own `requires`, met by the clause as its dictionary
        // is: carried after it ([`own_conditions_of_dispatched_call`]), the written guards its
        // guards.
        let written: Vec<ClauseGuard> = kb
            .rule_provider_requirements(rid)
            .to_vec()
            .into_iter()
            .filter_map(|r| {
                Some(ClauseGuard {
                    spec: sort_functor_of_view(kb, &Value::term(r.instance))?,
                    carrier: r.carrier,
                    out: NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(r.dictionary)), anchor.span, anchor.owner),
                    instance: Value::term(r.instance),
                })
            })
            .collect();
        let (mut sort_held, mut sort_reads, mut picked_reads, mut own_reads) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut kept: Vec<WeaveTarget> = Vec::with_capacity(targets.len());
        for (call, mut carried, weave) in targets {
            if matches!(weave, Weave::Within(None)) && call.call_requirements().is_some() {
                let functor = call_functor(&call).unwrap_or_else(|| kb.rule_domain(rid));
                let args = match (call.as_expr(), crate::kb::op_info::lookup_operation_info(kb, functor)) {
                    (Some(Expr::Apply { pos_args, named_args, .. }), Some(rec)) => {
                        align_call_args_to_params(kb, &rec.params, pos_args, named_args).unwrap_or_default()
                    }
                    _ => Vec::new(),
                };
                let demand_call = DemandCall { call: Rc::clone(&call), functor, args };
                match own_conditions_of_dispatched_call(
                    kb,
                    rid,
                    fd,
                    equation,
                    equation,
                    &written,
                    &mut OwnConditionReads {
                        sort_held: &mut sort_held,
                        sort_reads: &mut sort_reads,
                        picked_reads: &mut picked_reads,
                        reads: &mut own_reads,
                    },
                    &demand_call,
                    None,
                ) {
                    Ok(OwnConditions::Met(own)) => carried.extend(own),
                    Ok(OwnConditions::Unmet(refusal)) | Err(refusal) => {
                        errors.push(refusal);
                        continue;
                    }
                }
            }
            kept.push((call, carried, weave));
        }
        let targets = kept;
        goals.extend(sort_reads);
        goals.extend(own_reads);
        let mut reached = vec![false; targets.len()];
        let body: Vec<_> = body
            .iter()
            .map(|n| weave_calls(n, &targets, &mut reached))
            .collect();
        assert!(
            reached.iter().all(|r| *r),
            "every covered call belongs to the clause body"
        );
        if equation {
            // The RESOLVER's copy, beside the written one, which the typer splices at every
            // call it proves the equation applies to: in a rule body, typed before this
            // weave, in an operation body, typed after it, and in a later load
            // (`KnowledgeBase::rule_equation_resolver_rhs_node`). An equation with no call
            // to weave keeps the written one alone.
            if !targets.is_empty() {
                let woven = body.into_iter().next().expect("an equation has one RHS");
                kb.set_rule_equation_woven_rhs_node(rid, woven);
            }
        } else {
            kb.set_rule_body_nodes(rid, body);
            kb.prepend_generated_body_goals(rid, goals);
        }
    }
    errors
}

/// The frame slots of clause `rid`'s declared type parameters that `instance` names at an
/// element, other than its `carrier` — whether a column is typed at the parameter itself or
/// only around it (`?us: List[T = U]`).
pub(super) fn guard_element_vars(kb: &KnowledgeBase, rid: RuleId, instance: TermId, carrier: u32) -> Vec<u32> {
    let params: Vec<u32> = kb
        .rule_type_params(rid)
        .iter()
        .map(|(_, slot)| *slot)
        .filter(|slot| *slot != carrier)
        .collect();
    let mut found: Vec<u32> = Vec::new();
    if let Term::Fn { named_args, .. } = kb.get_term(instance) {
        for (_, value) in named_args.iter() {
            if let Term::Var(Var::DeBruijn(t)) = kb.get_term(*value) {
                if params.contains(t) && !found.contains(t) {
                    found.push(*t);
                }
            }
        }
    }
    found
}

/// The synthesizing pass that owns every INFERRED requirement read — the provenance stamp,
/// and with it both the idempotence test of [`infer_rule_body_requirements`] and the
/// line between a read the author WROTE and one the typer inferred, which the two static
/// checks below ([`check_rule_body_requirements`], [`check_rule_body_operation_requires`])
/// must keep drawing: an inferred read is not the author acknowledging an obligation.
pub(crate) fn inferred_requirement_pass(kb: &mut KnowledgeBase) -> crate::kb::occurrence::PassId {
    kb.register_pass(INFERRED_REQUIREMENT_PASS)
}

const INFERRED_REQUIREMENT_PASS: &str = "anthill.kb.passes.inferred_requirement";

/// The pass of the `and(read, …, goal)` that puts a read beside a goal in a connective's slot
/// ([`place_nested_reads`]). Not the read's own pass: the conjunction is no read, and a reader
/// that skips a read ([`is_inferred_requirement_read`]) would skip the goal inside it.
const INFERRED_CONJUNCTION_PASS: &str = "anthill.kb.passes.inferred_requirement_conjunction";

/// The pass that marks a woven call carrying the SLOTS of its callee's chain, one per entry —
/// the clause's conditions for an operation's `requires` — rather than one dictionary its
/// member is dispatched through ([`weave_calls`]).
pub(crate) fn woven_slots_pass(kb: &mut KnowledgeBase) -> crate::kb::occurrence::PassId {
    kb.register_pass(WOVEN_SLOTS_PASS)
}

const WOVEN_SLOTS_PASS: &str = "anthill.kb.passes.woven_slots";

/// Does this woven call carry its callee's slots ([`woven_slots_pass`])? Read on a shared
/// borrow, by the pass name's intern entry, as [`is_inferred_requirement_read`] reads its own.
pub(crate) fn is_woven_slots_call(kb: &KnowledgeBase, node: &NodeOccurrence) -> bool {
    node.synthesized_by().is_some_and(|by| {
        kb.symbols
            .lookup(WOVEN_SLOTS_PASS)
            .is_some_and(|s| crate::kb::occurrence::PassId::from_symbol(s) == by)
    })
}

/// Did [`infer_rule_body_requirements`] synthesize this body goal, or the hand-on of a
/// requirement the clause's sort states (`install_sort_requirement_reads`)? A read no author
/// wrote, and so no declaration. The read-only face of [`inferred_requirement_pass`], for the
/// checks that run on a shared borrow.
///
/// The pass name is looked up in the symbol table's INTERN map (`lookup`), which is where
/// `register_pass` puts it — not through `try_resolve_symbol`, which searches DECLARED
/// qualified names and never finds a pass: MEASURED, that spelling answered `false` for
/// every inferred read, so each one counted as the author's declaration and silenced
/// NR6FJ's refusal of a slot nothing can fill.
pub fn is_inferred_requirement_read(kb: &KnowledgeBase, node: &NodeOccurrence) -> bool {
    node.synthesized_by().is_some_and(|by| {
        [INFERRED_REQUIREMENT_PASS, SORT_REQUIREMENT_READ_PASS].iter().any(|pass| {
            kb.symbols
                .lookup(pass)
                .is_some_and(|s| crate::kb::occurrence::PassId::from_symbol(s) == by)
        })
    })
}

/// WI-20260925-P7VP4 — A RULE-BODY CALL'S REQUIREMENT BECOMES A CONDITION OF THE CLAUSE
/// (`docs/design/requirement-channel.md` §5, "The call site drives it; `require[X]` is
/// only the explicit form"). For a call to a spec operation whose carrier is not known at
/// load, the clause gets the read its author would have written —
///
/// ```text
///   Desc.describe(?x, ?r)   ⇒   find_dictionary(Desc, Desc.describe, ?x, out: ?d),
///                                apply_within(fn = Desc.describe, args = (?x, ?r),
///                                             requirements = [?d])
/// ```
///
/// — immediately before the goal holding the call, with the call woven to dispatch
/// through it. The read is an ordinary one: a citation routes the caller's dictionary to
/// it (060-implementation §7.3, S2) and an uncited clause derives it from the carrier's
/// value, as value-directed dispatch did. So what inference changes is WHO MAY SUPPLY the
/// instance; for a clause no caller hands one to, the answers are the ones value dispatch
/// gives — a goal-position call whose arguments are not yet ground waits either way since
/// WI-20260926-CYNPE, measured for a spec-op goal and a slot goal
/// (`wi_p7vp4_rule_body_requirements_test`'s two delay rows). Decided by the user,
/// 2026-09-25: INFER, rather than refuse the clause until the author restates it.
///
/// WHERE A CALL GETS ONE: the read runs immediately before the goal holding the call — a body
/// goal, or a goal in a connective's proved slot (a branch, a negand, a quantifier's body, a
/// discharge's consequent), beside which it is placed, so a variable bound in that scope alone
/// is bound when the read runs. The walk reaches a call in the goal's value positions through
/// the argument lists of calls and data constructors, and under a lambda, `let`, `match` or
/// `if` ([`demand_walk_enters`]): the form runs with the dictionaries its goal's reads bound,
/// and a lambda's closure keeps them. A read every call of which is under a form is labelled
/// `in_form` ([`REQUIREMENT_IN_FORM_LABEL`]): where no provider is at the carrier it binds the
/// absence instead of failing, so a branch the form does not take costs the clause nothing. A
/// call naming a form's own binder is not the clause's to supply
/// ([`TypingEnv::clause_supplies_requirements`]) and gets none.
///
/// WHICH CALLS GET ONE is the typer's decision, read here and not made again
/// (requirement-channel.md §5.2): a call the typer leaves to its clause carries a
/// [`ClauseCondition`] — the dictionary of the spec it is dispatched through, or the slots of
/// its chain — and the typer refuses, pins or leaves alone every other. What is declined here is
/// the weave's own business:
///   * a spec the author already wrote a `require` for in this clause — that read covers its
///     calls exactly as it did (WI-1040);
///   * a callee with no reader for a woven call ([`collect_covered_calls`]' first gate), and a
///     call whose arguments do not align to its parameters, the typer's to refuse.
///
/// ONE READ PER CARRIER: calls sharing their carrier arguments share one dictionary, as
/// one written `require` covers every call at its carrier; calls at different carriers
/// get one each, since nothing says they are one instance.
pub(super) fn infer_rule_body_requirements(
    kb: &mut KnowledgeBase,
    // Calls refused already, by their clause and span: one call gets one diagnosis.
    refused_calls: &[(RuleId, Span)],
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    let Some(fd_sym) = find_dictionary_symbol(kb) else {
        return refused; // no `find_dictionary` — no clause can hold a read
    };
    let pass = inferred_requirement_pass(kb);
    let slots_pass = woven_slots_pass(kb);
    let conjunction_pass = kb.register_pass(INFERRED_CONJUNCTION_PASS);
    let labels = ReadLabels {
        in_form: kb.intern(REQUIREMENT_IN_FORM_LABEL),
        out: kb.intern(REQUIREMENT_OUT_LABEL),
        slot: kb.intern(REQUIREMENT_SLOT_LABEL),
        dict: kb.intern("dict"),
    };
    for rid in kb.live_rule_ids() {
        // An untagged EQUATION with no requirement declared is an inert law (`rule
        // isEmpty(?s) <=> eq(length(?s), 0)`, which this pass wove before it was excluded),
        // and a `@[simp]` one's guard is run by the rewriter, typed at the redex it matched
        // (`guard_goals_typed_at`). A guarded equation that declares its requirements (`rule
        // mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- EuclideanDomain[T = A], …, neq(?b,
        // zero)`) is a clause the resolver runs where a proof uses it, its guards' reads
        // supplied there: its calls take the dictionaries those reads bind. Nothing cites an
        // equation, so a call no guard of it covers takes no read of its own, and is left as
        // written.
        let equation = kb.has_equational_head(rid);
        if kb.is_fact(rid)
            || (equation && (kb.is_directional_equation(rid) || kb.rule_type_params(rid).is_empty()))
        {
            continue;
        }
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        // IDEMPOTENT by provenance: the typer is not guaranteed to run once per KB. A read
        // may stand in a connective's goal slot as well as at the top.
        if clause_requirement_reads(kb, fd_sym, &body)
            .iter()
            .any(|n| n.synthesized_by() == Some(pass))
        {
            continue;
        }
        let mut written: SmallVec<[Symbol; 2]> = SmallVec::new();
        for node in &body {
            collect_find_dictionary_bases(kb, node, fd_sym, &mut written);
        }
        // The goals a read can stand before: the body's own, and every goal in a connective's
        // PROVED slot beneath them — an `|` / `&` branch, a negand, a quantifier's body, a
        // discharge's consequent ([`nested_goals`]). Sites `0..body.len()` are the body's goals,
        // in order; the rest are nested ones.
        let mut sites: Vec<Rc<NodeOccurrence>> = body.clone();
        for goal in &body {
            nested_goals(kb, goal, &mut sites);
        }
        // Per SPEC-OP demand `(site, the demand)`, and per SLOT demand `(site, the call, its
        // arguments, its callee's chain)`, in site order.
        let mut demands: Vec<(usize, SpecDemand)> = Vec::new();
        let mut slot_calls: Vec<(usize, SlotDemand)> = Vec::new();
        for (gi, goal) in sites.iter().enumerate() {
            // `(node, is it the goal itself, is it under a form)` — a call under a `let`,
            // `match`, `if` or `lambda` is run by the evaluator inside that form, where only
            // a slot its read has bound reaches it.
            let mut stack: Vec<(Rc<NodeOccurrence>, bool, bool)> = vec![(Rc::clone(goal), true, false)];
            let mut found: Vec<SpecDemand> = Vec::new();
            let mut found_slots: Vec<SlotDemand> = Vec::new();
            while let Some((o, top, in_form)) = stack.pop() {
                let Some(expr) = o.as_expr() else { continue };
                if top || demand_walk_enters(expr) {
                    let under_form = in_form
                        || matches!(
                            expr,
                            Expr::Let { .. } | Expr::Match { .. } | Expr::If { .. } | Expr::Lambda { .. }
                        );
                    let mut children: SmallVec<[Rc<NodeOccurrence>; 8]> = SmallVec::new();
                    for_each_child(expr, |c| children.push(Rc::clone(c)));
                    let pos = if top {
                        BodyPos::Goal(GoalCommit::Top)
                    } else {
                        BodyPos::Value
                    };
                    let positions = child_body_positions(kb, expr, pos, children.len());
                    stack.extend(
                        children
                            .into_iter()
                            .zip(positions)
                            .filter(|(_, p)| *p == BodyPos::Value)
                            .map(|(c, _)| (c, false, under_form)),
                    );
                }
                let Expr::Apply {
                    functor,
                    pos_args,
                    named_args,
                    ..
                } = expr
                else {
                    continue;
                };
                // A call AT GOAL POSITION is woven only where a reader reads it woven
                // ([`woven_goal_has_reader`]).
                if top && !woven_goal_has_reader(kb, &o, *functor, pos_args, named_args) {
                    continue;
                }
                if let Some(mut demand) =
                    inferred_demand(kb, &o, *functor, pos_args, named_args, &written)
                {
                    demand.in_form = in_form;
                    found.push(demand);
                } else if let Some(mut demand) =
                    inferred_slot_demand(kb, &o, *functor, pos_args, named_args)
                {
                    demand.in_form = in_form;
                    found_slots.push(demand);
                }
            }
            // The walk pops children first; restore SOURCE order within the goal so the
            // witness of a shared read is the call written first.
            found.sort_by_key(|d| d.call.call.span.span.start);
            found_slots.sort_by_key(|d| d.call.call.span.span.start);
            demands.extend(found.into_iter().map(|d| (gi, d)));
            slot_calls.extend(found_slots.into_iter().map(|d| (gi, d)));
        }
        if demands.is_empty() && slot_calls.is_empty() {
            continue;
        }
        // Group by (spec, carrier arguments); the first call of a group is its witness. The
        // body's own goals share a read across goals, which runs before the first; a nested
        // goal's reads are its own, standing beside it in its slot, where the variables it
        // reads are bound.
        let top = body.len();
        // 060.1 §1 — a call at a type parameter the clause declares a guard of the spec at is
        // dispatched through that guard's dictionary, as one at a column typed by it is: `?h`
        // of `?l <=> cons(?h, ?t)` under `rule evenS[E](?l: List[T = E]) :- WeakOrd[T = E]`
        // is an `E`. It takes no read of its own.
        let guards: Vec<ClauseGuard> = if kb.rule_type_params(rid).is_empty() {
            Vec::new()
        } else {
            clause_requirement_reads(kb, fd_sym, &body)
                .iter()
                .filter_map(|read| {
                    let (spec, carrier, instance) = guard_read_parts(kb, read)?;
                    let out = Rc::clone(requirement_read_out(kb, fd_sym, read)?);
                    Some(ClauseGuard { spec, carrier, out, instance })
                })
                .collect()
        };
        // A clause whose guard the loader refused is refused for it, and what it lacks follows.
        let refused_load = kb.has_a_refused_guard(rid);
        let mut guarded: Vec<WeaveTarget> = Vec::new();
        // Per group, each call with its own conditions after the shared read.
        #[allow(clippy::type_complexity)]
        let mut groups: Vec<(usize, SpecDemand, Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)>)> = Vec::new();
        let mut reads_before: Vec<Vec<Rc<NodeOccurrence>>> = vec![Vec::new(); sites.len()];
        // The clause's reads of its sort's requirements for its calls, and those to place.
        let mut sort_held: Vec<(ClauseGuard, Option<Rc<NodeOccurrence>>)> = Vec::new();
        let mut sort_reads: Vec<Rc<NodeOccurrence>> = Vec::new();
        // The reads of the sort's requirements a call's bracket picked, by spec and instance.
        let mut picked_reads: Vec<(Symbol, TermId, Rc<NodeOccurrence>)> = Vec::new();
        for (gi, demand) in demands {
            // WI-20261216-P0R3N — the call's own `requires`, met by the clause as the call's
            // dictionary is: carried after it ([`own_conditions_of_dispatched_call`]).
            let own = match own_conditions_of_dispatched_call(
                kb,
                rid,
                fd_sym,
                equation,
                false,
                &guards,
                &mut OwnConditionReads {
                    sort_held: &mut sort_held,
                    sort_reads: &mut sort_reads,
                    picked_reads: &mut picked_reads,
                    reads: &mut reads_before[gi],
                },
                &demand.call,
                demand.of_the_sort.then_some(demand.spec),
            ) {
                Ok(own) => own,
                Err(refusal) => {
                    if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                        refused.push(refusal);
                    }
                    continue;
                }
            };
            // An equation's call whose own `requires` its guards do not meet is refused where a
            // guard would weave it; left as written, it owes nothing here.
            let (own, unmet) = match own {
                OwnConditions::Met(own) => (own, None),
                OwnConditions::Unmet(refusal) => (Vec::new(), Some(refusal)),
            };
            let mut unmet = unmet.filter(|_| !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)));
            let with_own = |dict: Rc<NodeOccurrence>| {
                let mut carried = vec![dict];
                carried.extend(own.iter().cloned());
                carried
            };
            if let Some(out) = declared_guard_of(kb, rid, &guards, &demand) {
                match unmet.take() {
                    Some(refusal) => refused.push(refusal),
                    None => guarded.push((demand.call.call, with_own(out), Weave::Within(None))),
                }
                continue;
            }
            // At an instance a provision builds from the guards (`Box[T = A]` under
            // `PartialEq[T = A]`), the call takes the dictionary it builds; at a guard's own
            // parameter, a spec the guard's chain holds (`eq` under `Eq[T = A]`) takes the
            // guard's sub-dictionary. A spec the chain holds at another instance is no guard's.
            if let Some(at) = demand.carriers.first().and_then(|c| c.inferred_type()) {
                let mut reads = Vec::new();
                if let Some(dict) =
                    composed_from_guards(kb, rid, &guards, demand.spec, &at, &demand.call.call, &mut reads)
                {
                    match unmet.take() {
                        Some(refusal) => refused.push(refusal),
                        None => {
                            reads_before[gi].extend(reads);
                            guarded.push((demand.call.call, with_own(dict), Weave::Within(None)));
                        }
                    }
                    continue;
                }
            }
            if equation {
                continue;
            }
            // Kernel-language §5.2 (the user, 2026-11-19) — a call at the sort's parameter that
            // two requirements the sort states with no name both fit (`Conv.conv(?x, ?r)` with
            // `?x: T` under `requires Conv[A = T, B = Int64]` and `requires Conv[A = T, B =
            // Bool]`) is refused: read from neither, as an operation's call is. One its bracket
            // picks (`Conv[A = T, B = Bool].conv(?x, ?r)`) reads that requirement, as a guard of
            // the clause is read and a citation fills.
            if clause_sort_supplies(kb, rid, demand.spec) {
                let slots = sort_param_slots(kb, rid);
                let slot = demand
                    .carriers
                    .first()
                    .and_then(|c| c.inferred_type())
                    .filter(|_| !slots.is_empty())
                    .and_then(|at| caller_slot_at(kb, rid, &at, &slots));
                if let Some(slot) = slot {
                    let bracket = call_recv_type_of(&demand.call.call).cloned();
                    match sort_requirement_for_call(kb, rid, demand.spec, slot, bracket.as_ref()) {
                        SortCallRequirement::Two(first, second) => {
                            if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                                refused.push(two_sort_requirements_fit(kb, rid, &demand.call, demand.spec, &first, &second));
                            }
                            continue;
                        }
                        SortCallRequirement::Named(first, second) => {
                            if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                                refused.push(two_named_sort_requirements_fit(kb, rid, &demand.call, demand.spec, first, second));
                            }
                            continue;
                        }
                        SortCallRequirement::Picked(stated) => {
                            let held = picked_reads
                                .iter()
                                .find(|(spec, at, _)| *spec == demand.spec && *at == stated)
                                .map(|(_, _, out)| Rc::clone(out));
                            let out = match held {
                                Some(out) => out,
                                None => {
                                    let (out, read) = sort_requirement_read_of(
                                        kb,
                                        rid,
                                        fd_sym,
                                        demand.spec,
                                        slot,
                                        stated,
                                        &demand.call.call,
                                    );
                                    sort_reads.extend(read);
                                    picked_reads.push((demand.spec, stated, Rc::clone(&out)));
                                    out
                                }
                            };
                            guarded.push((demand.call.call, with_own(out), Weave::Within(None)));
                            continue;
                        }
                        SortCallRequirement::Unpicked => {}
                    }
                }
            }
            // Asked of every spec, not only of one the sort's chain holds (WI-20261217-R4G9V): a
            // provision conditioned on what the sort requires builds the rest.
            {
                if let Some(at) = demand.carriers.first().and_then(|c| c.inferred_type()) {
                    let mut reads = Vec::new();
                    let mut placed = Vec::new();
                    match composed_from_sort_requirements(
                        kb,
                        rid,
                        fd_sym,
                        &mut sort_held,
                        demand.spec,
                        &at,
                        &demand.call.call,
                        &demand.call.call,
                        &mut reads,
                        &mut placed,
                    ) {
                        Ok(Some(dict)) => {
                            sort_reads.extend(placed);
                            reads_before[gi].extend(reads);
                            guarded.push((demand.call.call, with_own(dict), Weave::Within(None)));
                            continue;
                        }
                        Err((first, second)) => {
                            if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                                refused.push(two_named_sort_requirements_fit(kb, rid, &demand.call, demand.spec, first, second));
                            }
                            continue;
                        }
                        Ok(None) => {}
                    }
                }
            }
            // A receiver bracket that writes the spec's carrier at a concrete type fixes the
            // instance at the call (`FiniteCollection[C = List[T = String]].size(?ls, ?n)`), as
            // an argument at a concrete type does: its dictionary is built here, from the
            // provisions at the bracket's types, and nothing is read from the call's values when
            // it runs. Refused where the provisions build none.
            let fixed_at_the_call = call_recv_type_of(&demand.call.call).cloned().and_then(|instance| {
                let carrier = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(demand.spec))
                    .and_then(|key| spec_binding_value(kb, &instance, kb.local_name_of(key)))?;
                instance_is_concrete(kb, &carrier).then_some((instance, carrier))
            });
            if let Some((instance, carrier)) = fixed_at_the_call {
                match fetch_at_goal(kb, &instance, &carrier) {
                    Ok(dict) => {
                        let call = &demand.call.call;
                        let built = NodeOccurrence::new_expr(Expr::Spliced(dict), call.span, call.owner);
                        guarded.push((Rc::clone(call), with_own(built), Weave::Within(None)));
                    }
                    Err(why) => {
                        if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                            refused.push(bracket_builds_no_dictionary(kb, rid, &demand, &instance, why));
                        }
                    }
                }
                continue;
            }
            // A carrier typed at the spec itself — a spec that receives on itself, `size(s:
            // Sp)` — is dispatched by its value's sort, as an operation's parameter of that type
            // is (`operation viaSp(s: Sp) -> Int64 = Sp.dflt(s)` declares nothing): there is no
            // type parameter to declare it at.
            let typed_at_the_spec = demand.carriers.first().and_then(|c| c.inferred_type()).is_some_and(|ty| {
                sort_functor_of_view(kb, &ty).is_some_and(|s| same_sort_canonical(kb, s, demand.spec))
            });
            let at = demand.carriers.first().and_then(|c| c.inferred_type());
            // The clause's sort supplies its requirement at its own parameters (§5.3, "as the
            // sort's operations do"), not at another type its typing infers: `rule twin(x:
            // Option[T = Box], y: Option[T = Box]) :- y = x` in `sort Box requires PartialEq[T =
            // T]` compares two `Box[T = ?t]`s, `?t` no parameter of the sort, and declares
            // nothing there (the user, 2026-11-19: a rule takes no dictionary it does not
            // declare). The same clause outside the sort is refused for it.
            let sort_supplies_here = clause_sort_supplies(kb, rid, demand.spec)
                && at.as_ref().is_none_or(|at| type_over_sort_params(kb, rid, at));
            let unsupplied = !demand.of_the_sort
                && !typed_at_the_spec
                && !sort_supplies_here
                && !carried_by_a_named_slot(kb, rid, &demand);
            if unsupplied && at.as_ref().is_some_and(|at| type_reaches_the_head(kb, rid, at)) {
                if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                    refused.push(undeclared_requirement(kb, rid, &demand.call, demand.spec));
                }
                continue;
            }
            // Proposal 073 §6.2 — at a type no head column reaches, a variable the body binds,
            // no caller can pass the requirement, and none is read from the value when the call
            // runs: refused, as the clause's goal at such a type is.
            if unsupplied && !at.as_ref().is_some_and(|at| instance_is_concrete(kb, at)) {
                if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                    refused.push(open_call_requirement(kb, rid, &demand.call, demand.spec, at.is_some()));
                }
                continue;
            }
            let same = groups.iter_mut().find(|(g, w, _)| {
                (gi < top && *g < top || *g == gi)
                    && w.spec == demand.spec
                    && w.carriers.len() == demand.carriers.len()
                    && w.carriers
                        .iter()
                        .zip(&demand.carriers)
                        .all(|(a, b)| views_structurally_equal(kb, a, b))
            });
            match same {
                Some((_, w, calls)) => {
                    w.in_form &= demand.in_form;
                    calls.push((demand.call.call, own))
                }
                None => {
                    let call = Rc::clone(&demand.call.call);
                    groups.push((gi, demand, vec![(call, own)]));
                }
            }
        }
        let mut targets: Vec<WeaveTarget> = guarded;
        for (gi, witness, calls) in groups {
            let (read, out) = inferred_read(
                kb,
                rid,
                fd_sym,
                pass,
                &labels,
                witness.spec,
                &witness.call,
                None,
                witness.in_form,
            );
            reads_before[gi].push(read);
            for (call, own) in calls {
                let mut carried = vec![Rc::clone(&out)];
                carried.extend(own);
                targets.push((call, carried, Weave::Within(None)));
            }
        }
        // A SLOT demand gets one read per slot of the callee's chain, and the call carries
        // all of them, in chain order — the layout `call_op_bridged` reads them back in.
        for (gi, demand) in slot_calls {
            // 060.1 §1 — a slot at a type parameter the clause declares a guard of its spec at
            // is filled by that guard's dictionary, and one at an instance a provision builds
            // from the guards by the dictionary it builds; one the callee states at a concrete
            // instance, or one the clause's sort supplies, takes a read of its own; any other,
            // at a type the call's arguments give, is the clause's refusal.
            let entries = op_dict_entries(kb, demand.call.functor).entries().to_vec();
            let mut composed_reads = Vec::new();
            let routes: Vec<SlotRoute> = entries
                .iter()
                .map(|entry| slot_route(kb, rid, &guards, &demand.call, entry, &mut composed_reads))
                .collect();
            if equation && routes.iter().any(|r| !matches!(r, SlotRoute::Guard(_))) {
                continue;
            }
            if let Some((entry, route)) = entries
                .iter()
                .zip(&routes)
                .find(|(_, r)| matches!(r, SlotRoute::Undeclared | SlotRoute::Open))
            {
                if !refused_load && !refused_calls.contains(&(rid, demand.call.call.span.span)) {
                    refused.push(match route {
                        SlotRoute::Open => {
                            open_call_requirement(kb, rid, &demand.call, entry.required_sort, true)
                        }
                        _ => undeclared_requirement(kb, rid, &demand.call, entry.required_sort),
                    });
                }
                continue;
            }
            reads_before[gi].extend(composed_reads);
            let mut outs: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(demand.chain.len());
            for (k, spec) in demand.chain.iter().enumerate() {
                if let Some(SlotRoute::Guard(out)) = routes.get(k) {
                    outs.push(Rc::clone(out));
                    continue;
                }
                let (read, out) = inferred_read(
                    kb,
                    rid,
                    fd_sym,
                    pass,
                    &labels,
                    *spec,
                    &demand.call,
                    Some(k),
                    demand.in_form,
                );
                reads_before[gi].push(read);
                outs.push(out);
            }
            targets.push((demand.call.call, outs, Weave::Within(Some(slots_pass))));
        }
        // ONE pass over the ORIGINAL body, every target matched by identity there. Weaving
        // call after call instead lost any call whose subtree an earlier weave had rebuilt —
        // an outer call around a woven inner one — which `reassemble` hands back as a NEW
        // node the later identity match cannot find.
        //
        // A nested goal's reads are placed first, rebuilding the connectives above it
        // ([`place_nested_reads`]); the rebuild keeps every other node, so the weave below
        // still finds each call by identity.
        let nested: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)> = sites[top..]
            .iter()
            .cloned()
            .zip(reads_before.split_off(top))
            .filter(|(_, reads)| !reads.is_empty())
            .collect();
        let placed: Vec<Rc<NodeOccurrence>> = if nested.is_empty() {
            body.clone()
        } else {
            let and_sym = kb
                .try_resolve_symbol("anthill.kernel.and")
                .expect("a clause with a connective's goal slot has the kernel's `and`");
            body.iter()
                .map(|g| place_nested_reads(kb, g, &nested, and_sym, conjunction_pass))
                .collect()
        };
        let mut reached = vec![false; targets.len()];
        let new_body: Vec<Rc<NodeOccurrence>> =
            placed.iter().map(|g| weave_calls(g, &targets, &mut reached)).collect();
        debug_assert!(
            reached.iter().all(|r| *r),
            "P7VP4: an inferred demand's call was not found in its body"
        );
        let mut body_out: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(new_body.len() + sort_reads.len() + 2);
        body_out.extend(sort_reads);
        for (goal, reads) in new_body.into_iter().zip(reads_before) {
            body_out.extend(reads);
            body_out.push(goal);
        }
        kb.set_rule_body_nodes(rid, body_out);
    }
    refused
}

/// WI-20261129-AAGB8 — a query's goal `goal`, typed as a rule body's goal is, with each call of a
/// spec operation it leaves to a clause at a carrier typed at the spec itself (`Sp.size(?x)` at
/// `?x: Sp`, or at a pair a goal was built with) read off that carrier's instance, as
/// [`infer_rule_body_requirements`] reads it in a rule body: `find_dictionary(Sp, Sp.size, ?x,
/// out: ?d)` before the goal, and the call woven with `?d`. A value typed at a sort with abstract
/// values is an instance, and its dictionary was fixed where it was made (proposal 073 §2), so the
/// read chooses nothing; a value there that is no pair is an error where the read meets it, as in
/// a rule body. A query has no caller, but this is no requirement a caller passes.
///
/// A carrier that is a variable is read so only where the query DECLARES it at the spec,
/// `declared` (`?x: Sp`, read as a rule head's bound is read in its body, WI-20261124-C6VN0): a
/// variable only another goal's column types there is no caller's, and stays refused (073 §6.2).
/// Any other call left to a clause is left as it was, and `calls_left_to_a_clause` refuses it:
/// one at a carrier of an open type, and one under a form (`let`, `match`, `if`, `lambda`),
/// whose read a query has no slot for. `goal` itself where nothing is woven.
pub(super) fn weave_query_instance_reads(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    declared: &[VarId],
) -> Rc<NodeOccurrence> {
    let Some(fd_sym) = find_dictionary_symbol(kb) else {
        return Rc::clone(goal);
    };
    // The walk `infer_rule_body_requirements` makes of one goal: the goal and its value
    // positions, a form's calls apart.
    let mut found: Vec<SpecDemand> = Vec::new();
    let mut stack: Vec<(Rc<NodeOccurrence>, bool, bool)> = vec![(Rc::clone(goal), true, false)];
    while let Some((o, top, in_form)) = stack.pop() {
        let Some(expr) = o.as_expr() else { continue };
        if top || demand_walk_enters(expr) {
            let under_form = in_form
                || matches!(expr, Expr::Let { .. } | Expr::Match { .. } | Expr::If { .. } | Expr::Lambda { .. });
            let mut children: SmallVec<[Rc<NodeOccurrence>; 8]> = SmallVec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            let pos = if top { BodyPos::Goal(GoalCommit::Top) } else { BodyPos::Value };
            let positions = child_body_positions(kb, expr, pos, children.len());
            stack.extend(
                children
                    .into_iter()
                    .zip(positions)
                    .filter(|(_, p)| *p == BodyPos::Value)
                    .map(|(c, _)| (c, false, under_form)),
            );
        }
        let Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } = expr
        else {
            continue;
        };
        if in_form || (top && !woven_goal_has_reader(kb, &o, *functor, pos_args, named_args)) {
            continue;
        }
        let Some(demand) = inferred_demand(kb, &o, *functor, pos_args, named_args, &[]) else {
            continue;
        };
        // At a carrier typed at the spec itself, as the rule body's `typed_at_the_spec`.
        let typed_at_the_spec = !demand.of_the_sort
            && demand.carriers.first().and_then(|c| c.inferred_type()).is_some_and(|ty| {
                sort_functor_of_view(kb, &ty).is_some_and(|s| same_sort_canonical(kb, s, demand.spec))
            });
        let no_undeclared_variable = demand.carriers.iter().all(|c| match c.as_expr() {
            Some(Expr::Var(Var::Global(v))) => declared.contains(v),
            Some(Expr::Var(_)) => false,
            _ => true,
        });
        if typed_at_the_spec && no_undeclared_variable {
            found.push(demand);
        }
    }
    if found.is_empty() {
        return Rc::clone(goal);
    }
    // Source order, so a read shared by two calls is the first call's.
    found.sort_by_key(|d| d.call.call.span.span.start);
    let pass = inferred_requirement_pass(kb);
    // A name no query writes: a query's variables are typed and answered by name, and the read's
    // is the query's own, as the clause's `dict` is the clause's (a De Bruijn slot there).
    let (out_label, dict_label) = (kb.intern(REQUIREMENT_OUT_LABEL), kb.intern("__instance_dict"));
    let mut reads: Vec<Rc<NodeOccurrence>> = Vec::new();
    // One read per spec and carrier arguments, as a clause shares one.
    let mut groups: Vec<(Symbol, Vec<Rc<NodeOccurrence>>, Rc<NodeOccurrence>)> = Vec::new();
    let mut targets: Vec<WeaveTarget> = Vec::new();
    for demand in found {
        let shared = groups.iter().find(|(spec, carriers, _)| {
            *spec == demand.spec
                && carriers.len() == demand.carriers.len()
                && carriers.iter().zip(&demand.carriers).all(|(a, b)| views_structurally_equal(kb, a, b))
        });
        let out = match shared {
            Some((_, _, out)) => Rc::clone(out),
            None => {
                let DemandCall { call, functor, args } = &demand.call;
                let node = |e: Expr| NodeOccurrence::new_expr(e, call.span, call.owner);
                // A variable of the query's own, as `inferred_read` adds one to the clause.
                let out = node(Expr::Var(Var::Global(kb.fresh_var(dict_label))));
                let mut read_args = vec![node(Expr::Ref(demand.spec)), node(Expr::Ref(*functor))];
                read_args.extend(args.iter().cloned());
                reads.push(NodeOccurrence::synthesized_expr(
                    Expr::Apply {
                        recv_type: None,
                        functor: fd_sym,
                        pos_args: read_args,
                        named_args: vec![(out_label, Rc::clone(&out))],
                        type_args: Vec::new(),
                    },
                    Rc::clone(call),
                    pass,
                    call.owner,
                ));
                groups.push((demand.spec, demand.carriers.clone(), Rc::clone(&out)));
                out
            }
        };
        targets.push((Rc::clone(&demand.call.call), vec![out], Weave::Within(None)));
    }
    let mut reached = vec![false; targets.len()];
    let woven = weave_calls(goal, &targets, &mut reached);
    // A read with no call to take it would leave the call refused for a reason that is not its
    // own: the weave finding every call it chose is an invariant, held in every build.
    assert!(reached.iter().all(|r| *r), "a query's woven call was not found in its goal");
    let and_sym = kb
        .try_resolve_symbol("anthill.kernel.and")
        .expect("a query whose goal takes a read has the kernel's `and`");
    let conjunction_pass = kb.register_pass(INFERRED_CONJUNCTION_PASS);
    reads.into_iter().rev().fold(woven, |rest, read| {
        NodeOccurrence::synthesized_expr(
            Expr::Apply {
                recv_type: None,
                functor: and_sym,
                pos_args: vec![read, rest],
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            Rc::clone(goal),
            conjunction_pass,
            goal.owner,
        )
    })
}

/// 060.1 §8.2 and §3 — does the sort clause `rid` is written in supply `spec` with nothing
/// declared: the spec itself, whose laws read it at its own parameter, or a sort that
/// requires it, whose rules read its requirement as its operations do?
pub(super) fn clause_sort_supplies(kb: &KnowledgeBase, rid: RuleId, spec: Symbol) -> bool {
    let domain = kb.rule_domain(rid);
    same_sort_canonical(kb, domain, spec)
        || transitive_required_sorts(kb, domain)
            .iter()
            .any(|s| same_sort_canonical(kb, *s, spec))
}

/// Is `at`, a type clause `rid`'s typing stamped on a call's carrier, one the clause's sort can
/// supply its requirement at: built from the sort's parameters alone — each type variable it
/// names one of them ([`sort_param_slots`]) — or from none. A bare variable the typing gave an
/// expression and no clause variable (`lub(?a, top)`'s result, a generic call's) is a type it did
/// not read, not another one, and answers as before; the type of an untyped variable of the
/// clause (`?x` of `rule anyLinked(?x, ?y)`), or a type over another variable (`Box[T = ?t]`),
/// is another type, which the clause declares nothing at.
fn type_over_sort_params(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> bool {
    let mut vars: Vec<VarId> = Vec::new();
    type_global_vars(kb, at, &mut vars);
    if vars.is_empty() {
        return true;
    }
    let slots = sort_param_slots(kb, rid);
    let at_params = !slots.is_empty()
        && vars
            .iter()
            .all(|&v| caller_slot_at(kb, rid, &Value::Var(Var::Global(v)), &slots).is_some());
    if at_params {
        return true;
    }
    let ViewHead::Var(Var::Global(bare)) = at.head(kb) else {
        return false;
    };
    let typed_a_variable = clause_var_stamps(kb, rid).iter().any(|(_, ty)| {
        let mut named: Vec<VarId> = Vec::new();
        type_global_vars(kb, ty, &mut named);
        named.contains(&bare)
    });
    !typed_a_variable
}

/// 060.1 §1 — the refusal of a rule-body call that needs a dictionary of `spec` at a type the
/// clause declares no requirement at: a rule takes a dictionary only where it declares one.
fn undeclared_requirement(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
) -> (TypeError, Option<crate::span::SourceId>) {
    let spec_name = short_name_of(kb.qualified_name_of(spec));
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!(
            "a requirement of `{spec_name}` the clause declares, at the type the call of `{op}` is at",
            op = kb.qualified_name_of(call.functor),
        ),
        format!(
            "the clause declares none, and a rule takes no dictionary it does not declare: {}",
            crate::parse::desugar_target::DECLARE_A_REQUIREMENT,
        ),
    )
}

/// The refusal of `demand`'s call at the sort's parameter, which two requirements the sort
/// states with no name both fit, `first` and `second` (kernel-language §5.2).
fn two_sort_requirements_fit(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    first: &str,
    second: &str,
) -> (TypeError, Option<crate::span::SourceId>) {
    let spec_name = short_name_of(kb.qualified_name_of(spec)).to_owned();
    let member = short_name_of(kb.qualified_name_of(call.functor)).to_owned();
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!("one requirement of `{spec_name}` the clause's sort states, at the type the call of `{member}` is at"),
        format!(
            "the sort states two with no name the call fits, `{first}` and `{second}` — two \
             dictionaries — and nothing the call writes tells them apart: write the one meant in \
             the call's bracket, `{spec_name}[…].{member}(…)`, or name the two requirements and \
             call through the name"
        ),
    )
}

/// The refusal of `demand`'s call at the sort's parameter where the sort states its spec at that
/// instance under two names, `first` and `second` (`requires Plus: Mon[T = T]`, `requires Times:
/// Mon[T = T]`): two dictionaries, and the call names neither — as an operation body's call is
/// refused (WI-20261013-50ZMN). Until this the clause took ONE dictionary of the spec from its
/// caller and the names said nothing (the user, 2026-12-17: "yes, refuse"). A rule body has no
/// spelling yet that names one of the sort's: `Plus.combine(…)` and the bracket `[Mon = Plus]`
/// are read in an operation body only. What it can write is a requirement of its own, at a type
/// parameter of its own, which whoever cites the rule gives — the repair the message names. The
/// two may be the sort's own, held beneath them (`A: Ord[T]`, `B: Ord[T]`, a call of `WeakOrd`'s),
/// or stated by a sort it requires (`Ring requires Semi[T]`): the message says the sort's
/// requirements hold them, and names no spelling through them.
fn two_named_sort_requirements_fit(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    first: Symbol,
    second: Symbol,
) -> (TypeError, Option<crate::span::SourceId>) {
    let spec_name = short_name_of(kb.qualified_name_of(spec)).to_owned();
    let member = short_name_of(kb.qualified_name_of(call.functor)).to_owned();
    let (first, second) = (kb.local_name_of(first).to_owned(), kb.local_name_of(second).to_owned());
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!("one requirement of `{spec_name}` the clause's sort states, at the type the call of `{member}` is at"),
        format!(
            "the sort's requirements hold two under two names the call needs, `{first}` and \
             `{second}` — two dictionaries — and the call names neither. A rule body reads no \
             requirement of its sort by name: give the rule a type parameter and a requirement \
             of its own, which whoever cites it gives — `rule r[A](?x: A, …) :- require m: \
             {spec_name}[…], m.{member}(…)`"
        ),
    )
}

/// The refusal of `demand`'s call, whose receiver bracket writes `instance` at a concrete type
/// where the provisions build no dictionary: `why` is what the fetch says (nothing provides it
/// there, or two do).
fn bracket_builds_no_dictionary(
    kb: &KnowledgeBase,
    rid: RuleId,
    demand: &SpecDemand,
    instance: &Value,
    why: String,
) -> (TypeError, Option<crate::span::SourceId>) {
    call_requirement_refusal(
        kb,
        rid,
        &demand.call,
        demand.spec,
        format!(
            "a `{}` the provisions build at the instance the call's bracket writes, `{}`",
            short_name_of(kb.qualified_name_of(demand.spec)),
            type_display_name_value(kb, instance),
        ),
        why,
    )
}

/// A refusal of rule-body `call`, a call of `spec` in clause `rid`, located at the call.
fn call_requirement_refusal(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    expected: String,
    actual: String,
) -> (TypeError, Option<crate::span::SourceId>) {
    let relation = match kb.rule_head_value(rid) {
        Value::Term { id, .. } => kb.head_functor(*id).unwrap_or(spec),
        _ => spec,
    };
    (
        TypeError::Other {
            site: TypeError::here(),
            span: Some(call.call.span.span),
            context: TypeErrorContext::Rule {
                name: relation,
                field: RuleField::Body,
            },
            expected,
            // An equality no type reaches is one `===` could have written.
            actual: format!("{actual}{}", structural_equality_hint(kb, call.functor)),
        },
        Some(call.call.span.source),
    )
}

/// The refusal of `call`, a rule-body call of `spec` at a type nothing at the call fixes, where
/// no caller can pass the requirement and none is read from the value when the call runs
/// (proposal 073 §6.2): a type no head column of clause `rid` reaches, a variable its body
/// binds (`typed`), or a carrier the clause's typing gives no type.
fn open_call_requirement(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    typed: bool,
) -> (TypeError, Option<crate::span::SourceId>) {
    let spec_name = short_name_of(kb.qualified_name_of(spec));
    let at = if typed {
        "the call is at a type no head column of the clause reaches, a variable its body binds"
    } else {
        "the clause's typing gives the call's argument at the spec's carrier no type"
    };
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!(
            "a requirement of `{spec_name}` fixed where the call of `{op}` is written",
            op = kb.qualified_name_of(call.functor),
        ),
        format!(
            "{at}, so no caller can pass the dictionary, and none is read from the value when the \
             call runs — give the variable a type, or put it in a head column and declare the \
             requirement there"
        ),
    )
}

/// The goals in a connective's PROVED slots beneath `goal`, at every depth, pushed onto `out`
/// in pre-order: an `|` / `&` branch, a negand, a quantifier's body and a discharge's consequent
/// (each component of a slot the table wraps in `tuple(…)`), but no hypothesis and no binder
/// ([`proved_goal_children`]).
pub(super) fn nested_goals(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>, out: &mut Vec<Rc<NodeOccurrence>>) {
    let Some(expr) = goal.as_expr() else { return };
    for child in proved_goal_children(kb, expr) {
        out.push(Rc::clone(&child));
        nested_goals(kb, &child, out);
    }
}

/// `goal` with each nested goal of `nested` given its reads, as `and(read, …, goal)` where the
/// goal stands — a component of a slot the table wraps in `tuple(…)`, or the slot itself. The
/// connectives above a placement are rebuilt; every other node is kept, so a call is still found
/// by identity.
fn place_nested_reads(
    kb: &KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    nested: &[(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)],
    and_sym: Symbol,
    pass: crate::kb::occurrence::PassId,
) -> Rc<NodeOccurrence> {
    map_proved_children(kb, goal, &|kb, n| place_reads_at(kb, n, nested, and_sym, pass))
}

/// One goal of a connective's slot with its reads before it ([`place_nested_reads`]), its own
/// slots placed in turn; `None` for a goal given no reads, whose slots the walk descends.
fn place_reads_at(
    kb: &KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    nested: &[(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)],
    and_sym: Symbol,
    pass: crate::kb::occurrence::PassId,
) -> Option<Rc<NodeOccurrence>> {
    let (_, reads) = nested.iter().find(|(site, _)| Rc::ptr_eq(site, goal))?;
    let inner = map_proved_children(kb, goal, &|kb, n| place_reads_at(kb, n, nested, and_sym, pass));
    Some(reads.iter().rev().fold(inner, |rest, read| {
        NodeOccurrence::synthesized_expr(
            Expr::Apply {
                recv_type: None,
                functor: and_sym,
                pos_args: vec![Rc::clone(read), rest],
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            Rc::clone(goal),
            pass,
            goal.owner,
        )
    }))
}

/// `goal` with every goal `f` answers for replaced by its answer, descending through the
/// proved slots of the connectives above it ([`map_proved_children`]); every other node is
/// kept, so a goal is found by identity.
pub(super) fn map_proved_goals(
    kb: &KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    f: &dyn Fn(&KnowledgeBase, &Rc<NodeOccurrence>) -> Option<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    match f(kb, goal) {
        Some(replaced) => replaced,
        None => map_proved_children(kb, goal, f),
    }
}

/// `goal` with each goal in its proved slots — each component of a slot the table wraps in
/// `tuple(…)`, or the slot itself — mapped by [`map_proved_goals`]; `goal` itself is not asked.
/// The connectives above a replaced goal are rebuilt, and a goal nothing under it moved is
/// handed back as it is.
pub(super) fn map_proved_children(
    kb: &KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    f: &dyn Fn(&KnowledgeBase, &Rc<NodeOccurrence>) -> Option<Rc<NodeOccurrence>>,
) -> Rc<NodeOccurrence> {
    let Some((functor, pos_args, _)) = goal.as_expr().and_then(expr_call_parts) else {
        return Rc::clone(goal);
    };
    let slots = kb.goal_slot_readings(functor, pos_args.len());
    if slots.is_empty() {
        return Rc::clone(goal);
    }
    // A node's children in `for_each_child` order: its positional arguments first.
    let children_of = |n: &Rc<NodeOccurrence>| {
        let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
        if let Some(expr) = n.as_expr() {
            for_each_child(expr, |c| children.push(Rc::clone(c)));
        }
        children
    };
    let mut children = children_of(goal);
    let mut changed = false;
    for slot in slots.iter().filter(|s| s.reading == crate::kb::SlotReading::Proved) {
        let Some(child) = pos_args.get(slot.index) else {
            continue;
        };
        let parts = slot.tuple_wrapped.then(|| goal_tuple_parts(kb, child)).flatten();
        let mapped = match parts {
            Some(parts) => {
                let mut parts_now = children_of(child);
                let mut moved = false;
                for (i, part) in parts.iter().enumerate() {
                    let m = map_proved_goals(kb, part, f);
                    moved |= !Rc::ptr_eq(&m, part);
                    parts_now[i] = m;
                }
                if moved {
                    crate::kb::simp_rewrite::reassemble(child, &parts_now)
                } else {
                    Rc::clone(child)
                }
            }
            None => map_proved_goals(kb, child, f),
        };
        changed |= !Rc::ptr_eq(&mapped, child);
        children[slot.index] = mapped;
    }
    if changed {
        crate::kb::simp_rewrite::reassemble(goal, &children)
    } else {
        Rc::clone(goal)
    }
}

/// A clause's requirement reads, in the one order every reader takes them in: the body's goals
/// in order, each preceded by the reads that stand before it, and within a goal the reads in its
/// connectives' PROVED slots, in pre-order. The citation computes a route per read in this order
/// (`citation_requirement_routes`), the resolver binds the routes in it (`bind_citation_reads`),
/// and the routes are counted and their specs read by it ([`requirement_read_counts`],
/// [`requirement_read_specs`]).
pub(crate) fn clause_requirement_reads(
    kb: &KnowledgeBase,
    fd: Symbol,
    body: &[Rc<NodeOccurrence>],
) -> Vec<Rc<NodeOccurrence>> {
    fn visit(
        kb: &KnowledgeBase,
        fd: Symbol,
        node: &Rc<NodeOccurrence>,
        out: &mut Vec<Rc<NodeOccurrence>>,
    ) {
        if requirement_read_out(kb, fd, node).is_some() {
            out.push(Rc::clone(node));
            return;
        }
        if let Some(expr) = node.as_expr() {
            for child in proved_goal_children(kb, expr) {
                visit(kb, fd, &child, out);
            }
        }
    }
    let mut out = Vec::new();
    for node in body {
        visit(kb, fd, node, &mut out);
    }
    out
}

/// A rule-body goal riding in its citation marker, `__within_requirements(goal, relation, d₀
/// … dₙ₋₁)` (WI-20261102-ATVC1), read off the occurrence: one slot per position of
/// `relation`'s layout.
pub(crate) struct GoalMarker<'a> {
    pub(crate) goal: &'a Rc<NodeOccurrence>,
    pub(crate) relation: Symbol,
    pub(crate) slots: &'a [Rc<NodeOccurrence>],
}

/// The citation marker `node` is, or `None` for any other node.
pub(crate) fn goal_marker<'a>(kb: &KnowledgeBase, node: &'a NodeOccurrence) -> Option<GoalMarker<'a>> {
    let Some(Expr::Apply {
        functor, pos_args, ..
    }) = node.as_expr()
    else {
        return None;
    };
    if pos_args.len() < 2
        || kb.builtin_of(*functor) != Some(crate::kb::resolve::BuiltinTag::WithinRequirements)
    {
        return None;
    }
    // The relation's bare name, read through the view as the resolver's reader of the marker
    // reads it (`within_requirements_args`): `Ref(r)` and the nullary application `r()` are one
    // term, and a goal materialized from another carrier comes as the second.
    let relation = match crate::kb::term_view::TermView::head(&pos_args[1], kb) {
        ViewHead::Ident(functor) | ViewHead::Functor { functor, pos_arity: 0, .. } => functor,
        _ => unreachable!(
            "a goal's citation marker names its relation by a symbol: {:?}",
            pos_args[1].as_expr()
        ),
    };
    Some(GoalMarker {
        goal: &pos_args[0],
        relation,
        slots: &pos_args[2..],
    })
}

/// The labels an inferred read is spelled with, interned once per pass.
struct ReadLabels {
    /// The read of a call under a form ([`REQUIREMENT_IN_FORM_LABEL`]).
    in_form: Symbol,
    out: Symbol,
    slot: Symbol,
    dict: Symbol,
}

/// A call [`infer_rule_body_requirements`] reads a condition for: the occurrence, its
/// operation, and its arguments in the operation's PARAMETER order — aligned once, by the
/// predicate that admitted the call ([`align_call_args_to_params`]), and read as they stand
/// by everything after it.
struct DemandCall {
    call: Rc<NodeOccurrence>,
    functor: Symbol,
    args: Vec<Rc<NodeOccurrence>>,
}

/// A SPEC-OP demand ([`inferred_demand`]): the spec its instance is read at, and the call's
/// CARRIER arguments, which say which calls share one read.
struct SpecDemand {
    call: DemandCall,
    spec: Symbol,
    carriers: Vec<Rc<NodeOccurrence>>,
    /// The call stands under a form, which may not run it: its read binds the absence a
    /// missing provider leaves instead of failing ([`REQUIREMENT_IN_FORM_LABEL`]). A group's
    /// read is so only when every call it serves is.
    in_form: bool,
    /// A read of the requirement of the sort the rule is written in, at no carrier
    /// ([`ClauseCondition::SortRequires`]).
    of_the_sort: bool,
}

/// A guard clause `rid` declares (060.1 §1), as the weave reads it: its spec, the frame slot of
/// the type parameter it is at, the variable its read binds, and its instance as written, the
/// clause's type parameters at their frame slots.
struct ClauseGuard {
    spec: Symbol,
    carrier: u32,
    out: Rc<NodeOccurrence>,
    instance: Value,
}

/// 060.1 §1 — the dictionary of `spec` at `at`, an instance over clause `rid`'s type parameters
/// that no guard states, as the provisions build it from the guards: `=` at `Box[T = A]` under
/// `PartialEq[T = A]` is `Box`'s `PartialEq` holding the guard's dictionary as its condition, as
/// an operation body's call at `Box[T = A]` under `requires PartialEq[T = A]` is. A condition a
/// guard holds in its spec's chain (`PartialEq[T = A]` of `Eq[T = A]`) is that sub-dictionary,
/// read by a goal pushed onto `reads`, which stands before the call — and so is `spec` itself at
/// the guard's own parameter (§5.3: `eq(?x, ?y)` under `Eq[T = A]`, `?x: A`). `None` where `at`
/// is no such instance, or the provisions build none from the guards.
fn composed_from_guards(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    guards: &[ClauseGuard],
    spec: Symbol,
    at: &Value,
    site: &Rc<NodeOccurrence>,
    reads: &mut Vec<Rc<NodeOccurrence>>,
) -> Option<Rc<NodeOccurrence>> {
    if guards.is_empty() || instance_is_concrete(kb, at) {
        return None;
    }
    // Each variable of `at` is one of the clause's type parameters, as its typing names it.
    let mut vars: Vec<VarId> = Vec::new();
    type_global_vars(kb, at, &mut vars);
    let mut opened: HashMap<u32, VarId> = HashMap::new();
    for v in vars {
        let param = clause_param_slot_at(kb, rid, &Value::Var(Var::Global(v)))?;
        opened.insert(param, v);
    }
    // The guards at those parameters, each instance opened at the variables the typing names
    // the parameters with, are the scope the instance's conditions are answered from. The
    // parameters are rigid there, as an operation's are in its body: the guard at `A` answers
    // `A`, and not every instance `A` could be.
    let frame: Vec<VarId> = kb
        .rule_globals(rid)
        .iter()
        .rev()
        .enumerate()
        .map(|(i, &own)| opened.get(&(i as u32)).copied().unwrap_or(own))
        .collect();
    let rigids: Vec<(VarId, TermId)> = opened
        .values()
        .map(|&v| (v, kb.alloc(Term::Var(Var::Rigid(v)))))
        .collect();
    let held: Vec<&ClauseGuard> = guards.iter().filter(|g| opened.contains_key(&g.carrier)).collect();
    let mut entries: Vec<RequiresEntry> = Vec::with_capacity(held.len());
    for g in &held {
        let instance = crate::kb::node_occurrence::open_value_type(kb, &g.instance, &frame).0;
        entries.push(RequiresEntry {
            required_sort: g.spec,
            spec: requirement_spec_view(kb, g.spec, &instance)?,
            supply: SupplySource::Required,
            binder: None,
        });
    }
    // As an operation body's goal: the call's instance at the rigid parameters, the scope's
    // entries at their variables, and `param_rigids` joining the two.
    let params: Vec<VarId> = opened.values().copied().collect();
    let at_written = at.clone();
    let at = rewrite_type_leaves(kb, at, &|kb, leaf| match leaf.head(kb) {
        ViewHead::Var(Var::Global(v)) if params.contains(&v) => Some(Value::term(kb.alloc(Term::Var(Var::Rigid(v))))),
        _ => None,
    })
    .unwrap_or_else(|| at.clone());
    if entries.is_empty() {
        return None;
    }
    let spec = kb.canonical_sort_sym(spec);
    let param = spec_carrier_param_or_sole(kb, spec)?;
    let spec_qn = kb.qualified_name_of(spec).to_string();
    let short = kb.local_name_of(param).to_owned();
    let goal = SortGoal {
        spec_sort: spec,
        bindings: smallvec::smallvec![(spec_param_key(kb, &spec_qn, &short, param), at)],
        carrier: None,
        left_open: SmallVec::new(),
    };
    let empty = Substitution::new();
    let sigma = SigmaCtx {
        subst: &empty,
        param_rigids: &rigids,
    };
    // At the parameter itself, a guard whose spec holds `spec` in its chain answers it
    // (`PartialEq[T = A]` of `EuclideanDomain[T = A]`, `PartialOrd[T = A]` of `WeakOrd[T =
    // A]`): its sub-dictionary, read off the guard's dictionary by `Dictionary.sub`. The guard
    // is what the citation chose (`cmpOrd[A = Int64, Ord = Descending]`), and its chain is that
    // choice's (§8.7): `WeakOrd.compare` under `Ord[T = A]` runs `Descending`'s. Nothing is read
    // from the call's values.
    let at_parameter = clause_param_slot_at(kb, rid, &at_written).is_some();
    let tree = if at_parameter {
        let scope = ResolutionScope {
            available_requires: &entries,
            sigma: Some(&sigma),
            pin: None,
            sub_goal_requires: &[],
        };
        // The call fixes the carrier and nothing else of the spec: what the guard's chain
        // writes for the rest (`Iterable[C = C, Element = Element, E = E]` of
        // `FiniteCollection[C = A]`) is the guard's, and the goal leaves it open.
        let goal = SortGoal {
            left_open: sort_type_params_as_pairs(kb, spec)
                .iter()
                .map(|(p, _)| *p)
                .filter(|p| *p != param)
                .collect(),
            ..goal
        };
        match scope_chain_cover(kb, &scope, &goal) {
            Some((scope_index, projection)) => ResolvedRequiresNode::FromScope {
                scope_index,
                spec_sort: spec,
                projection,
            },
            // WI-20261217-R4G9V — and where no guard's chain holds it, a provision whose
            // conditions the guards answer builds it, as at an instance over the parameter
            // below and as an operation body's call does: `gt(?a, ?b)` under `WeakOrd[T = A]`
            // takes `WeakOrd provides PartialOrd[…] :- WeakOrd[T]` (kernel-language §5.1) at
            // the guard. `WeakOrd`'s chain held `PartialOrd` until then (`requires
            // PartialOrd[T]`), and the call was answered off it.
            None => {
                let scope = ResolutionScope {
                    available_requires: &[],
                    sigma: Some(&sigma),
                    pin: None,
                    sub_goal_requires: &entries,
                };
                let ResolutionResult::Resolved(tree) = resolve(kb, &goal, &scope) else {
                    return None;
                };
                tree
            }
        }
    } else {
        let scope = ResolutionScope {
            available_requires: &[],
            sigma: Some(&sigma),
            pin: None,
            sub_goal_requires: &entries,
        };
        let ResolutionResult::Resolved(tree) = resolve(kb, &goal, &scope) else {
            return None;
        };
        tree
    };
    composed_dictionary_node(kb, rid, &tree, &held, site, reads)
}

/// The frame slot of the type parameter of clause `rid` that `at` is: one its head introduces
/// ([`caller_param_at`]), or a parameter of the sort it is written in ([`sort_param_slots`]).
fn clause_param_slot_at(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> Option<u32> {
    caller_param_at(kb, rid, at).or_else(|| {
        let slots = sort_param_slots(kb, rid);
        if slots.is_empty() {
            return None;
        }
        caller_slot_at(kb, rid, at, &slots)
    })
}

/// Kernel-language §5.3 — A RULE OF A SORT HOLDS THE REQUIREMENTS ITS SORT STATES, as the
/// sort's operations do: a call of clause `rid` at an instance built over the sort's parameters
/// (`?y = ?x` at `Self`, `Box[T = T]`, in `sort Box requires PartialEq[T = T]`) takes the
/// dictionary the provisions build there from the sort's requirements at those parameters, each
/// read as a guard of the clause is ([`sort_requirements_at_slot`]) and filled where the rule is
/// cited. `held` keeps the clause's reads of them across its calls, each with the read to place
/// before the body where the clause held none (taken out of it once placed). A call at the
/// parameter itself is the sort's requirement already ([`call_read_is_the_sorts_requirement`]),
/// and is left to it. `None` where `at` is no such instance, or the provisions build none.
///
/// `Err` with the two names where the provisions build none from what the sort states once, and
/// one would be built from a requirement the sort states under two names at a slot of `at`
/// (`requires Plus: Mon[T]`, `requires Times: Mon[T]`, a call at `Box[E = T]` under `Box
/// provides Mon[…] :- Mon[T = E]`): which of the two is not said, and the call is refused, as an
/// operation body's is (the user, 2026-12-17). It took one from its caller before.
#[allow(clippy::too_many_arguments)]
fn composed_from_sort_requirements(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd_sym: Symbol,
    held: &mut Vec<(ClauseGuard, Option<Rc<NodeOccurrence>>)>,
    spec: Symbol,
    at: &Value,
    site: &Rc<NodeOccurrence>,
    anchor: &Rc<NodeOccurrence>,
    reads: &mut Vec<Rc<NodeOccurrence>>,
    placed: &mut Vec<Rc<NodeOccurrence>>,
) -> Result<Option<Rc<NodeOccurrence>>, (Symbol, Symbol)> {
    // At the sort's own parameter too (WI-20261217-R4G9V), for a spec its chain does not hold:
    // a provision whose conditions the requirements answer builds it (`composed_from_guards`)
    // — `gt` at `T` under `requires Ord[T = T]`, through `WeakOrd provides PartialOrd[…] :-
    // WeakOrd[T]`.
    let slots = sort_param_slots(kb, rid);
    if slots.is_empty()
        || instance_is_concrete(kb, at)
        || (caller_slot_at(kb, rid, at, &slots).is_some() && clause_sort_supplies(kb, rid, spec))
    {
        // At the parameter, a spec the sort's chain holds is the shared read's below, as it
        // was: only one the chain does not hold is built here (MEASURED: built here too, the
        // clause took two variables more, `wi_fheek_…::an_own_variable_of_a_declared_sort_…`).
        return Ok(None);
    }
    let mut vars: Vec<VarId> = Vec::new();
    type_global_vars(kb, at, &mut vars);
    let mut at_slots: Vec<u32> = Vec::new();
    for v in vars {
        let Some(slot) = caller_slot_at(kb, rid, &Value::Var(Var::Global(v)), &slots) else {
            return Ok(None);
        };
        at_slots.push(slot);
    }
    for &slot in &at_slots {
        if held.iter().any(|(g, _)| g.carrier == slot) {
            continue;
        }
        for (req_spec, instance, out, read) in sort_requirements_at_slot(kb, rid, fd_sym, slot, anchor) {
            held.push((ClauseGuard { spec: req_spec, carrier: slot, out, instance }, read));
        }
    }
    let guards: Vec<ClauseGuard> = held
        .iter()
        .filter(|(g, _)| at_slots.contains(&g.carrier))
        .map(|(g, _)| ClauseGuard {
            spec: g.spec,
            carrier: g.carrier,
            out: Rc::clone(&g.out),
            instance: g.instance.clone(),
        })
        .collect();
    let Some(dict) = composed_from_guards(kb, rid, &guards, spec, at, site, reads) else {
        // What the sort states under two names is no guard here (`sort_requirements_at_slot`):
        // built with one of such a pair, the dictionary is the one that pair does not say.
        for &slot in &at_slots {
            for (named_spec, instance, first, second) in sort_requirements_named_twice_at_slot(kb, rid, slot) {
                let mut trial: Vec<ClauseGuard> = guards
                    .iter()
                    .map(|g| ClauseGuard {
                        spec: g.spec,
                        carrier: g.carrier,
                        out: Rc::clone(&g.out),
                        instance: g.instance.clone(),
                    })
                    .collect();
                // The read is never placed: the trial's dictionary is thrown away, so the guard's
                // variable is a stand-in.
                trial.push(ClauseGuard {
                    spec: named_spec,
                    carrier: slot,
                    out: Rc::clone(anchor),
                    instance,
                });
                let mut scratch = Vec::new();
                if composed_from_guards(kb, rid, &trial, spec, at, site, &mut scratch).is_some() {
                    return Err((first, second));
                }
            }
        }
        return Ok(None);
    };
    for (g, read) in held.iter_mut() {
        if at_slots.contains(&g.carrier) {
            placed.extend(read.take());
        }
    }
    Ok(Some(dict))
}

/// The dictionary node of resolution `tree` for [`composed_from_guards`]: a provision's
/// `Dictionary` over the nodes of its conditions, and a condition answered from the scope the
/// guard's dictionary there (`held[i]` the guard of scope entry `i`), or the sub-dictionary its
/// projection names, read by `Dictionary.sub` into a variable of the clause.
fn composed_dictionary_node(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    tree: &ResolvedRequiresNode,
    held: &[&ClauseGuard],
    site: &Rc<NodeOccurrence>,
    reads: &mut Vec<Rc<NodeOccurrence>>,
) -> Option<Rc<NodeOccurrence>> {
    let node = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
    match tree {
        ResolvedRequiresNode::FromScope {
            scope_index,
            projection,
            ..
        } => {
            let mut dict = Rc::clone(&held.get(*scope_index)?.out);
            for &k in projection {
                let sub = kb.try_resolve_symbol("anthill.realization.runtime.Dictionary.sub")?;
                let index = kb.rule_globals(rid).len() as u32;
                let name = kb.intern("dict");
                let var = kb.fresh_var(name);
                let bounds = kb.rule_type_bounds(rid).to_vec();
                kb.extend_rule_frame_with_bounds(rid, &[var], bounds);
                let out = node(Expr::Var(Var::DeBruijn(index)));
                reads.push(node(Expr::Apply {
                    recv_type: None,
                    functor: sub,
                    pos_args: vec![dict, node(Expr::Const(Literal::Int(k as i64))), Rc::clone(&out)],
                    named_args: Vec::new(),
                    type_args: Vec::new(),
                }));
                dict = out;
            }
            Some(dict)
        }
        ResolvedRequiresNode::Leaf { impl_sort, .. } => {
            let at = dictionary_application_view(kb, tree);
            let ops = dictionary_operations(kb, *impl_sort, tree.spec_sort(), at).ok()?;
            Some(node(Expr::Dictionary {
                impl_sort: *impl_sort,
                subs: Vec::new(),
                labels: None,
                at,
                ops,
            }))
        }
        ResolvedRequiresNode::Conditional {
            impl_sort,
            sub_resolutions,
            labels,
            ..
        } => {
            let subs = sub_resolutions
                .iter()
                .map(|sub| composed_dictionary_node(kb, rid, sub, held, site, reads))
                .collect::<Option<Vec<_>>>()?;
            let at = dictionary_application_view(kb, tree);
            let ops = dictionary_operations(kb, *impl_sort, tree.spec_sort(), at).ok()?;
            Some(node(Expr::Dictionary {
                impl_sort: *impl_sort,
                subs,
                labels: labels.clone(),
                at,
                ops,
            }))
        }
    }
}

/// The `SortView(Spec, …)` a `requires` line stores for `instance`, an application of `spec`
/// (`PartialEq[T = A]`): the form a [`RequiresEntry`] holds. `None` for an argument that is no
/// term.
fn requirement_spec_view(kb: &mut KnowledgeBase, spec: Symbol, instance: &Value) -> Option<Value> {
    let view = kb.try_resolve_symbol("anthill.reflect.SortView")?;
    let args = parametric_view_parts(kb, instance).map(|(_, args)| args).unwrap_or_default();
    let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
    for (key, value) in &args {
        let short = kb.intern(kb.local_name_of(*key).to_owned().as_str());
        let Value::Term { id, .. } = value else { return None };
        named.push((short, *id));
    }
    kb.canonicalize_record_named_args(view, &mut named);
    let name = kb.make_name_term_from_sym(spec);
    Some(Value::term(kb.alloc(Term::Fn {
        functor: view,
        pos_args: SmallVec::from_elem(name, 1),
        named_args: named,
    })))
}

/// The variables of type `ty`, through every child of it, onto `out` once each.
fn type_global_vars<V: TermView>(kb: &KnowledgeBase, ty: &V, out: &mut Vec<VarId>) {
    match ty.head(kb) {
        ViewHead::Var(Var::Global(v)) => {
            if !out.contains(&v) {
                out.push(v);
            }
        }
        ViewHead::Functor { pos_arity, .. } => {
            view_any_child(kb, ty, pos_arity, |c| {
                type_global_vars(kb, c, out);
                false
            });
        }
        _ => {}
    }
}

/// Where [`own_conditions_of_dispatched_call`] puts the reads it takes: the clause's reads of
/// its sort's requirements (held, to place, and those a requirement picked), and the reads to
/// place before the call's goal.
struct OwnConditionReads<'a> {
    sort_held: &'a mut Vec<(ClauseGuard, Option<Rc<NodeOccurrence>>)>,
    sort_reads: &'a mut Vec<Rc<NodeOccurrence>>,
    picked_reads: &'a mut Vec<(Symbol, TermId, Rc<NodeOccurrence>)>,
    reads: &'a mut Vec<Rc<NodeOccurrence>>,
}

/// WI-20261216-P0R3N — the clause's condition for each of the own `requires` of `call`, a call it
/// dispatches through a dictionary, in the callee's chain order: a `requires` on an operation is
/// a condition every call meets, a call through a dictionary of its spec included
/// (kernel-language §8.7). `Show.show(?a, ?r)` under `rule r[A](?a: A, ?r) :- Show[T = A],
/// Pretty[T = A]` carries the clause's `Pretty` after its `Show`; `Pc2.both()` in a rule of
/// `GSat[C, E] requires Pc2[C = C, Element = E], Unit[T = E]` carries the sort's `Unit`, which
/// the citation fills.
///
/// Each requirement, at the call's σ ([`NodeOccurrence::call_requirements`]), is met as the
/// clause meets a call's dictionary: by a guard the clause declares at the type, by the
/// dictionary a provision builds from its guards or from its sort's requirements, by the sort's
/// requirement at its parameter, or, at a concrete type, by the dictionary the provisions build
/// there now. Refused where none meets it, as the call's own dictionary would be. In an equation
/// only a guard of it, a dictionary built from its guards, or a concrete type meets one — nothing
/// cites an equation — and one none meets is [`OwnConditions::Unmet`], refused by the caller
/// where it weaves the call through a guard (a call it leaves as written owes nothing here). In
/// an equation's right-hand side no read is placed (`rhs`): a dictionary built from the guards
/// that needs one is unmet too. Empty for a callee that requires nothing of its own.
///
/// Until P0R3N such a call carried its dictionary alone, and the interpreter resolved the
/// requirements of a default body where it entered it, off the provider's provision
/// (`push_spec_body_slots`).
fn own_conditions_of_dispatched_call(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd_sym: Symbol,
    equation: bool,
    // The call is in an equation's right-hand side, where no read is placed.
    rhs: bool,
    guards: &[ClauseGuard],
    held: &mut OwnConditionReads<'_>,
    call: &DemandCall,
    // The spec whose requirement the clause's sort states the call is read at, for a call read
    // so (`SpecDemand::of_the_sort`).
    of_the_sort: Option<Symbol>,
) -> Result<OwnConditions, (TypeError, Option<crate::span::SourceId>)> {
    let Some(requirements) = call.call.call_requirements() else {
        return Ok(OwnConditions::Met(Vec::new()));
    };
    let domain = kb.rule_domain(rid);
    let mut conditions = Vec::with_capacity(requirements.len());
    for requirement in requirements.iter() {
        // A call read at its sort's requirement of the spec has its parameters at what that
        // requirement writes (`Element` at `E` under `requires Pc2[C = C, Element = E]`), which
        // the call's typing leaves open in a rule: its parameters are no rigid there.
        let requirement = &match of_the_sort {
            Some(spec) => at_the_sorts_requirement(kb, domain, spec, requirement),
            None => requirement.clone(),
        };
        // And at what the call's arguments are typed at, where a parameter's type names the
        // callee's parameters (`Pretty[T]` at `A` for `Show.show(?a)`, `?a: A`): the clause's
        // typing gives the arguments their types after the call's own was typed.
        let requirement = &at_the_calls_arguments(kb, call, requirement);
        let Some(spec) = sort_functor_of_view(kb, requirement) else {
            return Err(call_requirement_refusal(
                kb,
                rid,
                call,
                call.functor,
                format!("a requirement of `{}` at a sort", kb.qualified_name_of(call.functor)),
                format!("its requirement reads `{}` at this call", type_display_name_value(kb, requirement)),
            ));
        };
        let at = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec))
            .and_then(|key| spec_binding_value(kb, requirement, kb.local_name_of(key)));
        let Some(at) = at else {
            return Err(open_call_requirement(kb, rid, call, spec, false));
        };
        if instance_is_concrete(kb, requirement) {
            match fetch_at_goal(kb, requirement, &at) {
                Ok(dict) => {
                    conditions.push(NodeOccurrence::new_expr(Expr::Spliced(dict), call.call.span, call.call.owner));
                    continue;
                }
                Err(why) => {
                    return Err(call_requirement_refusal(
                        kb,
                        rid,
                        call,
                        spec,
                        format!(
                            "a `{}` the provisions build at `{}`, which `{}` requires",
                            short_name_of(kb.qualified_name_of(spec)),
                            type_display_name_value(kb, requirement),
                            kb.qualified_name_of(call.functor),
                        ),
                        why,
                    ));
                }
            }
        }
        if let Some(param) = caller_param_at(kb, rid, &at) {
            if let Some(g) = guards
                .iter()
                .find(|g| g.carrier == param && same_sort_canonical(kb, g.spec, spec))
            {
                conditions.push(Rc::clone(&g.out));
                continue;
            }
        }
        let mut reads = Vec::new();
        if let Some(dict) = composed_from_guards(kb, rid, guards, spec, &at, &call.call, &mut reads) {
            if !(rhs && !reads.is_empty()) {
                held.reads.extend(reads);
                conditions.push(dict);
                continue;
            }
        }
        if equation {
            return Ok(OwnConditions::Unmet(equation_call_requirement(kb, rid, call, spec, requirement)));
        }
        // A parameter of the clause's sort no column carries is put in its frame, where a
        // citation fixes it by its bracket, as for a spec goal at it (`lower_own_parameter_spec_goals`).
        if clause_sort_supplies(kb, rid, spec) {
            if let Ok(at_term) = crate::kb::node_occurrence::value_to_term(kb, &at) {
                for g in own_sort_param_vars_in(kb, rid, at_term) {
                    if frame_slot_of(kb.rule_globals(rid), g).is_none() {
                        let bounds = kb.rule_type_bounds(rid).to_vec();
                        kb.extend_rule_frame_with_bounds(rid, &[g], bounds);
                    }
                }
            }
        }
        let slots = sort_param_slots(kb, rid);
        let slot = (!slots.is_empty() && clause_sort_supplies(kb, rid, spec))
            .then(|| caller_slot_at(kb, rid, &at, &slots))
            .flatten();
        if let Some(slot) = slot {
            match sort_requirement_stated(kb, rid, spec, slot, Some(requirement), true) {
                SortCallRequirement::Picked(stated) => {
                    let shared = held
                        .picked_reads
                        .iter()
                        .find(|(s, at, _)| *s == spec && *at == stated)
                        .map(|(_, _, out)| Rc::clone(out));
                    let out = match shared {
                        Some(out) => out,
                        None => {
                            let (out, read) = sort_requirement_read_of(kb, rid, fd_sym, spec, slot, stated, &call.call);
                            held.sort_reads.extend(read);
                            held.picked_reads.push((spec, stated, Rc::clone(&out)));
                            out
                        }
                    };
                    conditions.push(out);
                    continue;
                }
                SortCallRequirement::Two(first, second) => {
                    return Err(two_sort_requirements_fit(kb, rid, call, spec, &first, &second));
                }
                SortCallRequirement::Named(first, second) => {
                    return Err(two_named_sort_requirements_fit(kb, rid, call, spec, first, second));
                }
                SortCallRequirement::Unpicked => {}
            }
        }
        let mut reads = Vec::new();
        let mut placed = Vec::new();
        match composed_from_sort_requirements(
            kb,
            rid,
            fd_sym,
            held.sort_held,
            spec,
            &at,
            &call.call,
            &call.call,
            &mut reads,
            &mut placed,
        ) {
            Ok(Some(dict)) => {
                held.sort_reads.extend(placed);
                held.reads.extend(reads);
                conditions.push(dict);
                continue;
            }
            Err((first, second)) => {
                return Err(two_named_sort_requirements_fit(kb, rid, call, spec, first, second));
            }
            Ok(None) => {}
        }
        let sort_param = match at.head(kb) {
            ViewHead::Var(Var::Global(g)) => kb.type_param_of_canonical_var(g).filter(|p| sort_encloses(kb, domain, *p)),
            _ => None,
        };
        return Err(match sort_param {
            Some(param) => sort_states_no_requirement(kb, rid, call, spec, domain, param, requirement),
            None if type_reaches_the_head(kb, rid, &at) => undeclared_requirement(kb, rid, call, spec),
            None => open_call_requirement(kb, rid, call, spec, true),
        });
    }
    Ok(OwnConditions::Met(conditions))
}

/// What [`own_conditions_of_dispatched_call`] found for a call's own `requires`.
enum OwnConditions {
    /// One condition of the clause per own `requires`, in the callee's chain order.
    Met(Vec<Rc<NodeOccurrence>>),
    /// An equation's call one of whose own `requires` no guard of the equation meets: its refusal,
    /// for the caller to raise where the call is woven through a guard.
    Unmet((TypeError, Option<crate::span::SourceId>)),
}

/// The refusal of an equation's `call` whose own `requirement` of `spec` no guard of the equation
/// meets, nor a dictionary built from them, nor a concrete type: nothing cites an equation, so its
/// guards are all a call in it can be given (kernel-language §8.7).
fn equation_call_requirement(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    requirement: &Value,
) -> (TypeError, Option<crate::span::SourceId>) {
    let shown = type_display_name_value(kb, requirement);
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!(
            "a guard of the equation meeting `{shown}`, which `{}` requires",
            kb.qualified_name_of(call.functor),
        ),
        format!("the equation declares none: add the guard `{shown}` to it"),
    )
}

/// `requirement`, an own `requires` of `call`, with each type parameter of the callee — its own or
/// its sort's — that a parameter's declared type names at what the call's argument there is
/// typed at, as [`slot_route`] reads a slot's instance off the arguments.
fn at_the_calls_arguments(kb: &mut KnowledgeBase, call: &DemandCall, requirement: &Value) -> Value {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, call.functor) else {
        return requirement.clone();
    };
    let as_var = |kb: &KnowledgeBase, leaf: &Value| -> Option<VarId> {
        match leaf.head(kb) {
            ViewHead::Var(Var::Global(var)) => Some(var),
            _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, leaf)?),
        }
    };
    // Each parameter opened at a fresh variable, one per parameter across the call, which the
    // argument types pin (a parameter's own variable is no variable a pin binds).
    let opened: std::cell::RefCell<Vec<(VarId, VarId)>> = std::cell::RefCell::new(Vec::new());
    let open = |kb: &mut KnowledgeBase, param: VarId| -> VarId {
        if let Some((_, fresh)) = opened.borrow().iter().find(|(p, _)| *p == param) {
            return *fresh;
        }
        let name = kb.intern("call_param");
        let fresh = kb.fresh_var(name);
        opened.borrow_mut().push((param, fresh));
        fresh
    };
    let mut pins = Substitution::new();
    for ((_, ty), arg) in rec.params.iter().zip(&call.args) {
        let Some(arg_ty) = arg.inferred_type() else {
            continue;
        };
        let pattern = rewrite_type_leaves(kb, ty, &|kb, leaf| {
            let param = as_var(kb, leaf)?;
            Some(Value::Var(Var::Global(open(kb, param))))
        })
        .unwrap_or_else(|| ty.clone());
        let mut trial = pins.clone();
        if pin_type_vars(kb, &mut trial, &arg_ty, &pattern) {
            pins = trial;
        }
    }
    rewrite_type_leaves(kb, requirement, &|kb, leaf| {
        let param = as_var(kb, leaf)?;
        let fresh = opened.borrow().iter().find(|(p, _)| *p == param).map(|(_, f)| *f)?;
        let there = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh)));
        (!matches!(&there, Value::Var(Var::Global(v)) if *v == fresh)).then_some(there)
    })
    .unwrap_or_else(|| requirement.clone())
}

/// `requirement`, an own `requires` of a call read at the requirement of `spec` its clause's sort
/// `domain` states, with each parameter of `spec` at what that requirement writes for it, each
/// parameter of the sort named there at its variable. As it was where the sort states none, or
/// two.
fn at_the_sorts_requirement(kb: &mut KnowledgeBase, domain: Symbol, spec: Symbol, requirement: &Value) -> Value {
    let Some(goal) = the_one_requirement_of(kb, domain, spec) else {
        return requirement.clone();
    };
    let params = spec_param_vars(kb, goal.spec_sort);
    rewrite_type_leaves(kb, requirement, &|kb, leaf| {
        let var = match leaf.head(kb) {
            ViewHead::Var(Var::Global(var)) => var,
            _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, leaf)?)?,
        };
        let (param, _) = params.iter().find(|(_, v)| *v == var)?;
        let written = goal_binding_value(kb, &goal, *param)?.clone();
        Some(
            rewrite_type_leaves(kb, &written, &|kb, l| {
                let sym = ref_or_nullary_name_view(kb, l)?;
                type_param_global_var(kb, sym).map(|g| Value::Var(Var::Global(g)))
            })
            .unwrap_or(written),
        )
    })
    .unwrap_or_else(|| requirement.clone())
}

/// The refusal of `call`'s own `requirement` of `spec` at `param`, a parameter of the clause's
/// sort `domain` that states no requirement of `spec` there: the sort's rule holds the
/// requirements its sort states (kernel-language §5.3), and the call meets its operation's own
/// (§8.7).
fn sort_states_no_requirement(
    kb: &KnowledgeBase,
    rid: RuleId,
    call: &DemandCall,
    spec: Symbol,
    domain: Symbol,
    param: Symbol,
    requirement: &Value,
) -> (TypeError, Option<crate::span::SourceId>) {
    let shown = type_display_name_value(kb, requirement);
    call_requirement_refusal(
        kb,
        rid,
        call,
        spec,
        format!(
            "a requirement of `{}` the clause's sort states, which `{}` requires: `{shown}`",
            short_name_of(kb.qualified_name_of(spec)),
            kb.qualified_name_of(call.functor),
        ),
        format!(
            "`{}` states none at its parameter `{}`: declare `requires {shown}` on it",
            kb.qualified_name_of(domain),
            kb.local_name_of(param),
        ),
    )
}

/// The dictionary of the guard of clause `rid` that `demand`'s call is at: the type the
/// clause's typing stamped on the call's carrier argument is the parameter the guard states the
/// call's spec at. `None` for a call at any other type.
fn declared_guard_of(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    guards: &[ClauseGuard],
    demand: &SpecDemand,
) -> Option<Rc<NodeOccurrence>> {
    if guards.is_empty() {
        return None;
    }
    let at = demand.carriers.first()?.inferred_type()?;
    let param = caller_param_at(kb, rid, &at)?;
    guards
        .iter()
        .find(|g| g.carrier == param && same_sort_canonical(kb, g.spec, demand.spec))
        .map(|g| Rc::clone(&g.out))
}

/// How slot `entry` of a rule-body call's dictionary chain is filled ([`slot_route`]).
enum SlotRoute {
    /// By the dictionary of a guard the clause declares at the slot's instance.
    Guard(Rc<NodeOccurrence>),
    /// By a read of its own: the callee states the slot at a concrete instance, the call's
    /// arguments fix it, or the clause's sort supplies its spec.
    Read,
    /// At a type of the clause that the clause declares no requirement at: refused.
    Undeclared,
    /// At a type no head column of the clause reaches, which no caller can pass the
    /// requirement at (proposal 073 §6.2): refused.
    Open,
}

/// [`SlotRoute`] of slot `entry` of `call`'s chain in clause `rid`. The slot's carrier binding
/// is the declared type of some of the callee's parameters, and the types the clause's typing
/// stamped on the arguments there say where the slot is: at a parameter the clause states a
/// guard of the slot's spec at, at a
/// concrete type, or at another type of the clause.
fn slot_route(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    guards: &[ClauseGuard],
    call: &DemandCall,
    entry: &RequiresEntry,
    // The reads a composed dictionary's projections take ([`composed_from_guards`]).
    reads: &mut Vec<Rc<NodeOccurrence>>,
) -> SlotRoute {
    if type_is_ground(kb, &entry.spec) || clause_sort_supplies(kb, rid, entry.required_sort) {
        return SlotRoute::Read;
    }
    let Some(key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(entry.required_sort)) else {
        return SlotRoute::Read;
    };
    let Some(binding) = spec_binding_value(kb, &entry.spec, kb.local_name_of(key)) else {
        return SlotRoute::Read;
    };
    // The binding names a type parameter of the callee or of its sort, by its name or by its
    // variable, and so may a parameter's type: each is read as the parameter's variable.
    let as_param_var = |kb: &KnowledgeBase, v: &Value| match view_ref_symbol(kb, v).and_then(|s| kb.canonical_type_param_var(s)) {
        Some(var) => Value::term(var),
        None => v.clone(),
    };
    let binding = as_param_var(kb, &binding);
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, call.functor) else {
        return SlotRoute::Read;
    };
    let mut at: Vec<Value> = rec
        .params
        .iter()
        .zip(&call.args)
        .filter(|((_, ty), _)| {
            let ty = as_param_var(kb, ty);
            crate::kb::term_view::views_structurally_equal(kb, &ty, &binding)
        })
        .filter_map(|(_, arg)| arg.inferred_type())
        .collect();
    // A parameter whose type holds the binding — the receiver, typed by the callee's own sort
    // (`b: Self`, `Box[T = T]`) — says the slot's instance too: what the argument's type binds
    // there (`Box[T = A]` puts `Combiner[T]` at `A`). The parameter's type is opened, each type
    // parameter it names at a fresh variable, and met with the argument's.
    let at_by_parameter_type = at.is_empty();
    if at.is_empty() {
        let binding_var = match binding.head(kb) {
            ViewHead::Var(Var::Global(v)) => Some(v),
            _ => None,
        };
        for ((_, ty), arg) in rec.params.iter().zip(&call.args) {
            let (Some(arg_ty), Some(binding_var)) = (arg.inferred_type(), binding_var) else {
                continue;
            };
            let opened: std::cell::RefCell<Vec<(VarId, VarId)>> = std::cell::RefCell::new(Vec::new());
            let pattern = rewrite_type_leaves(kb, ty, &|kb, leaf| {
                let ViewHead::Var(Var::Global(param)) = as_param_var(kb, leaf).head(kb) else {
                    return None;
                };
                let known = opened.borrow().iter().find(|(p, _)| *p == param).map(|(_, f)| *f);
                let fresh = known.unwrap_or_else(|| {
                    let name = kb.intern("slot_param");
                    let fresh = kb.fresh_var(name);
                    opened.borrow_mut().push((param, fresh));
                    fresh
                });
                Some(Value::Var(Var::Global(fresh)))
            })
            .unwrap_or_else(|| ty.clone());
            let Some(fresh) = opened.borrow().iter().find(|(p, _)| *p == binding_var).map(|(_, f)| *f) else {
                continue;
            };
            let mut pins = Substitution::new();
            if !pin_type_vars(kb, &mut pins, &arg_ty, &pattern) {
                continue;
            }
            let there = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh)));
            if !matches!(&there, Value::Var(Var::Global(v)) if *v == fresh) {
                at.push(there);
            }
        }
    }
    // No parameter's type holds the binding: no argument says the slot's instance, which the
    // read derives from the values where the call runs.
    if at.is_empty() {
        return SlotRoute::Read;
    }
    for ty in &at {
        if let Some(param) = caller_param_at(kb, rid, ty) {
            if let Some(g) = guards
                .iter()
                .find(|g| g.carrier == param && same_sort_canonical(kb, g.spec, entry.required_sort))
            {
                return SlotRoute::Guard(Rc::clone(&g.out));
            }
        }
    }
    if at.iter().any(|ty| instance_is_concrete(kb, ty)) {
        return SlotRoute::Read;
    }
    for ty in &at {
        let mut composed_reads = Vec::new();
        if let Some(dict) =
            composed_from_guards(kb, rid, guards, entry.required_sort, ty, &call.call, &mut composed_reads)
        {
            reads.extend(composed_reads);
            return SlotRoute::Guard(dict);
        }
    }
    if !at.iter().any(|ty| type_reaches_the_head(kb, rid, ty)) {
        // Read off a parameter's type, an instance the clause's typing left open in the body
        // may be one the typer did not infer (`?r <=> Error.reify(…)`'s error type): it is
        // read where the call runs, as before.
        return if at_by_parameter_type { SlotRoute::Read } else { SlotRoute::Open };
    }
    SlotRoute::Undeclared
}

/// Is `demand`'s call at the element of a NAMED requirement slot a variable of clause `rid` is
/// typed with (kernel-language §8.1): `?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)`
/// over `sort Box requires O: WeakOrd[T = T]`, `?p` a `Box[T = t, O = o]` and `?x` a `t` — the
/// read is filled from that slot as the citation fixes it, as a call reads the slot off its
/// argument, and nothing is declared for it.
fn carried_by_a_named_slot(kb: &mut KnowledgeBase, rid: RuleId, demand: &SpecDemand) -> bool {
    let Some(at) = demand.carriers.first().and_then(|c| c.inferred_type()) else {
        return false;
    };
    let Some(carrier_key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(demand.spec))
        .map(|k| kb.local_name_of(k).to_owned())
    else {
        return false;
    };
    clause_var_stamps(kb, rid).into_iter().any(|(_, ty)| {
        let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, &ty) else {
            return false;
        };
        let entries = provider_dict_entries(kb, base, None);
        kb.named_requirement_slots(base).to_vec().into_iter().any(|slot| {
            if !slot.spec_base.is_some_and(|s| same_sort_canonical(kb, s, demand.spec)) {
                return false;
            }
            // The slot's requirement at the type's bindings, as a citation reads it
            // (`carried_slot_reading`): it carries the call where its carrier is the call's.
            let Some(entry) = dict_chain_index(kb, base, &slot).and_then(|i| entries.entries().get(i).cloned())
            else {
                return false;
            };
            slot_spec_at_bindings(kb, base, &entry.spec, &bindings)
                .and_then(|spec| spec_binding_value(kb, &spec, &carrier_key))
                .is_some_and(|carrier| crate::kb::term_view::views_structurally_equal(kb, &carrier, &at))
        })
    })
}

/// A SLOT demand ([`inferred_slot_demand`]): the spec of each slot of the callee's dictionary
/// chain, in chain order.
struct SlotDemand {
    call: DemandCall,
    chain: Vec<Symbol>,
    /// The call stands under a form the evaluator runs whole, where nothing derives an
    /// unfilled slot ([`REQUIREMENT_IN_FORM_LABEL`]).
    in_form: bool,
}

/// One INFERRED read for [`infer_rule_body_requirements`], and the clause variable it binds:
/// `find_dictionary(Spec, op, args…, out: ?d)` for a spec-op demand, with `slot: k` besides
/// for slot `k` of an ordinary operation's chain. `?d` is a NEW clause variable, PREPENDED to
/// the frame so every existing De Bruijn index stays where it is
/// ([`KnowledgeBase::extend_rule_frame_with_bounds`]).
#[allow(clippy::too_many_arguments)]
fn inferred_read(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    fd_sym: Symbol,
    pass: crate::kb::occurrence::PassId,
    labels: &ReadLabels,
    spec: Symbol,
    witness: &DemandCall,
    slot: Option<usize>,
    // The read of a call under a form ([`REQUIREMENT_IN_FORM_LABEL`]).
    in_form: bool,
) -> (Rc<NodeOccurrence>, Rc<NodeOccurrence>) {
    let DemandCall {
        call: witness,
        functor,
        args,
    } = witness;
    let d_index = kb.rule_globals(rid).len() as u32;
    let d = kb.fresh_var(labels.dict);
    let bounds = kb.rule_type_bounds(rid).to_vec();
    kb.extend_rule_frame_with_bounds(rid, &[d], bounds);
    let span = witness.span;
    let owner = witness.owner;
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let out = node(Expr::Var(Var::DeBruijn(d_index)));
    let mut read_args = vec![node(Expr::Ref(spec)), node(Expr::Ref(*functor))];
    read_args.extend(args.iter().cloned());
    let mut read_named = Vec::with_capacity(2);
    if let Some(k) = slot {
        read_named.push((labels.slot, node(Expr::Const(Literal::Int(k as i64)))));
    }
    if in_form {
        read_named.push((labels.in_form, node(Expr::Const(Literal::Bool(true)))));
    }
    read_named.push((labels.out, Rc::clone(&out)));
    let read = NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: fd_sym,
            pos_args: read_args,
            named_args: read_named,
            type_args: Vec::new(),
        },
        Rc::clone(witness),
        pass,
        owner,
    );
    (read, out)
}

/// A call to weave, by identity in the original body, the requirements it carries, and how it
/// is woven ([`Weave`]).
type WeaveTarget = (Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>, Weave);

/// How [`weave_calls`] weaves a target.
#[derive(Clone, Copy)]
pub(super) enum Weave {
    /// `apply_within(fn = f, args, requirements)`: one dispatch dictionary per spec-op call or,
    /// for a call carrying the SLOTS of its chain, the pass that marks it so
    /// ([`woven_slots_pass`]).
    Within(Option<crate::kb::occurrence::PassId>),
    /// Proposal 077 S2c — a spec's RULE MEMBER goal, read through the one dictionary it
    /// carries: `apply_member(D, Spec, member, args…)`, or, for `SortDomain`'s `fill`,
    /// `apply_domain(D, x)` (`spec_member` `None`). Stamped by the pass.
    Member {
        apply: Symbol,
        spec_member: Option<(Symbol, Symbol)>,
        pass: crate::kb::occurrence::PassId,
    },
}

/// Weave every target under `node` in ONE walk of the original tree, a target's own
/// arguments included — so a woven call nested in another woven call is found either way
/// round. `reached[i]` is set once `targets[i]` is found.
///
/// The ONE weave, for both producers: WI-1040's covered calls (one DISPATCH dictionary per
/// spec-op call, which instance it dispatches on) and [`infer_rule_body_requirements`]'
/// demands (that, or one per SLOT of an ordinary operation's dictionary chain, the clause's
/// conditions for the callee's own `requires`). A slot weave's call is built as a node of the
/// slot-weave pass, and the resolver tells the two apart by that mark
/// ([`is_woven_slots_call`]), not by the callee: one operation may be woven either way, a
/// `require[X]` covering a defaulted member of `X` with one dictionary where the clause's
/// inferred condition for `Holder.hsign`, a sort's own member, carries its sort's slots.
///
/// ```text
///     Desc.describe(?x, ?r)  ⇒  apply_within(fn = Desc.describe, args = (?x, ?r),
///                                            requirements = [?d])
/// ```
///
/// `apply_within` is the EXISTING carrier — `req_insertion` emits exactly this shape for
/// operation bodies, and eval's `start_apply_within` reads a dictionary out of that
/// channel. Identity, not structure: two calls to the same operation on the same arguments
/// are distinct occurrences, and only the ones a scan chose are woven.
fn weave_calls(
    node: &Rc<NodeOccurrence>,
    targets: &[WeaveTarget],
    reached: &mut [bool],
) -> Rc<NodeOccurrence> {
    let Some(expr) = node.as_expr() else {
        return Rc::clone(node);
    };
    if let (
        Some(i),
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            type_args,
            ..
        },
    ) = (targets.iter().position(|(t, _, _)| Rc::ptr_eq(t, node)), expr)
    {
        reached[i] = true;
        if let Weave::Member {
            apply,
            spec_member,
            pass,
        } = targets[i].2
        {
            let leaf = |e: Expr| NodeOccurrence::new_expr(e, node.span, node.owner);
            let mut args: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(&targets[i].1[0])];
            if let Some((spec, member)) = spec_member {
                args.push(leaf(Expr::Ref(spec)));
                args.push(leaf(Expr::Ref(member)));
            }
            args.extend(pos_args.iter().map(|a| weave_calls(a, targets, reached)));
            let woven = Expr::Apply {
                recv_type: None,
                functor: apply,
                pos_args: args,
                named_args: Vec::new(),
                type_args: Vec::new(),
            };
            return NodeOccurrence::synthesized_expr(woven, Rc::clone(node), pass, node.owner);
        }
        let woven = Expr::ApplyWithin {
            functor: *functor,
            args: pos_args.iter().map(|a| weave_calls(a, targets, reached)).collect(),
            named_args: named_args
                .iter()
                .map(|(k, a)| (*k, weave_calls(a, targets, reached)))
                .collect(),
            requirements: targets[i].1.clone(),
            type_args: type_args.clone(),
        };
        return match targets[i].2 {
            Weave::Within(None) => node.rebuilt_expr(woven),
            Weave::Member { .. } => unreachable!("woven above"),
            Weave::Within(Some(pass)) => {
                let marked = NodeOccurrence::synthesized_expr(woven, Rc::clone(node), pass, node.owner);
                marked.carry_typer_stamps_from(node);
                marked
            }
        };
    }
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    if children.is_empty() {
        return Rc::clone(node);
    }
    let new_children: Vec<Rc<NodeOccurrence>> =
        children.iter().map(|c| weave_calls(c, targets, reached)).collect();
    crate::kb::simp_rewrite::reassemble(node, &new_children)
}

/// Does a woven call at GOAL position have a reader? The resolver reads two call shapes
/// there, and both read a woven head (`resolve::goal_call_head`):
///   * the FUNCTIONAL-RELATION form `f(args…, result)` of a callee that form reads — a
///     rule-less bodied operation, or WI-1057's body-less spec op (the WI-938 hook);
///   * the BOOL VIEW — a bodied `Bool` operation at its declared arity, `eq(f(args…), true)`
///     (WI-583) — which is how `rule less(?a, ?b) :- Util.isLess(?a, ?b)` answers; and a
///     body-less spec `Bool` operation there, so `rule chk(?x) :- Pred.ok(?x)` at an open
///     type is refused as its result-column twin is (WI-20261106-3TFWV).
///
/// Anything else at goal position — a non-`Bool` call at its declared arity — is WI-583's
/// load error, and a woven call would slip past that check.
///
/// Each shape is counted as its reader counts it: the functional-relation hook reads a
/// POSITIONAL call only (its result column is positional and last), while the Bool view
/// counts every argument, named ones included — so `Util.isLess(x: ?a, y: ?b)` is the Bool
/// view it is at run time, and is woven like its positional twin.
///
/// THE FUNCTIONAL-RELATION LEG IS THE HOOK'S OWN GATE, asked of the goal
/// ([`KnowledgeBase::functional_relation_goal`], which `step_init`'s hook and WI-670's
/// refutation ask too) — a hand-spelled copy here skipped the gate's pinned-call branch, a
/// drift harmless only because a pinned call is declined later (WI-20260925-PRVA2). One
/// counting difference is inherited and unreachable: read through the view, an `Apply`
/// carrying CALL-SITE type arguments reports one more named slot than its woven twin — and
/// the loader refuses a written bracket on a rule-body goal (see the note at the Bool hook
/// in `step_init`).
fn woven_goal_has_reader(
    kb: &KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> bool {
    let relational = kb
        .functional_relation_goal(&crate::eval::Value::Node(Rc::clone(goal)))
        .is_some();
    let bool_view = kb.spelled_bool_relation(functor)
        && kb
            .op_record(functor)
            .and_then(|r| r.signature.as_ref())
            .is_some_and(|sig| sig.params.len() == pos_args.len() + named_args.len());
    // The resolver reads a woven equality through its dictionary, as its own goal.
    relational || bool_view || is_semantic_equality(kb, functor)
}

/// Does the demand walk of [`infer_rule_body_requirements`] look inside this DATA-position
/// node? A call's arguments and a data constructor's fields are evaluated where the goal
/// holding them runs; a lambda's, `let`'s, `match`'s or `if`'s calls later, inside the form,
/// with the dictionaries the goal's reads bound — the walk marks what it finds there `in_form`.
fn demand_walk_enters(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Apply { .. }
            | Expr::Let { .. }
            | Expr::Match { .. }
            | Expr::If { .. }
            | Expr::Lambda { .. }
            | Expr::ApplyWithin { .. }
            | Expr::DotApply { .. }
            | Expr::Constructor { .. }
            | Expr::ConstructorWithin { .. }
            | Expr::TupleLit { .. }
            | Expr::ListLit(_)
            | Expr::SetLit(_)
    )
}

/// WI-20260925-P7VP4 — the SLOT demand of a rule-body call the typer left to its clause as the
/// slots of its chain ([`ClauseCondition::Slots`]): the spec of each slot, in chain order, with
/// the call's aligned arguments ([`SlotDemand`]), or `None` where the call carries no such
/// condition or nothing reads it woven.
///
/// Each slot becomes a condition of the clause, and the call carries them. A condition no
/// citation fills stays UNBOUND, and the bridge then derives that slot from the argument
/// values as it did before ([`resolve_bridge_requirements`]). A woven call whose arguments
/// are not yet ground DELAYS (the WI-938 hook routes a woven goal to `unify`, which waits on
/// an unevaluated call), as the same call unwoven does since WI-20260926-CYNPE — increment
/// 1's `an_unground_woven_call_delays`, and `an_unground_slot_call_delays` for this one.
///
/// Which calls carry the condition is the typer's decision, written on the call where it
/// leaves a half of the chain to the clause (`leave_to_the_clause`); what is asked here is the
/// weave's own: a callee the bridge runs from a rule body (`functional_relation_arity`), and
/// arguments that align to its parameters.
fn inferred_slot_demand(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<SlotDemand> {
    if occ.clause_condition() != Some(ClauseCondition::Slots)
        || kb.functional_relation_arity(functor).is_none()
    {
        return None;
    }
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let args = align_call_args_to_params(kb, &rec.params, pos_args, named_args)?;
    let chain = op_dict_entries(kb, functor);
    (!chain.is_empty()).then(|| SlotDemand {
        in_form: false,
        chain: chain.iter().map(|e| e.required_sort).collect(),
        call: DemandCall {
            call: Rc::clone(occ),
            functor,
            args,
        },
    })
}

/// The spec a rule-body call DEMANDS a condition for under [`infer_rule_body_requirements`] —
/// one the typer left to its clause as the dictionary of a spec it is dispatched through
/// ([`ClauseCondition::Dispatch`]) — with the call's aligned and carrier arguments
/// ([`SpecDemand`]), or `None` where the call carries no such condition or the weave declines
/// it (see that function's list).
fn inferred_demand(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    written: &[Symbol],
) -> Option<SpecDemand> {
    let (spec, of_the_sort) = match occ.clause_condition() {
        Some(ClauseCondition::Dispatch { spec }) => (spec, false),
        Some(ClauseCondition::SortRequires { spec }) => (spec, true),
        _ => return None,
    };
    // The clause's own `require[…]` reads it, and covers its calls (WI-1040).
    if written.contains(&kb.canonical_sort_sym(spec)) {
        return None;
    }
    // A call that does not ALIGN to its operation's parameters (an argument missing, a
    // label naming no parameter) is the typer's to refuse.
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let args = align_call_args_to_params(kb, &rec.params, pos_args, named_args)?;
    // A BODY-LESS spec op is read — dispatched — wherever the goal runs it: at goal position,
    // WI-1057's functional-relation form, and in a value slot, where an operation application
    // is a computation (proposal 068 §1) and a woven call is dispatched through its
    // dictionary (`reduce_op_value`).
    let reader = kb.functional_relation_arity(functor).is_some()
        || kb.body_less_weavable_arity(functor).is_some()
        || is_semantic_equality(kb, functor);
    if !reader {
        return None;
    }
    // A read of the clause sort's requirement has no carrier and no witness: every such call
    // in the clause reads the one instance the citation fixes, and nothing the call is given
    // says which — a supplied dictionary decides it, and an uncited clause waits.
    let (carriers, args) = if of_the_sort {
        (Vec::new(), Vec::new())
    } else {
        (aligned_carrier_args(kb, &rec.params, &args, spec), args)
    };
    Some(SpecDemand {
        call: DemandCall {
            call: Rc::clone(occ),
            functor,
            args,
        },
        spec,
        carriers,
        in_form: false,
        of_the_sort,
    })
}

/// WI-642 — the STATIC face of the WI-300 rule-body dictionary. Walk every rule
/// clause body for spec-op calls (`eq(?x, ?y)` from `Eq[T]`, a user spec's op, …)
/// and flag any whose requirement is *statically missing*: a concrete carrier
/// argument whose sort provides no instance of the spec AND no in-body
/// `requires(Spec[…])` covers it. Such a call can never dispatch — at resolution
/// the WI-300 `find_dictionary` guard `DontFire`s and the clause silently fails
/// (proposal 052 §"Requirements in a clause body"). Making it a load error is the
/// repo's "loud error over a silent skip".
///
/// The WI-292 distinction is load-bearing, and this reads [`simp_guard_holds_core`], as the
/// `@[simp]` guard does, so the two cannot disagree on which argument carries the spec or
/// on the outcome:
///   * **`Fire`** — the carrier provides the spec → satisfiable, no error, where the carrier
///     is a sort. Where the call fixes it at an APPLICATION of one (`Buf[T = Int64, N =
///     Bool]`), the sort providing the spec says nothing of the application, and the goal at
///     the call's types is resolved after the walk: no row answering it is the refusal an
///     operation body's call gets (WI-20261127-S4XD6, [`CarrierApplication`]).
///   * **`Suspend`** — the carrier is under-determined (an abstract type-param: a
///     polymorphic rule that legitimately propagates its requirement to whoever
///     queries it under a concrete type) → NOT an error; it suspends as a residual
///     at fire time, never NAF-decided (WI-067). This is why an ABSTRACT rule-body
///     carrier is treated OPPOSITELY to an abstract OP-body carrier (WI-325): an op
///     has a caller who must thread the dictionary, a rule resolves its own from
///     the concrete query values at fire time.
///   * **`DontFire`** — a ground concrete carrier that provides no instance → the
///     statically-missing case → `UnfillableOperationRequirement`, naming the carrier
///     (WI-883; `MissingRequiresForSpecOp`, the abstract case's sentence, only where no
///     carrier was read).
///
/// WI-883 widened the population from body-less members to a DEFAULTED member of a spec
/// with an abstract one — its default's sibling calls need the instance just the same —
/// and made this pass the owner of a rule-body spec-op call: the typer's operation-body
/// refusal stays out of rule bodies, so one call gets one diagnosis. One refusal is the
/// typer's there too, for a call this pass reads no carrier of: a bracket that names no one
/// instance (`Pc[C = Bag].both()` beside two provisions saying `Element` apart, `Pc[C = Foo,
/// Element = Int64].both()` beside none), a rule body's call being typed as an operation
/// body is (068 §3).
///
/// The walk is read-only: the arg carrier sorts come from the `inferred_type` the preceding
/// `type_rule_bodies` stamped onto each body `Var` (WI-603), exactly as the typer's
/// `@[simp]` guard [`simp_fire_guard_holds`] reads them. The provider search the
/// applications are asked of runs once it is done.
///
/// CONSERVATIVE BOUNDARY (deliberate — the "static face of WI-300"): satisfiability
/// is decided by [`simp_guard_holds_core`], the SAME core the runtime `find_dictionary`
/// guard uses, asking [`carrier_provides_spec`]: direct, transitive and instance-fact
/// (WI-431) provisions, and a WI-450 witness-sort provision (`sort W provides Spec[T =
/// Carrier]`, impl owned by `W`) — though here a witness-supplied carrier only DECLINES
/// ([`spec_op_call_carrier_outcome`]). A denoted/value-fact provision is seen by neither
/// (`sort_provides` skips it): a rule relying on one without an in-body `requires` is
/// (rarely) flagged, and the escape is to declare the requirement or add a
/// direct/instance provision. Only ever a false POSITIVE risk on that shape — never a
/// spurious accept.
/// Answers the refusals, and each call it refused by its clause and span — one call, a clause's
/// body being written in one file — so a later pass does not refuse it again.
///
/// Each refusal comes with the file of the goal it was found in, so it renders at its line:
/// untagged, the sentence ended "at 256..275", which names no file (WI-745's gap, closed for
/// this pass with WI-20261127-S4XD6).
pub(super) fn check_rule_body_requirements(
    kb: &mut KnowledgeBase,
) -> (Vec<(TypeError, Option<crate::span::SourceId>)>, Vec<(RuleId, Span)>) {
    let mut errors: Vec<(TypeError, Option<crate::span::SourceId>)> = Vec::new();
    let mut refused_calls: Vec<(RuleId, Span)> = Vec::new();
    // Absent when the builtin is unregistered (a minimal KB); then no rule can
    // carry a declared `requires`, so `declared` simply stays empty.
    let fd_sym = kb.try_resolve_symbol(crate::parse::desugar_target::qualified(
        crate::parse::desugar_target::FIND_DICTIONARY,
    ));
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid) {
            continue; // facts have no body
        }
        // The walk is read-only — no `set_rule_body_nodes`, so it holds the stored slice
        // directly (both walkers take `&Rc<NodeOccurrence>`) rather than cloning.
        let body_nodes = kb.rule_body_nodes(rid);
        // The spec bases the rule declares an explicit in-body `requires(Spec[…])`
        // for (desugared to `find_dictionary`, in the un-rewritten 1-arg OR the
        // WI-300-rewritten ≥2-arg form). A declared requirement is the rule's OWN
        // dictionary mechanism (WI-300) — respect it and never flag its ops, even at
        // a concrete carrier that cannot satisfy it (the guard decides that at fire
        // time; the user has explicitly acknowledged the obligation). A Horn rule
        // does NOT inherit its enclosing sort's `requires` chain (that gates
        // `@[simp]` equations, not clause bodies), so the in-body goal is
        // the only declaration site.
        let mut declared: SmallVec<[Symbol; 2]> = SmallVec::new();
        if let Some(fd) = fd_sym {
            // An INFERRED read (WI-20260925-P7VP4) is not a declaration: the author
            // acknowledged nothing, and it covers only calls this pass leaves undecided —
            // counting it would silence the refusal of a sibling call at a ground carrier.
            for node in body_nodes.iter().filter(|n| !is_inferred_requirement_read(kb, n)) {
                collect_find_dictionary_bases(kb, node, fd, &mut declared);
            }
        }
        // The calls whose goal at their carriers' types is asked once the walk is done: the
        // walk holds the stored body, and the provider search needs the KB
        // ([`CarrierApplication`]). Asked before the next clause is walked, so the refusals
        // come in the order of the clauses.
        let mut applications: Vec<CarrierApplication> = Vec::new();
        for node in body_nodes {
            let mut at_goal = Vec::new();
            check_occ_spec_op_requirements(kb, node, fd_sym, &declared, &mut at_goal, &mut applications);
            refused_calls.extend(at_goal.iter().filter_map(|e| e.span(kb)).map(|span| (rid, span)));
            errors.extend(at_goal.into_iter().map(|e| (e, Some(node.span.source))));
        }
        // A sealed load's clause was asked at that load, and a later load only adds rows a
        // search can find — it may not take one of the library's away, nor change who answers
        // at the library's types (kernel-language §8.3) — so a goal one answered still is.
        // Asked again, every later load ran the search for every such call of the library.
        if rule_body_is_typed_once(kb, rid) {
            continue;
        }
        for application in applications {
            if let Some(refusal) = application.refusal(kb) {
                refused_calls.push((rid, application.span));
                errors.push((refusal, Some(application.source)));
            }
        }
    }
    (errors, refused_calls)
}

/// WI-20260917-NR6FJ — the OPERATION-CALL twin of [`check_rule_body_requirements`].
///
/// That pass refuses a rule-body call to a SPEC OP whose concrete carrier provides no
/// instance. This one refuses a rule-body call to an ORDINARY OPERATION that DECLARED the
/// same obligation — `operation viaop(x: Plain) requires Desc[T = Plain]` — where nothing
/// can fill the slot. A `requires` is an inbound slot the CALLER fills; at a rule-body
/// call the caller is this clause, and if the named carrier provides nothing and the
/// clause declares no requirement of its own, the slot has no filler anywhere.
///
/// # What happened before, and why it is load-blocking
///
/// MEASURED, and the outcome depended on an irrelevance — whether the spec op carries a
/// DEFAULT body:
///
///   * BODY-LESS: the callee's body classifies as `DeferToRequirement`, reads a slot the
///     frame never bound, and `bridge_op_to_eval` raises `EvalError::Internal` — a
///     debug-build ABORT from a program that type-checked;
///   * DEFAULTED: the call silently folds the spec's default and ANSWERS, where the same
///     demand written `requires(Desc[T = Plain])` in the clause correctly declines.
///
/// The eval site's own comment asks for this refusal by name: *"it wants a LOAD refusal
/// naming the carrier sort and the missing provision … WI-1102 puts the refusal at the
/// CALL, at load, where the typer has both."*
///
/// # Why here and not at WI-1102's park
///
/// That park lives inside [`build_op_scoped_dicts`], which — MEASURED, by instrumenting
/// its first line — is NEVER CALLED for a rule-body caller. A rule-body call is a GOAL,
/// not an expression call, so it never reaches the expression typer at all. The park's
/// own rule-body gate (`OpSlotParkSite::for_call`'s `enclosing_op.is_some()`) is a
/// second, independent reason and not the operative one: removing it moves zero rows.
///
/// # The boundaries, each a population this must not swallow
///
///   * AT THE CALL, NEVER AT THE DECLARATION — `wi840_named_requires_slot_test` declares
///     a two-slot op over a spec nothing provides and never calls it. Legitimate: the
///     provision may come from whoever loads the file;
///   * A DECLARED IN-BODY `requires` SUPPRESSES IT, exactly as in the sibling pass — the
///     author has acknowledged the obligation and the guard decides at fire time;
///   * A TYPE-PARAMETER or PROJECTION carrier is skipped: there the caller supplies, and
///     WI-20260909-S8CBV's caller-coverage refusal already owns the undischargeable case;
///   * A RESOLVER BUILTIN is skipped, the same exemption and the same witness the sibling
///     pass takes (`PartialOrd.gt` never consults an `Ord` instance);
///   * `carrier_provides_spec`, not a bare `sort_provides`, so a WITNESS-supplied
///     provision counts.
pub(super) fn check_rule_body_operation_requires(kb: &mut KnowledgeBase) -> Vec<TypeError> {
    let mut errors: Vec<TypeError> = Vec::new();
    let fd_sym = kb.try_resolve_symbol(crate::parse::desugar_target::qualified(
        crate::parse::desugar_target::FIND_DICTIONARY,
    ));
    let rids: Vec<crate::kb::RuleId> = kb.live_rule_ids();
    for rid in rids {
        if kb.is_fact(rid) {
            continue;
        }
        let body_nodes: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        let mut declared: SmallVec<[Symbol; 2]> = SmallVec::new();
        if let Some(fd) = fd_sym {
            // Written reads only, as in the sibling pass: an inferred one declares nothing.
            for node in body_nodes.iter().filter(|n| !is_inferred_requirement_read(kb, n)) {
                collect_find_dictionary_bases(kb, node, fd, &mut declared);
            }
        }
        let mut calls: Vec<(Symbol, Option<Span>)> = Vec::new();
        for node in &body_nodes {
            let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(node)];
            while let Some(o) = stack.pop() {
                let Some(expr) = o.as_expr() else { continue };
                // A WOVEN call is still a call (WI-20260925-P7VP4 weaves an ordinary
                // operation's call through the clause's slot conditions before this runs),
                // and it owes the same slots.
                if let Expr::Apply { functor, .. } | Expr::ApplyWithin { functor, .. } = expr {
                    if Some(*functor) != fd_sym {
                        calls.push((*functor, Some(o.span.span)));
                    }
                }
                for_each_child(expr, |c| stack.push(Rc::clone(c)));
            }
        }
        for (functor, span) in calls {
            // AN OPERATION, and asked FIRST: a rule body is full of entity
            // constructors and data functors, and `op_dict_entries` would build a chain
            // for every one of them to answer "empty". The filter is the cheap read.
            if !crate::kb::op_info::operation_is_declared(kb, functor) {
                continue;
            }
            // The SPEC-OP population belongs to the sibling pass, which decides it from
            // the CALL's own carrier arguments; a builtin never consults an instance.
            if kb.is_builtin(functor) || lookup_spec_op_dispatch(kb, functor).is_some() {
                continue;
            }
            let entries: Vec<RequiresEntry> = op_dict_entries(kb, functor).op_entries().to_vec();
            for entry in entries {
                let spec_canon = kb.canonical_sort_sym(entry.required_sort);
                if declared
                    .iter()
                    .any(|d| kb.canonical_sort_sym(*d) == spec_canon)
                {
                    continue;
                }
                if spec_is_self_representing(kb, spec_canon) {
                    continue;
                }
                let Some(param) = spec_carrier_param_or_sole(kb, spec_canon) else {
                    continue;
                };
                let Some((_, bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
                    continue;
                };
                let Some(bound) = binding_for_param(kb, &bindings, param, BindingKeyMatch::Label)
                else {
                    continue;
                };
                if is_type_param_view(kb, bound) {
                    continue;
                }
                let Some(carrier) = sort_functor_of_view(kb, bound) else {
                    continue;
                };
                if carrier_provides_spec(kb, carrier, spec_canon) {
                    continue;
                }
                errors.push(TypeError::UnfillableOperationRequirement {
                    span,
                    callee_op: functor,
                    spec_sort_sym: entry.required_sort,
                    carrier_sym: carrier,
                });
            }
        }
    }
    errors
}

/// WI-583 / WI-20260822-J38JE item 4 — refuse every rule-body GOAL that has no goal
/// reading. Two shapes reach that verdict, and the pass is one because the question is
/// one: *is this term readable as a goal at all?*
///
///   * a rule-less OPERATION with a CONCRETE non-`Bool` return, used bare at its
///     declared arity (WI-583). A `Bool`-returning op there IS meaningful — it is the
///     operation's relational view, gated to `eq(op(args), true)` by WI-580's
///     [`KnowledgeBase::bare_bodied_bool_relation`] at resolve time (true ⇒ success,
///     false ⇒ fail, unground ⇒ suspend) — but a concrete non-`Bool` op falls through
///     to a silent failed relation lookup.
///   * a non-BOOLEAN CONSTANT (`:- 42`, `:- "hello"`), which names no predicate at all
///     (item 4). `true` / `false` ARE readable and are not flagged: a boolean constant
///     in goal position is a SEARCH, answered in `SearchStream::step_init` — `true`
///     succeeds, `false` fails, at every goal position (spec §5.3).
///
/// Both are what the repo principle "prefer a loud error over a silent skip" rejects,
/// and both were SILENT before their respective fixes: the op fell through to a failed
/// relation lookup, the constant to no lookup at all. This is the static, load-time
/// face of the resolver's goal routing — the sibling of [`check_rule_body_requirements`]
/// (WI-642), run in the same phase so `build_op_signatures` has settled every op's
/// return type.
///
/// Each error carries the `SourceId` of the occurrence it was raised on, which is what
/// makes it render `path:line:col` — the surrounding block's other passes are whole-KB
/// and push untagged errors (see the `sources.resize` at the call site).
///
/// DELIBERATELY NOT flagged (each is either correct or pre-existing, never a
/// regression): a `Bool`-returning op whose body is absent (an abstract spec op,
/// which dispatches through its `requires` dictionary — WI-573) or effectful
/// (which `bare_bodied_bool_relation` already declines to route on purity
/// grounds); a NON-concrete return (a bare type parameter that may instantiate
/// to `Bool`); the functional-relation form `f(args, result)` (arity + 1); a
/// rule-backed functor (a genuine relation). See `check_goal_atom_reading`.
///
/// A THIRD SHAPE: a goal on a rule-less operation whose ARGUMENT LIST is neither the
/// operation's parameter list nor that list and one positional result column
/// ([`operation_goal_arity_error`]). It is the operation's call — there is no clause to
/// prove it against — and no call has that shape, so it is refused wherever a goal is
/// proved, a `|` branch and a quantifier's body included.
///
/// A FOURTH SHAPE: a `const` at a goal (WI-20260822-NDG34). A `Bool` const with a
/// load-time value is folded by the loader to the literal it holds, a search
/// (`Loader::goal_const_value`), so one that reaches here is either of another type,
/// which names no truth, or a `Bool` with no value to fold
/// ([`crate::kb::load::ConstGoalProblem`]). Applied (`flag()`), it is the call the typer
/// refuses in a value slot and an operation body, [`TypeError::UnknownApplyFunctor`]. No
/// clause is filed under a const (`Loader::refuse_if_head_names_no_relation`), so a const is never a
/// relation's name here.
pub(super) fn check_rule_body_goal_readings(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut errors: Vec<(TypeError, Option<crate::span::SourceId>)> = Vec::new();
    let mut held_to_parameters: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut const_goals: Vec<Rc<NodeOccurrence>> = Vec::new();
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid) {
            continue; // facts have no body
        }
        for atom in kb.rule_body_nodes(rid) {
            check_goal_atom_reading(
                kb,
                atom,
                &mut errors,
                &mut held_to_parameters,
                &mut const_goals,
            );
        }
    }
    // 077 S3.5c — a quantified constraint's goals are held to what a rule body's are (§6.2), and
    // no clause holds them: they are its guard's.
    let constraint_goals: Vec<Rc<NodeOccurrence>> = kb.written_constraint_goals().cloned().collect();
    for atom in &constraint_goals {
        check_goal_atom_reading(kb, atom, &mut errors, &mut held_to_parameters, &mut const_goals);
    }
    for goal in held_to_parameters {
        if let Some(e) = operation_goal_arity_error(kb, &goal) {
            errors.push((e, Some(goal.span.source)));
        }
    }
    for goal in const_goals {
        if let Some(e) = const_goal_error(kb, &goal) {
            errors.push((e, Some(goal.span.source)));
        }
    }
    // ONE GOAL IN THE TEXT REPORTS ONCE — WI-1034's rule for `check_rule_body_goals`,
    // which this pass did not obey (WI-20260902-8K4RB). A `-:` multi-head rule desugars
    // to one clause per conclusion SHARING THE BODY, so a single bad goal arrives here
    // through N `RuleId`s and every variant this pass raises was printed N times, at one
    // byte-identical `line:col`. MEASURED, `rule banded: 42 -: gte(?d, 0), lte(?d, 9)`
    // reported the constant refusal TWICE at `4:5` — a pre-existing defect of the two
    // older members, found while checking that the new one obeyed the rule.
    //
    // KEYED ON (variant, source, span) and not on the rendered message: rendering needs a
    // `&KnowledgeBase` walk per error, and the identity that matters is the POSITION plus
    // WHICH refusal it is — two different verdicts about one span would still both
    // survive, and each of these variants is a function of the goal written there.
    let mut seen: HashSet<(
        std::mem::Discriminant<TypeError>,
        Option<crate::span::SourceId>,
        Option<(u32, u32)>,
    )> = HashSet::new();
    errors.retain(|(e, src)| {
        seen.insert((
            std::mem::discriminant(e),
            *src,
            e.span(kb).map(|sp| (sp.start, sp.end)),
        ))
    });
    errors
}

/// The children of `expr` the resolver PROVES as goals, `tuple(…)` wrapper unwrapped —
/// the occurrence-side reading of the ONE slot table
/// ([`KnowledgeBase::goal_slot_readings`]), filtered to [`SlotReading::Proved`].
///
/// READ FROM THE TABLE, not written here. This pass used to carry a hand-written
/// allowlist of three symbols (`reflect.not`, `kernel.or`, `kernel.push_choice`) and
/// that list was WRONG BY OMISSION: a bounded quantifier's body and a discharge's
/// consequent are goal positions the resolver runs, and neither was entered — so
/// `(forall ?x in [1]: 42)` loaded clean and answered nothing while `not(42)` was
/// refused, one spelling with two readings decided by depth, which is the exact defect
/// WI-20260822-J38JE exists to remove. Found by /code-review. WI-1058 built the table
/// for this reason and `child_body_positions` (`rule_dispatch.rs`) already reads it; this is the
/// last hand-written copy retired.
///
/// `Assumed` is deliberately NOT here. A discharge's ANTECEDENTS are hypotheses — the
/// predicates its consequent proves against — so they are a binding position, not a
/// proved one, and the walks that refuse a dead goal have always left them alone
/// ([`GoalCommit`]'s doc carries the measurement). `Binders` is not a goal at all.
///
/// The three functor-bearing shapes are all read, because the SAME connective arrives
/// as an `Apply` when the loader lowered it from source and as a `Constructor` when it
/// was materialized from a term (`forall_impl` names no operation) — the point
/// `assumed_body_functors` makes about its own head test.
pub(super) fn proved_goal_children(kb: &KnowledgeBase, expr: &Expr) -> Vec<Rc<NodeOccurrence>> {
    let Some((functor, pos_args, _)) = expr_call_parts(expr) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for slot in kb.goal_slot_readings(functor, pos_args.len()) {
        if slot.reading != crate::kb::SlotReading::Proved {
            continue;
        }
        let Some(child) = pos_args.get(slot.index) else {
            continue;
        };
        if slot.tuple_wrapped {
            out.extend(tuple_goal_children_occ(kb, child));
        } else {
            out.push(Rc::clone(child));
        }
    }
    out
}

/// The components of a tuple-wrapped goal slot — the occurrence-side peer of
/// `KnowledgeBase::tuple_goal_children`, and the same defensive fallback: a body that
/// is not a `tuple` is ONE goal, returned as-is rather than dropped, so no goal escapes
/// the walk. Reached only from the slot table's `tuple_wrapped` rows, which is what
/// keeps a user functor named `tuple` from having its data arguments walked as goals.
fn tuple_goal_children_occ(
    kb: &KnowledgeBase,
    body: &Rc<NodeOccurrence>,
) -> Vec<Rc<NodeOccurrence>> {
    match goal_tuple_parts(kb, body) {
        Some(args) => args.iter().map(Rc::clone).collect(),
        None => vec![Rc::clone(body)],
    }
}

/// The components of a tuple-wrapped goal slot's `tuple(g₁, …, gₙ)` wrapper, or `None` for a
/// body that is one goal ([`tuple_goal_children_occ`]).
pub(super) fn goal_tuple_parts<'a>(
    kb: &KnowledgeBase,
    body: &'a Rc<NodeOccurrence>,
) -> Option<&'a [Rc<NodeOccurrence>]> {
    body.as_expr()
        .and_then(expr_call_parts)
        .filter(|(f, _, _)| kb.local_name_of(*f) == "tuple")
        .map(|(_, pos_args, _)| pos_args)
}

/// Classify one goal-position occurrence for [`check_rule_body_goal_readings`]:
/// recurse THROUGH a goal connective into its (goal) arguments, else flag a head with
/// no goal reading — a rule-less non-Bool operation, a non-boolean constant, or (since
/// WI-20260902-8K4RB) the subject of a bodyless EQUATION, whose clauses index under the
/// `eq`/`unify` connective so the name owns none.
/// Iterative (explicit worklist) so a deeply-nested connective body cannot overflow the
/// host stack — mirrors [`check_occ_spec_op_requirements`].
///
/// THE DESCENT IS THIS PASS'S OWN, and it is WIDER than `undefined_rule_body_goals`'
/// (WI-863/WI-1034): every PROVED goal slot is checked here — a bare `or` /
/// `push_choice` branch, a bounded quantifier's body, a discharge's consequent — where
/// a goal that merely NAMES NOTHING in one of those is tolerated. The two rules are not
/// in conflict; they answer different questions. A name in a branch that may never need
/// to answer might exist in another program or another load phase, and refusing it
/// would reject a program that computes the right answer (`push_choice_test` names
/// undefined branches on purpose). A term with NO READING has no such defence: `42` is
/// not a goal in any program, in any branch, under any binding. MEASURED before this:
/// `:- base(9) | 42` and `:- (forall ?x in [1]: 42)` both loaded clean.
///
/// The slots come from [`proved_goal_children`], which reads the ONE table. A
/// hand-written list is what made the quantifier hole, so the list is not written here.
fn check_goal_atom_reading(
    kb: &KnowledgeBase,
    atom: &Rc<NodeOccurrence>,
    errors: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
    // The goals [`operation_goal_arity_error`] is asked about once the walk is over: it
    // interns, and this walk holds the KB shared.
    held_to_parameters: &mut Vec<Rc<NodeOccurrence>>,
    // The const goals [`const_goal_error`] judges once the walk is over, for the same
    // reason: it reads the const's load-time value, which memoizes.
    const_goals: &mut Vec<Rc<NodeOccurrence>>,
) {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(atom)];
    while let Some(o) = stack.pop() {
        let Some(expr) = o.as_expr() else {
            // A non-`Expr` occurrence kind (Pattern / Type / EffectExpr) — never a goal.
            // A LITERAL goal is NOT here: it arrives as `Expr::Const`, which the match
            // below reads (WI-20260822-J38JE item 4); this arm's old comment claimed it,
            // and that claim is what let `:- 42` through.
            continue;
        };
        // DESCEND FIRST, and unconditionally. The old order asked "is this a
        // connective?" against a three-symbol allowlist and `continue`d, which meant a
        // goal-bearing functor OUTSIDE that list (`forall_in`, `forall_impl`) fell to
        // the `is_builtin` skip below with its goal slots never visited. Reading the
        // slot table instead makes the descent total over the connectives the resolver
        // actually runs, and costs nothing on a plain atom — whose arguments are DATA,
        // so the table answers empty.
        stack.extend(proved_goal_children(kb, expr));
        // A goal with a column named `result:` (proposal 069 §1.1) binds the call's
        // result, as the functional view does.
        let mut names_result = false;
        let (f, provided) = if let Some((f, pos, named)) = expr_call_parts(expr) {
            names_result = named.iter().any(|(label, _)| is_result_label(kb, *label));
            (f, pos.len() + named.len())
        } else {
            match expr {
                Expr::Ref(s) | Expr::Ident(s) => (*s, 0), // a nullary reference
                // WI-20260822-J38JE item 4 — a CONSTANT goal. The BOOLEAN one has a
                // reading and is not this pass's business: `true` succeeds and `false`
                // fails, at every goal position, answered in `SearchStream::step_init`.
                // Every other constant has no reading, and before this had no diagnostic
                // either — the goal-position gates all key on a FUNCTOR (this pass's op
                // record, WI-1034's `undefined_functor`), and a constant has none.
                Expr::Const(lit) => {
                    if !matches!(lit, Literal::Bool(_)) {
                        errors.push((
                            TypeError::ConstantInGoalPosition {
                                span: Some(o.span.span),
                                literal: {
                                    let mut buf = String::new();
                                    crate::persistence::print::write_literal(lit, &mut buf);
                                    buf
                                },
                            },
                            Some(o.span.source),
                        ));
                    }
                    continue;
                }
                _ => continue,
            }
        };
        // WI-20261029-50361 — a namespace is no relation, and its goal answered `true`
        // through the clause its declaration files under its own name.
        if kb.is_namespace_only(f) {
            errors.push((
                TypeError::NamespaceAsGoal {
                    span: Some(o.span.span),
                    namespace: f,
                },
                Some(o.span.source),
            ));
            continue;
        }
        if kb.has_kind(f, crate::intern::SymbolKind::Const) {
            const_goals.push(Rc::clone(&o));
            continue;
        }
        // A resolver builtin (`eq`/`neq`/`gt`/`find_dictionary`/…) has its own
        // goal semantics — skip. We deliberately do NOT recurse into its value
        // operands: a non-Bool op-call inside `eq(length(?l), 3)` is a value, not
        // a goal.
        if kb.is_builtin(f) {
            continue;
        }
        // Is it an operation with a built signature? (cheap map lookup) A
        // non-operation (unresolved name / relation-only functor) is not this
        // pass's concern — an unresolved name is diagnosed elsewhere.
        let Some(sig) = kb.op_record(f).and_then(|r| r.signature.as_ref()) else {
            // WI-20260902-8K4RB — EXCEPT for one non-operation that IS this pass's
            // concern: the subject of a bodyless EQUATION. It has no op record (the
            // equation declares no operation) and it RESOLVES (the mint stamped it
            // `EquationFunctor`), so it fell through this gate AND through WI-1034's
            // "names nothing" refusal, and the goal answered the empty relation in
            // silence — `not(…)` around it answering ONE.
            //
            // ASKED THROUGH [`KnowledgeBase::cites_a_relation`], never as a kind test,
            // because a scope may write one name in BOTH head shapes and then a
            // predicate clause IS indexed under it; that function is WI-898's single
            // owner of "does this name denote a relation" and deriving the answer from
            // the clause index is what keeps this from being a second, order-dependent
            // one. Driven in both directions by
            // `a_predicate_clause_on_the_same_name_keeps_the_goal_legal`.
            if kb.has_kind(f, crate::intern::SymbolKind::EquationFunctor) && !kb.cites_a_relation(f)
            {
                errors.push((
                    TypeError::EquationSubjectInGoalPosition {
                        span: Some(o.span.span),
                        functor: f,
                    },
                    Some(o.span.source),
                ));
            }
            continue;
        };
        // A goal on a RULE-LESS operation is that operation's call, and its argument list
        // is held to the parameter list ([`operation_goal_arity_error`]) — unless it is one
        // of the two spellings with nothing to hold: every parameter positional, alone
        // (the declared arity, read below) or with one more positional column (the
        // functional-relation view). A spec operation's goal is typed as a call where it
        // stands, and its verdict is raised there.
        if let Some((_, pos, named)) = expr_call_parts(expr) {
            let declared = sig.params.len();
            let positional_and_whole =
                named.is_empty() && (pos.len() == declared || pos.len() == declared + 1);
            if !positional_and_whole
                && spec_op_call_parent(kb, f).is_none()
                && kb.rules_by_functor_iter(f).next().is_none()
            {
                held_to_parameters.push(Rc::clone(&o));
            }
        }
        // Only the BARE / DIRECT goal form — the op used at its DECLARED arity —
        // is gated as a condition (`f(args)` ≡ `eq(f(args), true)` for a Bool op).
        // The FUNCTIONAL-RELATION form `f(args, result)` (arity + 1, the extra arg
        // is the result column — e.g. stdlib `needs_rebuild`'s
        // `status(?fs, ?p, FileStatus(…))` ≡ `eq(status(?fs, ?p), result)`) is a
        // pre-existing relational pattern WI-583 does not touch, and any other count is
        // the arity verdict's, taken above — skip any call whose arity ≠ the op's
        // parameter count.
        if provided != sig.params.len() || names_result {
            continue;
        }
        // Classify the return sort HEAD. Only a CONCRETE non-Bool sort is a
        // category error. A non-concrete return (a bare type parameter or
        // projection — `sort_functor_of_view` = `None`) cannot be proven non-Bool
        // (it may instantiate to `Bool` at a call site), so it is left alone, not
        // flagged — avoiding a false positive on a generic op like
        // `run[T](t: Thunk[T]) -> T`. A `Bool` return (by short name, exactly as
        // `bare_bodied_bool_relation` compares) is gated to `eq(op(args), true)`
        // by the resolver, so it is not an error either.
        let Some(return_sort) = sort_functor_of_view(kb, &sig.return_type) else {
            continue;
        };
        if kb.sort_sym_is_bool(return_sort) {
            continue;
        }
        // A non-Bool op that is ALSO rule-backed reads as the RELATION (the
        // rule-less gate of design §3.3 / `bare_bodied_bool_relation`): its rules
        // are its relational definition, so it resolves relationally, not an
        // error. The borrowing `rules_by_functor_iter` short-circuits at the first
        // rule — no `Vec` alloc for this cold, per-op check.
        if kb.rules_by_functor_iter(f).next().is_some() {
            continue;
        }
        errors.push((
            TypeError::NonBoolOpInGoalPosition {
                span: Some(o.span.span),
                op_sym: f,
                return_sort,
            },
            Some(o.span.source),
        ));
    }
}

/// WI-20260822-NDG34 — the verdict on a const written as a goal that the loader left
/// standing (see [`check_rule_body_goal_readings`]'s fourth shape). An applied `Bool` const
/// (`flag()`), or one of a function type, is the call refused everywhere else; any other
/// const of another type names no truth, applied or not, and its repairs are the data
/// ones. `None` for a `Bool` const whose known value is of another type: its declaration
/// is refused for that already, and a second error here would say the same thing worse.
fn const_goal_error(kb: &mut KnowledgeBase, goal: &Rc<NodeOccurrence>) -> Option<TypeError> {
    use crate::kb::load::ConstGoalProblem;
    let span = Some(goal.span.span);
    let expr = goal.as_expr()?;
    let (name, applied) = match expr {
        Expr::Ref(c) | Expr::Ident(c) => (*c, false),
        _ => (expr_call_parts(expr)?.0, true),
    };
    let ty = kb
        .const_type(name)
        .cloned()
        .expect("a loaded const has its declared type (`Loader::load_const`)");
    let problem = if kb.const_type_is_bool(name) {
        if applied {
            return Some(TypeError::UnknownApplyFunctor { span, name });
        }
        match kb.const_slot_value(name) {
            Err(unavailable) => ConstGoalProblem::ValueUnavailable {
                reason: unavailable.describe(kb, name),
            },
            Ok(Literal::Bool(_)) => ConstGoalProblem::NotFolded,
            Ok(_) => return None,
        }
    } else if applied && type_is_callable(kb, &ty) {
        return Some(TypeError::UnknownApplyFunctor { span, name });
    } else {
        ConstGoalProblem::NotBool {
            ty: type_display_name_value(kb, &ty),
        }
    };
    Some(TypeError::ConstInGoalPosition {
        span,
        name,
        problem,
    })
}

/// The verdict on a QUERY's call of the operation `functor`: its arguments fill the parameter
/// list, as a clause's call is judged at load — by the same binder and verdict
/// ([`bind_call_arguments`], [`call_arity_error`]), so the two cannot come to admit different
/// spellings. A query has no typer and no other check; before this, a call with too few was
/// folded to the name or left undecided, and one with too many was read by its first
/// arguments (WI-20261030-4BXDW). At a goal (`at_goal`) the positional result column is
/// admitted, and a `result:` label, which a query does not read, is refused; in a value slot a
/// `result:` label names no parameter, as anywhere. One refusal is the query's own: a parameter
/// left out for its default, which the typer fills (proposal 069) and nothing does in a query —
/// `?r <=> g()` over `g(n: Int64 = 5)` bound the name `g`. Declined, as at a clause's goal: an
/// operation with a variadic capture, whose labels the typed call folds into the capture.
pub(crate) fn query_call_arity_error(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_count: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    at_goal: bool,
    span: Span,
) -> Option<TypeError> {
    if kb.op_capture_param(functor).is_some() {
        return None;
    }
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let span = Some(span);
    if at_goal && named_args.iter().any(|(label, _)| is_result_label(kb, *label)) {
        return Some(TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationArgument {
                op_name: functor,
                param: kb.intern("result"),
            },
            expected: "the result written as one more positional argument, after the call's \
                       own — a query reads no `result:` column"
                .to_string(),
            actual: "a `result:` label".to_string(),
        });
    }
    let mut binding =
        bind_call_arguments(kb, &rec.params, pos_count, named_args, functor, "this operation", span);
    let mut found = std::mem::take(&mut binding.label_errors);
    let pos = if at_goal { NodePos::RuleBodyGoal } else { NodePos::Value };
    found.extend(call_arity_error(
        kb,
        &rec.params,
        &binding,
        pos_count + named_args.len(),
        None,
        functor,
        pos,
        span,
    ));
    if found.is_empty() {
        // Positional arguments rank among the parameters no label names
        // ([`positional_param_indices`]), so the one left out is the first of those past them.
        let left_out = rec
            .params
            .iter()
            .filter(|(param, _)| !named_args.iter().any(|(label, _)| same_label(kb, *param, *label)))
            .nth(pos_count);
        if let Some((param, _)) = left_out {
            found.push(TypeError::Other {
                site: TypeError::here(),
                span,
                context: TypeErrorContext::OperationArgument {
                    op_name: functor,
                    param: *param,
                },
                expected: "an argument for every parameter — a query has no typer to fill a \
                           parameter's default: write the argument"
                    .to_string(),
                actual: format!(
                    "the call leaving `{}` out",
                    short_name_of(kb.local_name_of(*param))
                ),
            });
        }
    }
    (!found.is_empty()).then(|| aggregate_errors(found))
}

/// The verdict on a goal that CALLS a rule-less operation: its arguments fill the
/// operation's parameter list (kernel §5.4) — at the declared arity, a `Bool` operation's
/// condition, or, with no label, with one positional argument more: the functional-relation
/// view's result column (§5.3). Judged by the binder and the verdict a spec operation's goal
/// gets from the typer ([`bind_call_arguments`], [`call_arity_error`]), so the two kinds of
/// callee cannot come to admit different spellings.
///
/// Such a goal reached no check before: the rule-body walk leaves a subgoal no clause
/// heads to the pass that owns a name defined nowhere, which an operation is not, and
/// [`check_goal_atom_reading`] read a goal at the declared arity only. So
/// `Util.sub2(1, ?r, y: 5)` — a label, and a positional argument no parameter takes —
/// loaded and answered nothing, where the same spelling on a spec operation was refused.
///
/// Declined: an operation with a variadic capture, whose labels the typed call path folds
/// into the capture — a goal on one is read as before.
fn operation_goal_arity_error(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
) -> Option<TypeError> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        return None;
    };
    if kb.op_capture_param(*functor).is_some() {
        return None;
    }
    let rec = crate::kb::op_info::lookup_operation_info(kb, *functor)?;
    let span = Some(goal.span.span);
    // A column named `result:` is the goal's result, not an argument (proposal 069 §1.1).
    let named_args: Vec<(Symbol, Rc<NodeOccurrence>)> = named_args
        .iter()
        .filter(|(label, _)| !is_result_label(kb, *label))
        .cloned()
        .collect();
    let named_args = named_args.as_slice();
    let mut binding = bind_call_arguments(
        kb,
        &rec.params,
        pos_args.len(),
        named_args,
        *functor,
        "this operation",
        span,
    );
    let mut found = std::mem::take(&mut binding.label_errors);
    found.extend(call_arity_error(
        kb,
        &rec.params,
        &binding,
        pos_args.len() + named_args.len(),
        None,
        *functor,
        NodePos::RuleBodyGoal,
        span,
    ));
    (!found.is_empty()).then(|| aggregate_errors(found))
}

/// WI-20260923-32XFQ — every in-body `find_dictionary(instance, …)` read under `occ` a
/// declaration gave — a guard's — handed its slot-0 INSTANCE, in the walk's order. An inferred
/// read is no declaration, at the top of a body or in a connective's goal slot
/// ([`is_inferred_requirement_read`]).
/// Iterative (explicit stack) so a deeply-nested body cannot overflow the host stack.
fn for_each_find_dictionary_instance(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fd_sym: Symbol,
    mut visit: impl FnMut(&Rc<NodeOccurrence>),
) {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(o) = stack.pop() {
        if is_inferred_requirement_read(kb, &o) {
            continue;
        }
        let Some(expr) = o.as_expr() else { continue };
        if let Expr::Apply {
            functor, pos_args, ..
        } = expr
        {
            if *functor == fd_sym {
                if let Some(instance) = pos_args.first() {
                    visit(instance);
                }
            }
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
}

/// Push the canonical spec base of every in-body `find_dictionary` read reachable under
/// `occ` into `out` (see [`check_rule_body_requirements`]). The spec base is the read's first
/// positional arg, reduced to `Eq` via [`occ_head_symbol`]. Iterative walk so a
/// deeply-nested body cannot overflow the host stack.
fn collect_find_dictionary_bases(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fd_sym: Symbol,
    out: &mut SmallVec<[Symbol; 2]>,
) {
    for_each_find_dictionary_instance(kb, occ, fd_sym, |instance| {
        if let Some(base) = occ_head_symbol(instance) {
            let canon = kb.canonical_sort_sym(base);
            if !out.contains(&canon) {
                out.push(canon);
            }
        }
    });
}

/// Walk `occ` for spec-op Apply calls and push a `MissingRequiresForSpecOp` for
/// each whose requirement is statically missing (see
/// [`check_rule_body_requirements`]). Iterative (explicit stack) so a deeply-nested
/// body cannot overflow the host stack.
pub(super) fn check_occ_spec_op_requirements(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fd_sym: Option<Symbol>,
    declared: &[Symbol],
    errors: &mut Vec<TypeError>,
    // The calls admitted on their carriers' sorts at carriers that are applications, whose
    // goal at those types is resolved once the walk is done ([`CarrierApplication`]).
    applications: &mut Vec<CarrierApplication>,
) {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(o) = stack.pop() {
        let Some(expr) = o.as_expr() else { continue };
        // A spec-op call carries a functor + args in any of the three functor-bearing
        // forms `occ_head_symbol` / the sibling `simp_fire_guard_holds` recognize
        // (Apply, plus a Constructor/Instantiation that materialized a spec-op head).
        // `find_dictionary` is itself a builtin goal (its args carry the witness
        // `Ref(op)` and carrier vars, not a call) — never a spec op, so skip it.
        if let Some((functor, pos_args, named_args)) = expr_call_parts(expr) {
            if Some(functor) != fd_sym {
                // WI-883 — a DEFAULTED member too: its default's sibling calls need the
                // carrier's instance exactly as a body-less call does, when the spec has an
                // ABSTRACT member — asked on the failure path only, inside.
                let spec_sort = lookup_spec_op_dispatch(kb, functor)
                    .map(|s| (s, false))
                    .or_else(|| defaulted_spec_op_parent(kb, functor).map(|s| (s, true)));
                if let Some((spec_sort, defaulted)) = spec_sort {
                    check_one_spec_op_requirement(
                        kb, &o, functor, pos_args, named_args, spec_sort, defaulted, declared,
                        errors, applications,
                    );
                }
            }
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
}

/// WI-20260929-05ZQE — the calls in `occ` of a resolver builtin on a spec operation, each at
/// the carriers it fixes ([`CarrierApplication::at_a_builtin`]), for a goal no other pass
/// asks: a query's or a constraint's goal that calls no operation owing a dictionary, which
/// the query route types for nothing else (`?x <=> true + false` answered a residual goal, where
/// a clause's is refused — MEASURED).
pub(super) fn builtin_calls_at_fixed_carriers(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Vec<CarrierApplication> {
    let mut out = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(o) = stack.pop() {
        let Some(expr) = o.as_expr() else { continue };
        if let Some((functor, pos_args, named_args)) = expr_call_parts(expr) {
            let spec_sort =
                lookup_spec_op_dispatch(kb, functor).or_else(|| defaulted_spec_op_parent(kb, functor));
            if let Some(spec_sort) = spec_sort.filter(|_| {
                host_implements(kb, functor) && !host_implements_at_any_carrier(kb, functor)
            }) {
                if let Some(check) = aligned_call_args(kb, functor, pos_args, named_args)
                    .as_deref()
                    .and_then(|args| CarrierApplication::at_a_builtin(kb, &o, functor, args, spec_sort))
                {
                    out.push(check);
                }
            }
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    out
}

/// Decide one rule-body spec-op call (see [`check_rule_body_requirements`]),
/// pushing `MissingRequiresForSpecOp` iff its requirement is statically missing.
pub(super) fn check_one_spec_op_requirement(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    spec_sort: Symbol,
    // WI-883 — `functor` has a body: a DEFAULTED member, which owes an instance only when
    // its spec has an abstract member ([`spec_has_an_abstract_member`]).
    defaulted: bool,
    declared: &[Symbol],
    errors: &mut Vec<TypeError>,
    applications: &mut Vec<CarrierApplication>,
) {
    // A spec op the HOST answers for every carrier never fails for a *missing spec
    // instance*, so it is not this pass's concern — skip it ([`host_implements`]):
    //   * `Additive.add`/`sub`, `Multiplicative.mul` and the rest of the arithmetic
    //     family — builtins that never consult an instance, so a `requires` could not fix
    //     them; a non-numeric carrier is a plain resolution failure.
    //   * NOT the semantic equality, `PartialEq.eq` ([`is_semantic_equality`]): a call of it
    //     is its carrier's member, so a carrier that provides no `PartialEq` is a missing
    //     dictionary, as for the comparisons below.
    //   * NOT the comparisons, since WI-20260909-SM910. `PartialOrd.gt`/`gte`/`lt`/`lte`
    //     are no builtins: their primitive runs a carrier's member it realizes
    //     (`Int64.gt`), behind dispatch, so a carrier with no order is a missing
    //     dictionary, refused here like any spec op's. (Stdlib `needs_rebuild` compared
    //     two `Timestamp`s this way, which provide no order; it compares their values.)
    //   * WI-883 — and any callee the HOST owes ([`host_implements`]): an `operation_map`
    //     entry or `@[host_implemented]` claim on the operation itself serves every
    //     carrier, as the operation-body refusal already reads it. Two predicates for one
    //     question made a call's verdict depend on which body it was written in.
    //   * WI-20260929-05ZQE — A BUILTIN only where the call leaves its carrier open, which it
    //     answers from the values: at a carrier the call fixes it computes the spec's host
    //     carriers alone, and is asked below as an operation body asks it
    //     ([`CarrierApplication::at_a_builtin`]).
    if host_implements_at_any_carrier(kb, functor) {
        return;
    }
    // Only a spec op with a CARRIER parameter grounds its instance from its
    // arguments; a nullary / all-content op (`Monoid.unit()`) never can — the same op
    // the WI-300 witness scan skips ([`op_has_spec_carrier_param`]). Its instance is
    // the one its bracket or the type expected of its result names, which the typer
    // reads at the call, as in an operation body (`judged_at_the_call`).
    if !op_has_spec_carrier_param(kb, functor, spec_sort) {
        return;
    }
    // Host built-ins (stdlib specs with zero providers by design — `Map`, `List`,
    // `Stream`) resolve their ops directly at runtime; only a spec that warrants
    // the abstract check (≥1 provider, or a user-defined spec) can be statically
    // missing. The SAME gate the WI-325 op-body diagnostic uses.
    if !spec_warrants_abstract_check(kb, spec_sort) {
        return;
    }
    // The rule explicitly declares this requirement in its body — its own WI-300
    // dictionary. Respect it (never flag; the fire-time guard handles satisfaction).
    //
    // Exact-symbol match, NOT transitive coverage: a declared `requires(Eq[T])` does
    // NOT suppress a call to a non-builtin op whose spec merely lies in `Eq`'s
    // requires-chain, because `declared` carries only spec SYMBOLS (no type-args) — it
    // cannot tell that the declared `Eq[T]` and the op's carrier are the SAME type. A
    // carrier-blind transitive suppression would hide a genuine missing instance when
    // the op is applied to a different carrier than the declared requirement ranges
    // over (`requires(Ord[A])` does not cover a `PartialEq` op applied to some
    // unrelated `B`). This exact-match is SOUND (it never wrongly suppresses) but
    // INCOMPLETE (it over-diagnoses a transitively-covered non-builtin op). Direction
    // A's own witnesses (`eq`/`gt`) are builtins, returned above at the `is_builtin`
    // gate, so they never reach here regardless — hence no current driver.
    //
    // WI-653 DELIVERED the reusable carrier-alignment mechanism this needs
    // ([`op_requires_covers`] / [`compose_reached_carrier_map`] /
    // [`reached_carrier_matches_call`] — thread the declared requirement's carrier
    // through the requires chain and σ-align it with the call's). Wiring it here (a
    // carrier-aware transitive suppression: collect `declared` WITH carriers in
    // `collect_find_dictionary_bases`, read the call carrier as this fn already does
    // below) is a clean follow-up gated on an actual driver — deferred to keep the
    // exact-match's soundness until one exists.
    if declared.contains(&kb.canonical_sort_sym(spec_sort)) {
        return;
    }
    let aligned = aligned_call_args(kb, functor, pos_args, named_args);
    if host_implements(kb, functor) {
        if let Some(check) =
            aligned.as_deref().and_then(|args| CarrierApplication::at_a_builtin(kb, occ, functor, args, spec_sort))
        {
            applications.push(check);
        }
        return;
    }
    let (outcome, refusal) = aligned_carrier_outcome(kb, functor, aligned.as_deref(), spec_sort);
    // `Suspend` (under-determined) is never an error — only a known carrier that provides
    // no instance is statically missing.
    //
    // WI-20261127-S4XD6 — and `Fire` is a verdict on the carriers' SORTS: `CB provides
    // Store2[State = Buf[T = String, N = Bool]]` makes `Buf` a carrier of `Store2`, so a call
    // at `Buf[T = Int64, N = Bool]` fired, loaded, and ran `CB`'s member on an `Int64`
    // buffer (MEASURED, 21), where the same call in an operation body is refused: no row
    // answers at those bindings. Where the call fixes its carriers at applications of a sort,
    // which provision answers is asked of the goal at those types, as an operation body's
    // call is ([`CarrierApplication`]).
    if matches!(outcome, FindDictOutcome::Fire) {
        if let Some(application) = aligned
            .as_deref()
            .and_then(|args| CarrierApplication::of_call(kb, occ, functor, args, spec_sort))
        {
            if !defaulted || defaulted_call_owes_an_instance(kb, functor, spec_sort) {
                applications.push(application);
            }
        }
        return;
    }
    if !matches!(outcome, FindDictOutcome::DontFire) {
        // An equality at a sort with abstract values that declares none is refused here, as an
        // operation body's and a query's are, not left to fail where it runs: `=` at `Sp` is
        // the equality the program declares for `Sp` (WI-20261129-AAGB8).
        if is_semantic_equality(kb, functor) {
            if let Some(carrier_sym) = unprovided_abstract_carrier(kb, functor, pos_args, named_args, spec_sort) {
                errors.push(TypeError::UnfillableOperationRequirement {
                    span: Some(occ.span.span),
                    callee_op: functor,
                    spec_sort_sym: spec_sort,
                    carrier_sym,
                });
            }
        }
        return;
    }
    // WI-883 — A CONCRETE CARRIER IS SAID SO. `MissingRequiresForSpecOp` is the ABSTRACT
    // case's sentence ("covering abstract type parameter … on enclosing sort"), which is
    // wrong on both counts here: the carrier is a ground sort and a rule has no enclosing
    // sort to annotate. `UnfillableOperationRequirement` is the rule-body sentence for
    // exactly this — the carrier provides no such spec and the clause declares no
    // `requires(…)` — and its two repairs are the two that exist. The degenerate
    // `DontFire` (no operation record) names no carrier and keeps the old one.
    // WI-883 — A DEFAULTED member is owed an instance only where
    // [`defaulted_call_owes_an_instance`] says (its spec has an ABSTRACT member, or something
    // provides the spec and the member takes the carrier), and never at the REFLEXIVE
    // carrier: a sort's own member on its own value (`Box.twice(box(1))`) reads the
    // self-receiver `b: Box` as the carrier, and `sort_provides(Box, Box)` is false — so
    // without this it was refused "`Box` provides no `Box`", a repair that is not one
    // (measured). Asked HERE, on the failure path, because the abstract-member walk visits
    // every operation of the spec (found by /code-review: every rule-body call to a defaulted
    // `List` member paid it).
    if defaulted
        && (!defaulted_call_owes_an_instance(kb, functor, spec_sort)
            || matches!(refusal, Some(GuardRefusal::Carrier(c)) if same_sort_canonical(kb, c, spec_sort)))
    {
        return;
    }
    match refusal {
        Some(GuardRefusal::Carrier(carrier_sym)) => {
            errors.push(TypeError::UnfillableOperationRequirement {
                span: Some(occ.span.span),
                callee_op: functor,
                spec_sort_sym: spec_sort,
                carrier_sym,
            });
            return;
        }
        // WI-20260925-PRVA2 (c) — carriers no provision binds TOGETHER are said so: the
        // per-carrier sentence named whichever carrier was read last, and "`String` provides
        // no `Conv`" is false of a provision's second binding (and of a sort that does provide
        // `Conv`, at other bindings).
        Some(GuardRefusal::NoProvision(bindings)) => {
            errors.push(TypeError::NoProvisionAtCarriers {
                span: Some(occ.span.span),
                callee_op: functor,
                spec_sort_sym: spec_sort,
                bindings: bindings.into_vec(),
                body: CallBody::Rule,
                declares: false,
            });
            return;
        }
        None => {}
    }
    // Statically missing → `MissingRequiresForSpecOp` (WI-325), the same diagnostic
    // the op-body pass raises; the spec's type-param short names drive the
    // `requires {Spec}[{T = …}]` suggestion.
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let abstract_params: SmallVec<[Symbol; 2]> = kb
        .type_params_of_sort(spec_sort)
        .iter()
        .filter_map(|short| kb.try_resolve_symbol(&format!("{spec_qn}.{short}")))
        .collect();
    errors.push(TypeError::MissingRequiresForSpecOp {
        span: Some(occ.span.span),
        spec_op_sym: functor,
        spec_sort_sym: spec_sort,
        abstract_params,
        site: RequiresSite::Clause,
    });
}

/// The sort with abstract values a call of a `spec` operation is at, where it provides no `spec`
/// (WI-20261129-AAGB8): every carrier argument typed at that one sort, which is not `spec` itself
/// (a call of `Sp`'s own operation on an `Sp` reads the instance) and has no provision of it.
/// `None` for a carrier of an open type, of two sorts, or of one that provides the spec.
///
/// The carrier decision ([`known_call_carrier`]) reads such a sort as no carrier — its value
/// is an instance, and a call of the sort's own operations reads the instance — so a call at it
/// is never `DontFire` there. A spec the sort itself does not provide has no instance to read,
/// and `=` at it is the equality the program declares for the sort, or none.
fn unprovided_abstract_carrier(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    spec: Symbol,
) -> Option<Symbol> {
    let mut sorts = call_carrier_args(kb, functor, pos_args, named_args, kb.canonical_sort_sym(spec))
        .iter()
        .map(|a| a.inferred_type().and_then(|t| abstract_carrier_of(kb, &t)))
        .collect::<Option<Vec<Symbol>>>()?
        .into_iter();
    let carrier = sorts.next()?;
    (sorts.all(|s| s == carrier)
        && !same_sort_canonical(kb, carrier, spec)
        && !carrier_provides_spec(kb, carrier, kb.canonical_sort_sym(spec)))
    .then_some(carrier)
}

/// The spec a call of spec operation `functor` leaves at a carrier load does not know — an
/// argument at the spec's carrier with no type, or an abstract one ([`aligned_carrier_outcome`]'s
/// `Suspend`) — where the call owes an instance there. A callee the host implements serves every
/// carrier, one with no carrier parameter has its instance named by its bracket or its result,
/// and a defaulted member of a spec with no abstract member runs its default, as the rule-body
/// check reads them ([`check_one_spec_op_requirement`]): none is asked.
pub(super) fn spec_at_an_unknown_carrier(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<Symbol> {
    let (spec, defaulted) = match lookup_spec_op_dispatch(kb, functor) {
        Some(spec) => (spec, false),
        None => (defaulted_spec_op_parent(kb, functor)?, true),
    };
    let owed = !host_implements(kb, functor)
        && op_has_spec_carrier_param(kb, functor, spec)
        && (!defaulted || defaulted_member_owes_an_instance(kb, spec))
        && !equality_by_components(kb, functor, pos_args);
    (owed
        && matches!(
            spec_op_call_carrier_outcome(kb, functor, pos_args, named_args, spec).0,
            FindDictOutcome::Blocked
        ))
    .then_some(spec)
}

/// The CARRIER DECISION for one rule-body call to a spec operation — `Fire` (its carriers have
/// an instance), `Suspend` (a carrier is not known at load) or `DontFire` (the known carriers
/// can have none) — with what decided a `DontFire` ([`GuardRefusal`]): the carrier that
/// provides nothing, or the carriers no provision binds together (WI-20260925-PRVA2 (c)).
///
/// Read by [`check_one_spec_op_requirement`], which refuses the `DontFire` ones: a known
/// carrier no provision binds. The calls it leaves are the typer's to classify; the inference
/// weaves the ones the typer leaves to the clause ([`ClauseCondition`]).
fn spec_op_call_carrier_outcome(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    spec_sort: Symbol,
) -> (FindDictOutcome, Option<GuardRefusal>) {
    let aligned = aligned_call_args(kb, functor, pos_args, named_args);
    aligned_carrier_outcome(kb, functor, aligned.as_deref(), spec_sort)
}

/// A call's positional and named arguments folded into `functor`'s declared PARAMETER order,
/// so the carrier reader indexes them the way `simp_guard_holds_core` iterates parameters and
/// the static and runtime carrier decisions cannot disagree. A partial call (some parameter
/// unprovided) aligns to `None`; every arg then reads headless → `Suspend` (declined, never a
/// spurious error). Without this, a carrier supplied BY NAME (or a positional arg displaced by
/// an earlier named one) would be read at the wrong index — missing a real requirement, or
/// flagging the wrong argument's sort.
fn aligned_call_args(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<Vec<Rc<NodeOccurrence>>> {
    crate::kb::op_info::lookup_operation_info(kb, functor)
        .and_then(|rec| align_call_args_to_params(kb, &rec.params, pos_args, named_args))
}

/// WI-20261127-S4XD6 — a rule-body call of a spec operation whose carriers the carrier
/// decision admitted on their SORTS ([`aligned_carrier_outcome`]'s `Fire`), at carriers the
/// call fixes at APPLICATIONS of a sort (`Buf[T = Int64, N = Bool]`): the goal of the spec at
/// those types, for the provision search to answer once the read-only walk is done
/// ([`Self::refusal`]).
///
/// The sort is not the type. A provision at one application of `Buf` makes `Buf` a carrier of
/// the spec, and the value a rule-body goal is handed carries no type arguments when the call
/// runs (`buf(v: 1)`; `T` and `N` are no field's), so the dispatch there reads its sort alone
/// and takes the one row at `Buf` — `CB`'s, at `T = String`, run on an `Int64` buffer. Asked
/// at the call's types, as an operation body's call is (the open-goal resolution of
/// `check_apply_iter`), the search finds no row, and the call is refused where it is written.
///
/// Only where every parameter of the spec is fixed by an argument at a carrier parameter, and
/// one of them at an application: a bare sort's head is its whole type, and the carrier
/// decision already asked it. A self-representing spec's carrier is the receiver, no type
/// parameter, and is not asked here.
pub(super) struct CarrierApplication {
    /// What the provision search's "no row" means for the call.
    asks: CarrierAsks,
    span: Span,
    /// The file the call is written in, which its refusal renders at.
    source: crate::span::SourceId,
    functor: Symbol,
    /// The sort the refusal names, the head of the binding at the spec's carrier parameter
    /// where that is a sort, else of the first application.
    carrier: Symbol,
    goal: SortGoal,
    /// The fixed types of later arguments at a parameter an earlier one bound, each with the
    /// key it is at: where one fits neither way with the binding, the call's arguments
    /// disagree, which is the typer's mismatch, refused already ([`Self::refusal`]).
    also_at: SmallVec<[(Symbol, Value); 1]>,
}

/// What a [`CarrierApplication`]'s goal is asked for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CarrierAsks {
    /// A provision answering at the call's types: the call fixes its carriers at applications
    /// of a sort, which the carrier decision admitted on their sorts ([`CarrierApplication::of_call`]).
    ARowAtTheTypes,
    /// WI-20260929-05ZQE — an instance of the spec at a carrier a RESOLVER BUILTIN's call fixes
    /// ([`CarrierApplication::at_a_builtin`]).
    AnInstanceAtTheCarrier,
}

impl CarrierApplication {
    /// The application a call of `functor` with arguments `aligned` (in parameter order) fixes,
    /// or `None` where it fixes no application or leaves a parameter of `spec_sort` unfixed.
    fn of_call(
        kb: &KnowledgeBase,
        occ: &NodeOccurrence,
        functor: Symbol,
        aligned: &[Rc<NodeOccurrence>],
        spec_sort: Symbol,
    ) -> Option<Self> {
        Self::at_the_call(kb, occ, functor, aligned, spec_sort, CarrierAsks::ARowAtTheTypes)
    }

    /// WI-20260929-05ZQE — the goal a call of the resolver builtin `functor` fixes at every
    /// parameter of `spec_sort`, asked once the walk is done as an operation body's call is
    /// asked where it is typed: refused where no provider answers and the carrier is a tuple or
    /// an arrow, or a sort that provides the spec by no route ([`Self::refusal`]). The builtin
    /// computes the spec's host carriers, each an instance, so at such a carrier nothing
    /// answers it: `?x = true + false` and `?x <=> (1, 2) + (3, 4)` answered a residual goal,
    /// where the operation body's call is refused (MEASURED). A witness the resolution finds
    /// answers it — one at every type, `provides Additive[T = E]`, whose own `requires` the
    /// resolution holds it to. `None` where the call leaves a parameter open, which the builtin
    /// answers from the values when the goal runs.
    pub(super) fn at_a_builtin(
        kb: &KnowledgeBase,
        occ: &NodeOccurrence,
        functor: Symbol,
        aligned: &[Rc<NodeOccurrence>],
        spec_sort: Symbol,
    ) -> Option<Self> {
        Self::at_the_call(kb, occ, functor, aligned, spec_sort, CarrierAsks::AnInstanceAtTheCarrier)
    }

    fn at_the_call(
        kb: &KnowledgeBase,
        occ: &NodeOccurrence,
        functor: Symbol,
        aligned: &[Rc<NodeOccurrence>],
        spec_sort: Symbol,
        asks: CarrierAsks,
    ) -> Option<Self> {
        let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
        if spec_self_represented_by(kb, &rec.params, spec_sort) {
            return None;
        }
        let type_params = kb.type_params_of_sort(spec_sort);
        let spec_qn = kb.qualified_name_of(spec_sort).to_string();
        let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        let mut applied: Option<Symbol> = None;
        let mut also_at: SmallVec<[(Symbol, Value); 1]> = SmallVec::new();
        for (i, (_, pty)) in rec.params.iter().enumerate() {
            let Some(param) = spec_carrier_param_of(kb, spec_sort, &type_params, false, pty) else {
                continue;
            };
            let key = spec_param_key(kb, &spec_qn, kb.local_name_of(param), param);
            // An argument whose type leaves a slot open (`mkb([])`'s element) takes what
            // another argument at the parameter says (kernel-language §5.4): the first fixed
            // one binds it.
            let Some(ty) = aligned
                .get(i)
                .and_then(|a| a.inferred_type())
                .filter(|t| type_is_fixed(kb, t))
            else {
                continue;
            };
            if bindings.iter().any(|(k, _)| *k == key) {
                also_at.push((key, ty));
                continue;
            }
            if let TypeHead::Parameterized { base } = type_head(kb, &ty) {
                applied.get_or_insert(base);
            }
            bindings.push((key, ty));
        }
        if bindings.len() != type_params.len() {
            return None;
        }
        let goal = SortGoal {
            spec_sort,
            bindings,
            carrier: None,
            left_open: SmallVec::new(),
        };
        let carrier = goal_carrier_binding(kb, &goal).and_then(|v| sort_functor_of_view(kb, v));
        // A row at the types is asked where the call fixes an application; an instance, at a
        // sort — or at a tuple or an arrow, which names none ([`Self::refusal`]).
        let carrier = match asks {
            CarrierAsks::ARowAtTheTypes => carrier.unwrap_or(applied?),
            CarrierAsks::AnInstanceAtTheCarrier => carrier.unwrap_or(spec_sort),
        };
        Some(CarrierApplication {
            asks,
            span: occ.span.span,
            source: occ.span.source,
            functor,
            carrier,
            goal,
            also_at,
        })
    }

    /// The refusal of the call where no provision answers its goal — the provider search's
    /// verdict, in an empty scope: a rule body holds no `requires`, and a requirement the
    /// clause declares of the spec was asked before this was built. The sentence is the one an
    /// operation body's call is refused with ([`unprovided_spec_at`]), naming the rows at the
    /// carrier's sort that answer at other bindings.
    ///
    /// Not where two of the call's arguments at one parameter disagree: that call is refused
    /// as a mismatch where it is typed, and asked here too it got a second diagnosis, at the
    /// type of whichever argument came first — `[r] = 7` (`List[T = Relation[…]]` beside
    /// `Int64` at `PartialEq.T`) was refused twice (MEASURED, `wi_2nxac`, `wi_4nekz`).
    ///
    /// Only a search with no row is refused. A tie at the call's types never reaches here:
    /// the typer's dispatch at those types refuses it where the call is typed, naming both
    /// providers (MEASURED: `W1` and `W2` both at `Buf[T = Int64, N = Bool]`).
    pub(super) fn refusal(&self, kb: &mut KnowledgeBase) -> Option<TypeError> {
        for (key, other) in &self.also_at {
            let Some((_, bound)) = self.goal.bindings.iter().find(|(k, _)| k == key) else {
                continue;
            };
            let agree = types_compatible(kb, &mut Substitution::new(), other, bound)
                || types_compatible(kb, &mut Substitution::new(), bound, other);
            if !agree {
                return None;
            }
        }
        let scope = ResolutionScope {
            available_requires: &[],
            sigma: None,
            pin: None,
            sub_goal_requires: &[],
        };
        let found = resolve(kb, &self.goal, &scope);
        if !matches!(
            found,
            ResolutionResult::NoMatch { .. } | ResolutionResult::Undecided { .. }
        ) {
            return None;
        }
        match self.asks {
            CarrierAsks::ARowAtTheTypes => {
                Some(unprovided_spec_at(kb, &self.goal, self.carrier, self.functor, Some(self.span)))
            }
            // The operation body's verdict on a builtin's call ([`unprovided_spec_at_carrier`]):
            // a tuple or an arrow no provision answers, a sort that is no instance of the spec by
            // any route, or one that is at other bindings where the search definitely finds no row
            // at these — the builtin computes host carriers only. A goal it cannot decide is left.
            CarrierAsks::AnInstanceAtTheCarrier => {
                let definitely_none = matches!(found, ResolutionResult::NoMatch { .. });
                unprovided_spec_at_former(kb, &self.goal, self.functor, Some(self.span)).or_else(|| {
                    (!same_sort_canonical(kb, self.carrier, self.goal.spec_sort)
                        && (definitely_none
                            || !carrier_is_an_instance(kb, self.carrier, self.goal.spec_sort)))
                    .then(|| unprovided_spec_at(kb, &self.goal, self.carrier, self.functor, Some(self.span)))
                })
            }
        }
    }
}

/// [`spec_op_call_carrier_outcome`] over arguments already in PARAMETER order — `None` for
/// a partial call, whose every argument then reads headless.
fn aligned_carrier_outcome(
    kb: &KnowledgeBase,
    functor: Symbol,
    aligned: Option<&[Rc<NodeOccurrence>]>,
    spec_sort: Symbol,
) -> (FindDictOutcome, Option<GuardRefusal>) {
    // Read each carrier parameter's argument sort head from the `inferred_type`
    // `type_rule_bodies` stamped (WI-603), like [`simp_fire_guard_holds`], and treat
    // two carrier shapes as headless (`None` → `Suspend`), never as a concrete sort
    // failing `sort_provides` (`Some(_)` → a spurious `DontFire`):
    //   * an ABSTRACT type-param (`?x : Eq.T`) — a legitimately-polymorphic rule
    //     that propagates its requirement (WI-292; `is_sort_param_symbol`);
    //   * an ABSTRACT SPEC sort (`s : Stream`, the spec's own interface with no
    //     concrete representation) — the runtime value is some concrete provider, so
    //     the real impl is resolved by eval's value-directed dispatch, not by the
    //     spec sort's own (unsatisfiable) provider set. This is the rule-body peer of
    //     the finiteness-cluster deferrals (WI-598/601/608/609) `check_apply_iter`
    //     takes before its `NoCandidates` arm; `sort_provides` sees a sort as NOT
    //     providing ITSELF, so without this a self-receiver call (`splitFirst(s)` on
    //     a `Stream`) reads as a spurious `DontFire` ([`carrier_is_abstract_spec`]).
    //
    // A WITNESS-PROVIDED carrier is KNOWN here, as it is to the run-time read. It was filed
    // as unknown (P7VP4's third review round) because the per-carrier question then walked
    // on to a multi-parameter provision's other carriers and refused them; the core asks the
    // provision there now (WI-20260925-PRVA2 (c)), and the filter had turned into a hidden
    // refusal: with `sort W provides Conv[A = Leaf, B = Int64]` beside `sort Meters provides
    // Conv[A = Meters, B = String]`, a rule-body `Conv.conv(leaf(), "s", ?r)` read `Leaf` as
    // unknown, `B = String` matched Meters' row, and the call LOADED — and answered `9`,
    // `W.conv` dispatched at `(Leaf, String)`.
    simp_guard_decision(kb, functor, spec_sort, |i| {
        aligned
            .and_then(|args| args.get(i))
            .and_then(|a| a.inferred_type())
            .and_then(|t| known_call_carrier(kb, &t))
    })
}

/// The carrier a call's argument of type `ty` stands at, for the carrier decision
/// ([`simp_guard_decision`]), or `None` where load does not know it — the two shapes
/// [`aligned_carrier_outcome`] names, an abstract type parameter and an abstract spec sort.
/// One reader for a rule body's call and an operation body's
/// ([`carriers_no_provision_binds`]), so the two cannot disagree on which carriers are known.
pub(super) fn known_call_carrier(kb: &KnowledgeBase, ty: &Value) -> Option<Symbol> {
    sort_functor_of_view(kb, ty)
        .filter(|s| !is_sort_param_symbol(kb, *s) && !carrier_is_abstract_spec(kb, *s))
}

/// WI-20260926-Y6ZCD — the carriers of an operation body's call to `functor` that no
/// provision of `spec_sort` binds together, asked as a rule body's call asks it
/// ([`check_one_spec_op_requirement`], WI-20260925-PRVA2 (c)). `arg_carriers[i]` is the
/// carrier of the argument at parameter `i` ([`known_call_carrier`]), `None` where load does
/// not know it.
///
/// The guard's refusal ([`simp_guard_decision`]) at the arguments' carriers: `NoProvision` for
/// carriers no provision binds where they stand, `Carrier` for one at the carrier parameter that
/// provides nothing (the goal's carrier's question, which its caller asks itself). Asked where the
/// dispatch found no candidate at the call's types — since WI-20261122-CXR5B BEFORE the carrier
/// at the spec's carrier parameter is asked ([`unprovided_spec_at_carrier`]), so a spec of two or
/// more type-vars is refused by what the call fixes whichever is declared first. Passed to the
/// run time instead, the call dispatched on that one carrier: `Conv.conv(leaf(v: 1), "s")` under
/// `W provides Conv[A = Leaf, B = Int64]` ran `W.conv` with a `String` in its `Int64` parameter.
pub(super) fn carriers_no_provision_binds(
    kb: &KnowledgeBase,
    functor: Symbol,
    spec_sort: Symbol,
    arg_carriers: &[Option<Symbol>],
) -> Option<GuardRefusal> {
    simp_guard_decision(kb, functor, spec_sort, |i| arg_carriers.get(i).copied().flatten()).1
}

/// WI-1043 — is `carrier` an instance of `spec_sort` through a WITNESS provision, i.e.
/// one that ANOTHER sort declares for it (`sort Rival provides Desc[T = Leaf]`, WI-450)?
///
/// [`sort_provides`] walks the CARRIER'S OWN out-edges, and a witness provision is not
/// one of them — it is filed under the witness. So the two answers differ exactly on
/// this shape, and a guard asking `sort_provides` alone reads a witness-supplied carrier
/// as having no instance.
///
/// ONE READER: the shared guard core's per-carrier question ([`simp_guard_decision`]) asks
/// [`carrier_provides_spec`] — own edges OR this — since WI-20260925-P7VP4, so the WI-300/1040
/// run-time read, the load check ([`spec_op_call_carrier_outcome`]) and BOTH `@[simp]` guards
/// (the typer's `simp_fire_guard_holds`, the resolver's `simp_requires_guard_holds`) FIRE for
/// a witness-supplied carrier: this ACCEPTS a dispatch, and a law rewrites at it. The core asks
/// it only of carriers at the spec's CARRIER parameter; a carrier elsewhere asks the provision
/// (WI-20260925-PRVA2 (c)). The load check no longer files such a carrier as unknown — see
/// [`aligned_carrier_outcome`].
///
/// A LOAD REFUSAL OF A LEGAL PROGRAM, MEASURED both before and after WI-1043's widening:
/// `sort Rival provides Desc[T = Leaf]` supplying a body-less `Desc.describe`, called as
/// `leaf().describe(?r)` from a rule body, was refused with "missing `requires Desc[T =
/// …]`" — while the SAME call in an operation body loads and answers the supplied `9`.
///
/// `witness_dispatch_carrier` is the ONE owner of "what counts as a witness, and for
/// which carrier", shared with [`provision_supplier`]; it answers `None` for a provider
/// that IS its own carrier, which is `sort_provides`' own case.
///
/// BINDING-BLIND, EXACTLY AS [`sort_provides`] IS. This asks whether SOME witness provision
/// of the spec names this carrier, not whether one does at the call's other type arguments
/// — so for a multi-parameter spec a provision at `Desc[T = Leaf, U = Int64]` answers for a
/// call whose `U` is `String`, when no CARRIER of the call stands at `U` (one that does is
/// asked the provision instead, WI-20260925-PRVA2 (c)). Through the guard core it FIRES the
/// guard, and the dictionary is then resolved at the call's own types (`fetch_dictionary`),
/// where a provision at other arguments answers nothing and the read is UNDECIDED rather
/// than wrong; a `@[simp]` law has no such second step, and rewrites. Closing it means giving
/// the check the call's σ, which the guard reads only as argument SORT HEADS today — the same
/// input WI-653's carrier-alignment machinery wants (see the WI-653 note in
/// [`check_one_spec_op_requirement`]).
pub(super) fn carrier_provided_by_witness(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier: Symbol,
) -> bool {
    let carrier_canon = kb.canonical_sort_sym(carrier);
    if let Some(carriers) = remembered_witness_carriers(kb, spec_sort) {
        // WI-20261010-ANK4X — the memo held to its definition, under the index's control.
        if agreement_on() {
            let walked = witness_carriers_of(kb, spec_sort);
            assert!(
                carriers.as_ref() == walked.as_slice(),
                "ANTHILL_PROVIDES_INDEX_AGREEMENT: the witness carriers remembered for \
                 `{}` are {:?}, and its provision rows give {:?}",
                kb.qualified_name_of(spec_sort),
                carriers,
                walked,
            );
        }
        return carriers.contains(&carrier_canon);
    }
    let carriers: Rc<[Symbol]> = witness_carriers_of(kb, spec_sort).into();
    let hit = carriers.contains(&carrier_canon);
    remember_witness_carriers(kb, spec_sort, carriers);
    hit
}

/// The canonical carriers `spec_sort`'s WITNESS provisions dispatch at — the one criterion,
/// `witness_dispatch_carrier`, over each of its rows. See [`ProvidesIndex`]'s
/// `witness_carriers`, which memoizes it.
fn witness_carriers_of(kb: &KnowledgeBase, spec_sort: Symbol) -> Vec<Symbol> {
    provides_rows_of_spec(kb, spec_sort)
        .filter_map(|row| witness_dispatch_carrier(kb, spec_sort, row.provider, &row.spec_view))
        .collect()
}

/// Is `spec` a `SortView` wrapper? [`is_sort_view_functor`] of its head, so the witness-gate
/// helper and the unwrapper cannot disagree on what counts as a view. Carrier-agnostic
/// (WI-662): one discriminant for a ground `Value::Term` spec and a denoted `Value::Entity`
/// spec carrier alike.
pub(super) fn view_is_sort_view(kb: &KnowledgeBase, spec: &impl TermView) -> bool {
    matches!(spec.head(kb), ViewHead::Functor { functor: f, .. } if is_sort_view_functor(kb, f))
}

/// The CARRIER ARGUMENTS of a call to one of `spec_canon`'s operations — the arguments
/// whose type decides the instance, by the guard's own rule ([`param_is_spec_carrier`] /
/// [`spec_self_represented_by`], WI-596's two shapes). Empty for a carrier-less op and for
/// a PARTIAL call, whose arguments cannot be aligned to the parameters that say which
/// ones carry.
///
/// Read by [`call_names_carrier`] (which of them statically names a sort) and by
/// [`collect_covered_calls`] (which of them IS the argument a dictionary was read from).
pub(super) fn call_carrier_args(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    spec_canon: Symbol,
) -> Vec<Rc<NodeOccurrence>> {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
        return Vec::new();
    };
    let Some(args) = align_call_args_to_params(kb, &rec.params, pos_args, named_args) else {
        return Vec::new();
    };
    aligned_carrier_args(kb, &rec.params, &args, spec_canon)
}

/// The arguments of a call of `functor`, a spec operation of `spec_canon`, that a guard at the
/// spec's carrier covers it by: those at the spec's CARRIER parameter where the spec has several
/// (`a` of `conv(a: A, b: B)` under `Conv`, whose carrier is `A`), so a guard `Conv[A = U, B =
/// U]` does not cover `conv(?x, ?u)` for its `?u` at `B`; every carrier argument
/// ([`call_carrier_args`]) where it has one parameter, no carrier parameter, or is received on
/// itself.
fn call_args_at_spec_carrier(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    spec_canon: Symbol,
) -> Vec<Rc<NodeOccurrence>> {
    let type_params = kb.type_params_of_sort(spec_canon);
    let key = (type_params.len() > 1)
        .then(|| spec_carrier_param_or_sole(kb, spec_canon))
        .flatten()
        .map(|k| kb.local_name_of(k).to_owned());
    let Some(key) = key else {
        return call_carrier_args(kb, functor, pos_args, named_args, spec_canon);
    };
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
        return Vec::new();
    };
    // A spec its operations receive on (`head(s: Stream)`) is carried by the receiver itself.
    let self_representing = spec_self_represented_by(kb, &rec.params, spec_canon);
    if self_representing {
        return call_carrier_args(kb, functor, pos_args, named_args, spec_canon);
    }
    let Some(args) = align_call_args_to_params(kb, &rec.params, pos_args, named_args) else {
        return Vec::new();
    };
    rec.params
        .iter()
        .zip(&args)
        .filter(|((_, pty), _)| {
            spec_carrier_param_of(kb, spec_canon, &type_params, self_representing, pty)
                .is_some_and(|p| kb.local_name_of(p) == key)
        })
        .map(|(_, arg)| Rc::clone(arg))
        .collect()
}

/// [`call_carrier_args`] over arguments already in the order of `params`.
fn aligned_carrier_args(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    args: &[Rc<NodeOccurrence>],
    spec_canon: Symbol,
) -> Vec<Rc<NodeOccurrence>> {
    let type_params = kb.type_params_of_sort(spec_canon);
    let self_representing = spec_self_represented_by(kb, params, spec_canon);
    params
        .iter()
        .zip(args)
        .filter(|((_n, pty), _)| {
            param_is_spec_carrier(kb, spec_canon, &type_params, self_representing, pty)
        })
        .map(|(_, arg)| Rc::clone(arg))
        .collect()
}

/// WI-1040 — every call in `body_nodes` this spec's dictionary COVERS and CAN be
/// threaded into. Whole-body DFS, so a nested call is reached too.
///
/// THREE GATES, and each was measured before it was written.
///
/// * **A reader must exist for a woven goal.** [`weave_calls`] produces an
///   `Expr::ApplyWithin`, whose `TermView` head is `Opaque` — so at GOAL position it
///   is invisible to builtin dispatch (`get_builtin_view` keys on a `Functor` head),
///   to the discrim query, and to the WI-938 functional-relation hook unless that
///   hook recognizes the callee. `functional_relation_arity(..).is_some()` is exactly
///   that recognition: a rule-less BODIED operation. Without this gate,
///   `require[PartialEq[T]], eq(?x, ?y)` — the ordinary typeclass shape, where `eq`
///   is body-less AND builtin-tagged — went from ONE solution to ZERO, a clause that
///   worked before the weave silently failing after it.
///
///   **WI-20260909-NAR1X ADDED A SECOND READER TEST BESIDE IT, AND THE SENTENCE THIS
///   NOTE USED TO CARRY IS NO LONGER TRUE OF EVERY BODY-LESS OP** — kept corrected
///   rather than deleted, because the reasoning is what a reader needs. It said: "a
///   **body-less** spec op (the typeclass norm) and a **builtin-backed** one are
///   deliberately NOT woven … threading a dictionary into them needs a reader that
///   does not exist yet". WI-1057 BUILT that reader —
///   [`KnowledgeBase::body_less_relation_arity`], read through
///   `dispatched_relation_arity`'s woven-head arm in `step_init` — so the gate now
///   asks BOTH predicates, and a body-less callee is admitted where that one answers.
///
///   The **builtin-backed** half is untouched and stays refused, by the reader test
///   itself: `body_less_relation_arity` bails on `builtins.get(&f).is_some()`, so
///   `eq` never reaches the carrier test below and WI-1040's measured regression
///   cannot come back (`nar1x_carrier_less_spec_op_test::a_builtin_backed_spec_op_is_
///   still_not_woven`).
///
/// * **A CARRIER-BEARING callee is covered only AT THE DICTIONARY'S OWN
///   CARRIER** — where one of its carrier arguments IS one of `at`, the arguments the
///   dictionary was read from (the witness's carrier arguments, or the anchored head
///   variable). A carrier-LESS one (`Zeroable.zero()`, WI-20260909-NAR1X) is covered
///   wherever the spec's dictionary is: it has no operand for the value route to read,
///   so the clause's dictionary is not a better answer there, it is the only one.
///
///   NAR1X drew the line at carrier-less, and said so as a choice rather than a
///   finding: a carrier-bearing call's own operand already decided it, and weaving it
///   changed no row. WI-20260911-5G28A S2 made the choice live. A citation now HANDS a
///   clause the dictionary its caller chose (`ruleDesc` selects `Descending` for
///   `WeakOrd[T = Int64]`), which the operand cannot name — so the call at that
///   carrier must dispatch through it, or the caller's choice reaches the read and
///   stops there (`wi_5g28a_rule_dictionary_test`'s Ord and Rank rows).
///
///   AT ITS CARRIER, NOT EVERYWHERE, because the weave is otherwise CARRIER-BLIND and a
///   carrier-bearing call has a correct route of its own. MEASURED with the carrier
///   test absent: `rule two(?x, ?y, ?r1, ?r2) :- ?d = require[Desc[T]],
///   Desc.describe(?x, ?r1), Desc.describe(?y, ?r2)` answered `7, 7` for `(thing(),
///   gadget())` — the witness's `Thing` dictionary threaded into `gadget()`'s call —
///   where value dispatch answers `7, 9`; and two bracket-chosen `require`s
///   (`wi_hrfr5…::a_typed_head_carrier_is_readable_too`) were REFUSED, each call
///   covered by both. A call at another argument keeps the value route it had.
///
///   ARGUMENT IDENTITY is what "at its carrier" can mean at load: a rule body's
///   variables are untyped, so a call sharing the witness's carrier VARIABLE is the
///   one call known to be at the dictionary's type. A PROJECTED anchor (`p.E`) names no
///   argument at all, so it covers no carrier-bearing call.
///
///   A BODIED (defaulted) callee is held to the same direction: uncovered, it runs the
///   member its carrier's value supplies, and the default only where the carrier supplies
///   none, as a body-less call dispatches on its value. MEASURED carrier-blind, the same
///   `two` with a defaulted `describe` answered `7, 7` (`wi_gp8jc_defaulted_weave_test`).
///
/// * **A carrier-less call only where the typer did not already pin** (channel doc §5).
///   Where `check_apply_iter` resolved it at compile stage the dispatch is decided and
///   installed; weaving it would put a run-time dictionary read in front of a solved case
///   — and the resolver honours the pin (`classified_apply_target`), so the two would also
///   disagree about which decision wins.
///
///   A CARRIER-BEARING call at the dictionary's carrier is woven whatever the typer pinned:
///   the clause's requirement supplies a call at its type parameter however the parameter
///   reached its argument (060.1 §1), and a dictionary the citation passes decides over the
///   value's own type (§8.9). The typer pins at the type the clause's typing gives the
///   argument, which a fact can make concrete: `srcPair(?a, ?b)` over `fact srcPair(m(n:
///   1), m(n: 5))` types `?a: A` at `Money`, and the pin there is `Money`'s own `compare`.
///   MEASURED on the tree before (WI-20261105-C6GK8): `cmpS[A = Money, WeakOrd =
///   DescMoney]()` over `rule cmpS[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A], srcPair(?a, ?b),
///   WeakOrd.compare(?a, ?b, ?c)` answered `Money`'s `-4`, where the passed `DescMoney`
///   answers `4`; over `Int64` it answered `4` only because `Int64.compare`, a host member,
///   was not pinned. The woven call's dictionary target replaces the pin where the resolver
///   reduces it (`reduce_op_value`'s `ApplyWithin` arm), so the two do not disagree.
/// WI-20261216-N0XG2 — does a body-less `functor` of the spec perform nothing at `instance`,
/// the requirement covering its call? Its declared row is read as an operation body under the
/// same `requires` types the call: each member is one of the spec's own effect parameters
/// ([`KnowledgeBase::body_less_relation_arity`] admits no other), at the binding `instance`
/// writes for it, and the call's row is empty where every such binding is `{}`. So
/// `MapReadable.size(?x, ?n)` — `effects E` — under the condition `MapReadable[M = M, K =
/// String, V = Int64, E = {}]` is woven as a call with no row is, and dispatches through the
/// condition's dictionary.
///
/// Unwoven, the SLD bridge ran it on the spec operation with nothing supplied and built its
/// frame from the argument values: `size(m: M)` fixes no `K`, so `MapReadable`'s `Eq[T = K]`
/// was an ABSENCE (the census in N0XG2), and the call reached `Map.size` by the value's sort.
///
/// Where a written condition covers the call, and only there: an inferred demand
/// ([`inferred_demand`]) is a dictionary the clause is handed for a value at the abstract sort,
/// which an operation body never infers — a parameter at `Stream` dispatches through the
/// instance its value is (proposal 073 §2), and woven onto the clause's dictionary
/// `wi_cbrd2_stream_pairing_test::a_receiver_at_the_abstract_sort_keeps_its_instance` answered
/// nothing (H6323, [`KnowledgeBase::body_less_weavable_arity`]). A row member that is no
/// parameter of the spec, or that `instance` binds to anything but `{}`, keeps the call
/// unwoven.
fn row_is_empty_at_requirement(kb: &KnowledgeBase, functor: Symbol, instance: TermId) -> bool {
    if kb.body_less_relation_arity(functor).is_none() {
        return false;
    }
    let Some(sig) = kb.op_record(functor).and_then(|r| r.signature.as_ref()) else {
        return false;
    };
    let instance = Value::term(instance);
    let Some(base) = sort_functor_of_view(kb, &instance) else {
        return false;
    };
    let base_qn = kb.qualified_name_of(base);
    sig.effects.iter().all(|member| {
        let Some(param) = ref_or_nullary_name_view(kb, member) else {
            return false;
        };
        let Some(short) = kb.qualified_name_of(param).strip_prefix(base_qn).and_then(|rest| rest.strip_prefix('.')) else {
            return false;
        };
        instance.named_keys(kb).into_iter().any(|key| {
            kb.local_name_of(key) == short
                && named_child_value(kb, &instance, key).is_some_and(|value| is_empty_row(kb, &value))
        })
    })
}

pub(super) fn collect_covered_calls(
    kb: &KnowledgeBase,
    body_nodes: &[Rc<NodeOccurrence>],
    spec_canon: Symbol,
    at: &[Rc<NodeOccurrence>],
    // The requirement's instance, in the clause's frame: what the call's row is read at
    // ([`row_is_empty_at_requirement`]).
    instance: TermId,
) -> Vec<Rc<NodeOccurrence>> {
    let mut out: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = body_nodes.iter().cloned().collect();
    while let Some(cand) = stack.pop() {
        let Some(expr) = cand.as_expr() else { continue };
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
        let Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } = expr
        else {
            continue;
        };
        if spec_op_parent_sort(kb, *functor).is_none_or(|p| kb.canonical_sort_sym(p) != spec_canon)
        {
            continue;
        }
        // A reader must exist for the woven goal: a rule-less BODIED op
        // (`functional_relation_arity`), or a BODY-LESS spec op
        // (`body_less_weavable_arity`, WI-1057's woven-head arm in `step_init`). A
        // builtin-tagged op answers neither — `body_less_relation_arity` bails on
        // `self.builtins.get(&f).is_some()` — which is what keeps WI-1040's measured
        // regression out: `require[PartialEq[T]], eq(?x, ?y)` went from ONE solution to
        // ZERO when `eq` was woven, an `Expr::ApplyWithin` at goal position being
        // `ViewHead::Opaque` to builtin dispatch. Driven by
        // `nar1x_carrier_less_spec_op_test`.
        //
        // BODIED, read off the body and not off `functional_relation_arity` alone: since
        // the ACG10 review that view also admits a HOST-MAPPED op (`String.length("abc",
        // ?n)`), and a host-mapped op whose parent is a parametric sort (`Map.size`) would
        // then read as bodied here and skip the carrier check below — woven with the
        // clause's dictionary at a call on another carrier, the regression
        // `wi_5g28a_rule_dictionary_test::a_call_at_another_carrier_keeps_its_own_dispatch`
        // guards for a body-less op. The goal-position view widened; the weaving
        // population did not, and weaving a host op is unmeasured.
        let bodied =
            kb.op_body_node(*functor).is_some() && kb.functional_relation_arity(*functor).is_some();
        if !bodied
            && kb.body_less_weavable_arity(*functor).is_none()
            && !row_is_empty_at_requirement(kb, *functor, instance)
        {
            continue;
        }
        // …and a CARRIER-BEARING call only AT THE DICTIONARY'S CARRIER — one of its
        // carrier arguments is one `at` names. See this function's doc for why. Driven by
        // `wi_5g28a_rule_dictionary_test::a_call_at_another_carrier_keeps_its_own_dispatch`
        // (`7, 7` without it), `wi_hrfr5…::a_typed_head_carrier_is_readable_too` (refused
        // without it) and, for a defaulted callee, `wi_gp8jc_defaulted_weave_test`.
        let carrier_bearing = op_has_spec_carrier_param(kb, *functor, spec_canon);
        if carrier_bearing
            && !call_args_at_spec_carrier(kb, *functor, pos_args, named_args, spec_canon)
                .iter()
                .any(|arg| at.iter().any(|a| views_structurally_equal(kb, arg, a)))
        {
            continue;
        }
        // WI-1037 — the NARROW read (`PinNow` alone), deliberately, now that
        // `apply_dispatch` can tell the two apart. A `ConcreteApplyWithin` site is
        // ALSO one the typer decided, so §5's sentence above ("only where the typer
        // did not already pin") would exclude it too. It is admitted here anyway:
        // MEASURED, 14 occurrences in the corpus reach this filter as `NeedsDict`
        // (`test.wi1045.Desc.tag`) and they are woven, which is the behaviour
        // `wi1045_one_dictionary_representation_test` pins.
        //
        // THE PRECEDENCE THAT MAKES THAT SAFE IS WRITTEN AT THE OTHER SITE, not here,
        // and it is not the ordering of `reduce_op_value`'s arms: that function's
        // `Expr::ApplyWithin` arm RECURSES on a rebuilt `Expr::Apply`, and
        // `rebuilt_expr` carries the CallClass, so the woven node reaches the
        // `Expr::Apply` decode carrying whatever the spec-op site said. The arm
        // therefore RE-STAMPS the rebuilt node `PinNow(dictionary target)` — see the
        // comment there. Without that, admitting a `NeedsDict` site here would let a
        // static pin override the member the caller's dictionary selected.
        //
        // Narrowing this to `apply_dispatch() != Unclassified` remains a live choice
        // about which route OWNS these calls; it belongs to whoever revisits WI-1040's
        // weaving population, and that test is what would move.
        //
        // A carrier-bearing call reaching here is at the dictionary's carrier, and is woven
        // pinned or not (this function's doc): FAILS with the pin skipping it here too,
        // `wi_c6gk8_known_type_call_test::a_guard_decides_a_call_the_typer_pins_at_the_values_
        // type` and `wi_j9ssg_rule_citation_bracket_test::a_bracket_on_a_paren_less_reference_
        // is_refused`. Except a call that writes its own bracket: what it selects is the
        // author's choice at the call, which outranks a deferral to the clause's dictionary
        // (kernel-language §8.7). Woven, `WeakOrd.compare[WeakOrd = DescMoney](?a, ?b)` read
        // the guard's dictionary instead (MEASURED: `Money`'s -4 for `DescMoney`'s 4).
        if cand.classified_apply_target().is_some()
            && (!carrier_bearing || call_type_args_of(&cand).is_some())
        {
            continue;
        }
        if out.iter().any(|c| Rc::ptr_eq(c, &cand)) {
            continue;
        }
        out.push(Rc::clone(&cand));
    }
    out
}

/// WI-20260911-5G28A S2 — the `out` argument of a REQUIREMENT READ, or `None` for any other
/// body node. A read is the goal `?d = require[X]` becomes once the typing sweep has
/// rewritten it — `find_dictionary(spec, op, args…, out: ?d)`, positional spec and witness,
/// and the dictionary variable under the `out` label.
///
/// THE ONE PREDICATE both ends of a citation's implicit arguments read, and POSITION is the
/// identity between them: the typer's edge check ([`citation_requirement_routes`]) routes a
/// clause's reads in body order, and the resolver finds the same reads, in the same order,
/// in the clause it has just opened, to bind each `out` to the dictionary routed for it.
/// Matched by LOCAL NAME for `out`, as [`REQUIREMENT_OUT_LABEL`]'s other readers match it.
pub(crate) fn requirement_read_out<'a>(
    kb: &KnowledgeBase,
    find_dictionary: Symbol,
    node: &'a Rc<NodeOccurrence>,
) -> Option<&'a Rc<NodeOccurrence>> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = node.as_expr()
    else {
        return None;
    };
    if *functor != find_dictionary || pos_args.len() < 2 {
        return None;
    }
    named_args
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_OUT_LABEL)
        .map(|(_, out)| out)
}

/// WI-20260911-5G28A S3 — the SPEC each requirement read of `relation`'s clauses reads, in
/// the flat layout [`requirement_read_counts`] indexes (clause after clause, read after
/// read — [`clause_requirement_reads`]): the head of a read's written instance, or `None`
/// where it has none a reader can name.
///
/// What `apply_domain` asks to decide which of a provider's reads its dictionary is FOR —
/// the same enumeration, so the positions it fills are the positions the resolver binds.
pub(crate) fn requirement_read_specs(kb: &KnowledgeBase, relation: Symbol) -> Vec<Option<Symbol>> {
    let Some(fd) = find_dictionary_symbol(kb) else {
        return Vec::new();
    };
    let qn = kb.qualified_name_of(relation).to_string();
    let mut out: Vec<Option<Symbol>> = Vec::new();
    for rid in kb.rule_ids_by_qn(&qn) {
        for read in clause_requirement_reads(kb, fd, kb.rule_body_nodes(rid)) {
            out.push(match read.as_expr() {
                Some(Expr::Apply { pos_args, .. }) => {
                    sort_functor_of_view(kb, &Value::Node(pos_args[0].clone()))
                }
                _ => None,
            });
        }
    }
    out
}

/// The `find_dictionary` symbol [`requirement_read_out`] keys on, or `None` in a KB that
/// never registered it — where no clause can hold a read.
pub(crate) fn find_dictionary_symbol(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol(crate::parse::desugar_target::qualified(
        crate::parse::desugar_target::FIND_DICTIONARY,
    ))
}

/// WI-20260911-5G28A S2 — how many requirement reads ([`clause_requirement_reads`]) each
/// clause of `relation` holds, in the order the relation's clauses are enumerated
/// (`rule_ids_by_qn`). The FLAT layout of a citation's implicit arguments is clause after
/// clause, parameter after parameter; this is what turns a clause's `RuleId` into its offset
/// in that layout.
pub(crate) fn requirement_read_counts(
    kb: &KnowledgeBase,
    relation: Symbol,
) -> Vec<(RuleId, usize)> {
    let Some(fd) = find_dictionary_symbol(kb) else {
        return Vec::new();
    };
    let qn = kb.qualified_name_of(relation).to_string();
    kb.rule_ids_by_qn(&qn)
        .into_iter()
        .map(|rid| {
            let params = clause_requirement_reads(kb, fd, kb.rule_body_nodes(rid)).len();
            (rid, params)
        })
        .collect()
}
