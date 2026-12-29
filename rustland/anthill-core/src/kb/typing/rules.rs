//! Rule type checking: rule bodies, typed-head domain goals, and higher-order pattern
//! fragments.

use super::*;

// ── HO pattern fragment checking ───────────────────────────────

/// The instances a rule's head introducer's guards declare, as its body's typing names
/// them, with the variables its columns at a type parameter are typed by
/// ([`held_spec_views`]). A guard's instance is
/// stored over the clause's de Bruijn indices; the body is typed over the variables its
/// head's bounds open to — `var_types` of a column bounded by `A` is the variable `A` opens
/// to — so the instance is opened at the same ones. A parameter no column's type is still
/// a variable of is opened at the clause's own, which nothing in the body names.
fn rule_held_specs(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    var_types: &HashMap<u32, Value>,
) -> (Vec<Value>, Vec<VarId>) {

    let requirements = kb.rule_provider_requirements(rid).to_vec();
    if requirements.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut opened: HashMap<u32, VarId> = HashMap::new();
    let mut type_vars: Vec<VarId> = Vec::new();
    for (column, bound) in kb.rule_type_bounds(rid).to_vec() {
        let (ViewHead::Var(Var::DeBruijn(t)), Some(ty)) = (bound.head(kb), var_types.get(&column))
        else {
            continue;
        };
        if let ViewHead::Var(Var::Global(g)) = ty.head(kb) {
            opened.entry(t).or_insert(g);
            type_vars.push(g);
        }
    }
    let frame: Vec<VarId> = kb
        .rule_globals(rid)
        .iter()
        .rev()
        .enumerate()
        .map(|(i, &own)| opened.get(&(i as u32)).copied().unwrap_or(own))
        .collect();
    let held = requirements
        .iter()
        .map(|r| Value::term(kb.term_from_debruijn(r.instance, &frame)))
        .collect();
    (held, type_vars)
}

/// The environment a body of rule `rid` is typed in by the dispatch walk, and its function values
/// are made in ([`goals_with_settled_values`]): its variables at `var_types`, the scope it was
/// written in, the requirements it holds.
fn rule_body_env(kb: &mut KnowledgeBase, rid: RuleId, var_types: &Rc<HashMap<u32, Value>>) -> TypingEnv {
    let mut env = TypingEnv::empty();
    env.set_debruijn_types(var_types.clone());
    // WI-977: the scope this rule was WRITTEN in, for the `internal`
    // visibility check a dot projection runs and for the scope its refusal
    // names. Deliberately NOT `set_enclosing_sort` — that installs a
    // requirement frame this body must not acquire (see above); this field
    // is read by `referencing_scope` alone.
    env.set_rule_scope(kb.rule_domain(rid));
    let (held, type_vars) = rule_held_specs(kb, rid, var_types);
    env.set_rule_held_specs(held, type_vars);
    env.set_rule_reads_woven(!kb.is_directional_equation(rid));
    // WI-557 / WI-602: mark this as rule-body context so `check_apply_iter`
    // treats the WI-539 value-precondition `requires`-check as refutation-
    // aware — a rule body is SLD/relational with no call-site Γ, so a
    // precondition over a SYMBOLIC rule-body var legitimately FLOATS and is
    // skipped (it would otherwise raise a spurious, swallowed
    // `UnsatisfiedPrecondition` that also leaves the dot undispatched); a
    // GROUND-REFUTED one is still a definite violation and surfaces (the
    // `UnsatisfiedPrecondition` arm of `dispatch_calls_in_occ`).
    env.mark_rule_body_dispatch();
    env
}

/// Validate that rules conform to the hereditary Harrop pattern fragment.
/// This ensures higher-order unification remains decidable.
pub(super) fn check_pattern_fragment(
    kb: &KnowledgeBase,
    sort_name: Symbol,
    errors: &mut Vec<TypeError>,
) {
    let ho_apply_sym = match kb.try_resolve_symbol(dt::qualified(dt::HO_APPLY)) {
        Some(s) => s,
        None => return,
    };

    for rid in kb.by_domain(sort_name) {
        check_rule_pattern_fragment(kb, rid, ho_apply_sym, errors);
    }
}

/// [`check_pattern_fragment`] for ONE clause — a fact is no rule and is left alone.
/// Split out so a rule a LATER load writes into an earlier load's sort is checked
/// without re-walking that sort (`sorts::check_late_clauses`).
pub(super) fn check_rule_pattern_fragment(
    kb: &KnowledgeBase,
    rid: RuleId,
    ho_apply_sym: Symbol,
    errors: &mut Vec<TypeError>,
) {
    if kb.is_fact(rid) {
        return;
    } // skip facts — only check rules

    // Head stays a hash-consed term (it is searched in the discrim tree),
    // so the head checks remain term-based.
    let head = kb.rule_head(rid);

    // WI-20260902-CZJ2N: a NULLARY head is stored bare. Without the `Ref`/`Ident`
    // arm every 0-ary-headed rule (`rule flag :- …`, and now its parenthesised
    // twin, which is the same term) was skipped entirely — head rule 1 AND the
    // per-goal `check_ho_apply_pattern_occ` body walk — so a load-time refusal
    // silently stopped running on a whole class of rules.
    let head_sym = match kb.get_term(head) {
        Term::Fn { functor, .. } => *functor,
        Term::Ref(s) | Term::Ident(s) => *s,
        _ => return,
    };
    // WI-458: the rule's OWN head span, keyed by RuleId. Deliberately no
    // `term_span(head)` fallback: the loader records a `term_spans` entry only
    // for op-body subterms and FACT heads, never for a rule head — so a hit
    // there could only be another construct that happened to intern the same
    // head TermId, i.e. exactly the cross-file span this WI removes. `None`
    // (no location) beats a confidently wrong file:line.
    let span = kb.rule_head_span(rid).map(|s| s.span);

    // Rule 1: head must not contain ho_apply (no predicate variables in head). A rule that the
    // load makes for a sort's domain has a constructor of the sort in its head, and
    // `reflect.Expr` declares one of that name: a value there, and no predicate variable.
    if term_contains_functor(kb, head, ho_apply_sym) && !kb.is_made_domain_case_relation(head_sym) {
        errors.push(TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::rule(head_sym, RuleField::Head),
            expected: "no predicate variables in rule head".to_string(),
            actual: "ho_apply in head position".to_string(),
        });
    }

    // Check body goals for pattern fragment violations — WI-246: walk the
    // OCCURRENCE body (`rule_body_nodes`), not the term body. `ho_apply` is
    // not a recognized reflect materialize key, so it stays faithful
    // (`Expr::Apply { functor: ho_apply, … }`) in the occurrence form.
    for goal in kb.rule_body_nodes(rid) {
        check_ho_apply_pattern_occ(kb, goal, ho_apply_sym, head_sym, span, errors);
    }
}

/// Check an occurrence (rule-body goal) for ho_apply pattern fragment
/// violations — WI-246: the occurrence-walking twin of the former
/// `check_ho_apply_pattern` term-walker. `ho_apply` materializes faithfully to
/// `Expr::Apply { functor: ho_apply, … }` (not a recognized reflect key), so
/// the structural checks carry over: the functor-bearing forms
/// (`Apply`/`Constructor`/`Instantiation`) mirror the term-walker's `Term::Fn`,
/// and `Expr::Var(DeBruijn)` mirrors `Term::Var(DeBruijn)` in the stored body.
pub(super) fn check_ho_apply_pattern_occ(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    ho_apply_sym: Symbol,
    rule_sym: Symbol,
    span: Option<Span>,
    errors: &mut Vec<TypeError>,
) {
    let Some(expr) = occ.as_expr() else {
        // WI-323: a Pattern-kind occurrence (Lambda.param / LambdaWithin.param /
        // Let.pattern / MatchBranch.pattern lifted to Pattern-kind by WI-319)
        // can carry an Expr child in a nested type-annotation slot. Descend so
        // an `ho_apply` smuggled inside a Pattern.type_ann Expr child still gets
        // the rules-1/2/3/3b pattern-fragment check instead of evading it via
        // the `as_expr()` early-return. Mirror of `collect_occurrence_global_vars`'s
        // Pattern arm — recurse via `for_each_pattern_child`.
        if occ.as_pattern().is_some() {
            for_each_pattern_child(occ, |c| {
                check_ho_apply_pattern_occ(kb, c, ho_apply_sym, rule_sym, span, errors);
            });
        }
        return;
    };

    // The ho_apply-specific fragment rules apply to the functor-bearing forms
    // (Apply/Constructor/Instantiation) — the occurrence analogue of `Term::Fn`.
    // `ho_apply` materializes to `Expr::Apply`, but match all three for parity
    // with the term-walker's functor check.
    let ho_pos_args = expr_call_parts(expr)
        .filter(|(f, _, _)| *f == ho_apply_sym)
        .map(|(_, pos_args, _)| pos_args);

    if let Some(pos_args) = ho_pos_args {
        if !pos_args.is_empty() {
            // This is an ho_apply — check pattern fragment rules.

            // Rule 2: first arg (predicate) must be a variable. If it's instead a
            // nested ho_apply (predicate applied to predicate), flag it.
            let pred = &pos_args[0];
            if !matches!(pred.as_expr(), Some(Expr::Var(_))) {
                if let Some(Expr::Apply {
                    functor: inner_f, ..
                }) = pred.as_expr()
                {
                    if *inner_f == ho_apply_sym {
                        errors.push(TypeError::Other {
                            site: TypeError::here(),
                            span,
                            context: TypeErrorContext::rule(rule_sym, RuleField::Body),
                            expected: "variable as predicate in ho_apply".to_string(),
                            actual: "nested ho_apply (predicate applied to predicate)".to_string(),
                        });
                    }
                }
            }

            // Rule 3: remaining args must be distinct (no duplicate variables).
            let mut seen_vars: Vec<u32> = Vec::new();
            for arg in &pos_args[1..] {
                if let Some(Expr::Var(Var::DeBruijn(idx))) = arg.as_expr() {
                    if seen_vars.contains(idx) {
                        errors.push(TypeError::Other {
                            site: TypeError::here(),
                            span,
                            context: TypeErrorContext::rule(rule_sym, RuleField::Body),
                            expected: "distinct variables in ho_apply args".to_string(),
                            actual: format!("duplicate variable ?{} in predicate application", idx),
                        });
                    }
                    seen_vars.push(*idx);
                }

                // Rule 3b: args must not contain ho_apply (no predicate variable as argument).
                if occurrence_contains_functor(arg, ho_apply_sym) {
                    errors.push(TypeError::Other {
                        site: TypeError::here(),
                        span,
                        context: TypeErrorContext::rule(rule_sym, RuleField::Body),
                        expected: "first-order args in ho_apply".to_string(),
                        actual: "predicate variable as argument to predicate".to_string(),
                    });
                }
            }
        }
    }

    // Recurse into ALL sub-occurrences. The term-walker recursed every
    // `Term::Fn` child, and reflect-encoded if/match/let/lambda/list/… are
    // `Term::Fn` in term-land, so an `ho_apply` nested in a control-flow or
    // container form must still be checked.
    for_each_child(expr, |c| {
        check_ho_apply_pattern_occ(kb, c, ho_apply_sym, rule_sym, span, errors);
    });
}

/// Check if an occurrence (or any sub-occurrence) contains the given functor.
/// Occurrence-walking twin of [`term_contains_functor`] for the rule-body
/// pattern-fragment check; `Apply`/`Constructor`/`Instantiation` carry the
/// functor (mirroring `Term::Fn`).
pub(super) fn occurrence_contains_functor(occ: &Rc<NodeOccurrence>, target: Symbol) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(o) = stack.pop() {
        if let Some(expr) = o.as_expr() {
            if expr_call_parts(expr).is_some_and(|(f, _, _)| f == target) {
                return true;
            }
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        } else if o.as_pattern().is_some() {
            // WI-323: descend into Pattern children so a target functor nested
            // in a Pattern.type_ann Expr leaf is found. Without this the rules-1/3b
            // head-vs-body co-occurrence test (`check_pattern_fragment`) would
            // miss a functor smuggled inside a Pattern-kind occurrence. Mirror of
            // `collect_occurrence_global_vars`'s Pattern arm.
            //
            // `o`, NOT `occ`: `occ` is this function's ROOT parameter, still in
            // scope, so passing it compiles and then walks the wrong node. That
            // was a live defect — from an Expr root (the production shape: this
            // runs over a rule BODY) `for_each_pattern_child` took its
            // non-Pattern early return and pushed NOTHING, silently disabling the
            // descent this arm exists for; from a Pattern root with a nested
            // Pattern child it re-pushed the root's children forever. Pinned by
            // `witness_a_expr_root_finds_functor_in_pattern_annotation` and
            // `witness_b_nested_pattern_terminates` — the pre-existing test above
            // could not catch it, because it passes the pattern ITSELF as root,
            // where `o` and `occ` are the same node.
            for_each_pattern_child(&o, |c| stack.push(Rc::clone(c)));
        }
    }
    false
}

/// Check if a term (or any subterm) contains the given functor. Still used for
/// the rule HEAD (a hash-consed term); the body uses [`occurrence_contains_functor`].
fn term_contains_functor(kb: &KnowledgeBase, term: TermId, target_functor: Symbol) -> bool {
    term_any_subterm(
        kb,
        term,
        &|_, t| matches!(t, Term::Fn { functor, .. } if *functor == target_functor),
    )
}

// ── Rule type checking ─────────────────────────────────────────

/// WI-603: stamp each rule-body variable occurrence with the type
/// `collect_rule_var_types` derived for its var — sourced from op-param /
/// entity-field signatures and unified across the rule's occurrences of that var.
/// The occurrence write-back that completes the untyped→typed transform for a
/// plain `f(?x, ?y)` atom: the dot-only pass never visited it, so its arg vars
/// carried no `inferred_type`. A `Var` leaf whose vid has a collected type is
/// stamped (the same `u32` key space `collect_occurrence_type_constraints` reads);
/// every other occurrence recurses to its children (Pattern children included,
/// symmetric with the collector). `set_inferred_type` no-ops on non-`Expr`
/// occurrences, so a rule head / pattern node is unaffected.
fn stamp_rule_body_var_types(occ: &Rc<NodeOccurrence>, var_types: &HashMap<u32, Value>) {
    for_each_var_leaf(occ, &mut |var, leaf| {
        let vid = match var {
            Var::Global(vid) => vid.raw(),
            Var::DeBruijn(idx) => idx,
            _ => return,
        };
        if let Some(ty) = var_types.get(&vid) {
            leaf.set_inferred_type(ty.clone());
        }
    });
}

/// Every variable leaf under a rule-body occurrence, the ones in a pattern's nested
/// annotation included: the walk [`stamp_rule_body_var_types`] writes the clause's types
/// through, and the one a reader of those stamps takes (`relation::ClauseTypes`).
pub(super) fn for_each_var_leaf(
    occ: &Rc<NodeOccurrence>,
    f: &mut impl FnMut(Var, &Rc<NodeOccurrence>),
) {
    if occ.as_pattern().is_some() {
        for_each_pattern_child(occ, |c| for_each_var_leaf(c, f));
        return;
    }
    let Some(expr) = occ.as_expr() else { return };
    if let Expr::Var(var) = expr {
        f(*var, occ);
        return;
    }
    for_each_child(expr, |c| for_each_var_leaf(c, f));
}

/// WI-282 + WI-603: type every rule body in a single pass. For each live non-fact
/// rule, collect its De Bruijn var types ONCE (head + body constraints, sourced
/// from op-param / entity-field signatures) and then:
///
///   * **Contradiction** (WI-603, subsuming `check_rule_typing`): a var whose
///     constraints don't unify is reported as a rule type error, in every rule — a
///     variable whose positions disagree (068-implementation §6.2, decision 3; a free
///     namespace-level rule's went unreported before). A contradictory rule's receiver
///     sorts are unreliable, so it is neither dispatched nor stamped.
///   * **Disagreements**: a position of the clause that does not fit what the rest says
///     of it ([`ClauseDisagreement`]), each a load error at its place.
///   * **Dot dispatch** (WI-282): rewrite every `Expr::DotApply` to its method
///     `Apply` / `field_access` form *before* the body reaches SLD (the rule-body
///     peer of the op-body dot dispatch, WI-279), the receiver's concrete sort read
///     from the collected var types. Only a body that contains a dot pays the walk.
///   * **Stamp** (WI-603): persist the collected type onto every body `Var` leaf's
///     occurrence, so downstream consumers read `inferred_type` off the occurrence
///     instead of re-walking signatures.
///
/// Runs over ALL live non-fact rules — sort-scoped AND free namespace-level (a
/// free rule's domain is its namespace, which has no `SortInfo`, so the driver's
/// sort loop misses it). The sweep ([`RuleBodies::NotSealed`]) types every rule a seal does
/// not hold, ahead of the operation bodies whose proofs run them (WI-20261117-8J8NG); the
/// oracle makes a second call, over the sealed. This subsumes the second `collect_rule_var_types`
/// recompute: `check_rule_typing` no longer collects (it contributed only the
/// contradiction, now emitted here) and the dot pass no longer collects separately.
pub(super) fn type_rule_bodies(
    kb: &mut KnowledgeBase,
    // WI-20261010-9BKZ4: the rules a seal does not hold, or (the oracle) those it does.
    which: RuleBodies,
    // WI-745 / WI-1026: parallel to `errors`, tagging each error with the
    // `source_id` of the rule-body atom (or rule head) it came from, so it renders
    // `path:line:col` instead of a bare byte offset. On entry `sources` is parallel
    // to `errors` (the caller pads); restored on exit — the `check_entity_facts` /
    // `check_operation_bodies` contract, held rather than re-invented.
    //
    // This pass used to leave every error untagged (the caller padded with `None`),
    // which was tolerable while it reported only the WI-282 dot failures. WI-1026
    // raises the WI-1012 SUPPLIER TIE here, and that refusal's whole reason for
    // living at the typer rather than at eval is that the typer HOLDS THE SPAN —
    // an unlocated copy of it would be the fallback WI-1012 removed.
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    // Read once: typing rewrites bodies and asserts no equation.
    let simp = simp_gate(kb);
    let carrier_reads = kb.register_pass(CARRIER_PROVIDER_DICTIONARY_PASS);
    // 077 S3b — the clauses that drew a refusal here, for a copy of one (below).
    let mut drew: HashSet<crate::kb::RuleId> = HashSet::new();
    let mut typing: Option<(crate::kb::RuleId, usize)> = None;
    // WI-20261010-9BKZ4 — a sealed load's rule bodies were typed by that load.
    for rid in which.rules(kb) {
        if let Some((previous, mark)) = typing.replace((rid, errors.len())) {
            if errors.len() > mark {
                drew.insert(previous);
            }
        }
        // A clause's refusals — a contradiction, a position that does not fit — at every
        // load that types it, as one load over everything reports them, but a refused
        // load's: that load reported them, and its corrected retry is not refused over its
        // clauses, which stay ([`KnowledgeBase::is_clause_of_a_refused_load`]).
        // Nor a written domain's `check` copied from its `fill` (077 S3b) where the clause it
        // copies drew one: the fault is that clause's, reported there. The copy is made after
        // the clause, so the clause is typed first.
        let copied_clause_drew = kb.written_check_copy_of(rid).is_some_and(|original| {
            debug_assert!(original.index() < rid.index(), "a copy is made after the clause it copies");
            drew.contains(&original)
        });
        let reports = !kb.is_clause_of_a_refused_load(rid) && !copied_clause_drew;
        if kb.is_fact(rid) {
            // A fact has no body; what it constructs is read as a clause's head is.
            if reports {
                let found = check_fact_constructions(kb, rid);
                push_clause_disagreements(kb, &found, errors, sources);
            }
            continue;
        }
        // A value-carrier (denoted) head has no hash-consed term to read
        // constraints from; such heads are facts in practice, but guard rather
        // than panic.
        let head = match kb.rule_head_value(rid).clone() {
            Value::Term { id: t, .. } => t,
            _ => continue,
        };
        let body_nodes: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        // WI-20260925-P7VP4 — A BODY THE REQUIREMENT WEAVE ELABORATED WAS TYPED BY THE RUN
        // THAT WOVE IT. The typer runs again on every later load phase (a layer, a second
        // `load_all`), over every live rule, and a woven call is a post-elaboration form it
        // has no surface case for: MEASURED, one woven stdlib clause failed 133 rows of the
        // workspace with "expected surface expression, got bottom / post-elaboration form"
        // once a second program loaded. The weave runs only after this pass, so a body
        // holding one was typed, stamped and elaborated by an earlier run, and its stamps
        // persist on the shared occurrences.
        // The same for a goal riding in its citation marker (WI-20261102-ATVC1), and for a
        // value paired with its dictionary (proposal 073 §2), put there after this pass too.
        if body_was_woven(kb, rid, &body_nodes, carrier_reads)
            || body_nodes
                .iter()
                .any(|n| occ_holds_goal_marker(kb, n) || occ_holds_instance_pair(kb, n))
        {
            continue;
        }
        // WI-1058 — the rule whose TEXT a checked-not-typed refusal points at.
        let rule_sym = kb.head_functor(head);
        // The one collection per rule: head + body var types + whether they unify.
        // Shared by the contradiction report, the dot env, and the stamp.
        count_body_typed(BodyKind::Rule);
        // A dot on a written type is the call its written spelling makes, and is made
        // that call here, before any reader below: the collection reads the call's
        // parameters for its arguments' types, and the dispatch walk reads the written
        // call's shape. A refused one leaves the rule as written, and untyped.
        let Some(body_nodes) = body_with_written_type_calls(kb, rid, body_nodes, errors, sources)
        else {
            continue;
        };
        let typing = collect_rule_var_types(kb, rid, head, &body_nodes);
        // 077 S3.5e — what the typing fixed for the head's typed variables, for the rewriter.
        if !typing.contradiction {
            record_fixed_bound_types(kb, rid, &typing.var_types);
        }
        // 077 S3.4 — each goal over a parametrized relation of facts at the type the clause
        // fixes, written on the goal for the routing pass to carry into its marker.
        stamp_fact_goal_keys(&body_nodes, &typing.fact_keys);
        // 077 S3.5b — and each goal at the types it puts its relation's columns at, for the
        // routing pass to build the `SortDomain` dictionaries it passes at.
        stamp_goal_column_types(&body_nodes, &typing.column_types);
        let (var_types, contradiction) = (typing.var_types, typing.contradiction);
        if contradiction {
            // On a contradiction the receiver sorts are unreliable — skip dispatch
            // and stamping.
            // WI-20260902-CZJ2N — READ THE HEAD THROUGH `head_functor`, not a `Term::Fn`
            // destructure. `rule_sym` above already IS that read and was computed and
            // discarded here; the destructure additionally assumed a shape a NULLARY head
            // no longer has (it is stored as `Term::Ref`), so a 0-ary-headed rule would
            // lose this diagnostic.
            //
            // NOT DRIVEN, and said rather than claimed: MEASURED on
            // `wi_9c2pz_per_application_type_params_test`'s own contradiction fixture with
            // the head rewritten `bad()` and `bad`, BOTH answer zero contradictions — and
            // both answered zero on the pre-CZJ2N tree too. Something upstream of this
            // arm already declines a nullary-headed rule (the contradiction is not
            // FLAGGED, so this branch is never reached), so the `Term::Fn` gate was not
            // what suppressed it and closing the gate fixes no observable behaviour. It
            // is closed anyway because the assumption is false and the correct read was
            // already in hand — an untested branch that reads a shape the store cannot
            // produce is a trap for whoever makes the upstream case reachable.
            if let Some(head_sym) = rule_sym.filter(|_| reports) {
                // WI-458: the rule's own head span, keyed by RuleId — no
                // `term_span` fallback (see `check_pattern_fragment`).
                let head_span = kb.rule_head_span(rid);
                errors.push(TypeError::Other {
                    site: TypeError::here(),
                    span: head_span.map(|s| s.span),
                    context: TypeErrorContext::rule(head_sym, RuleField::Whole),
                    expected: "consistent variable types".to_string(),
                    actual: "contradictory variable types".to_string(),
                });
                sources.push(head_span.map(|s| s.source));
            }
            continue;
        }
        let var_types = Rc::new(var_types);
        // 077 S3b.6b++ (decided with the user 2026-12-16, "Pass the function") — a nullary
        // operation's name the typing read as its function value (§5.4) is that value in the
        // stored body, built before the dispatch walk, which reads the body as it runs; and a
        // payload it read is in its `some(…)` (WI-20261227-0H77H).
        let body_nodes = if typing.settled.is_empty() {
            body_nodes
        } else {
            let env = rule_body_env(kb, rid, &var_types);
            let (settled, refused) =
                goals_with_settled_values(kb, &env, &body_nodes, &typing.settled);
            for (e, source) in refused {
                errors.push(e);
                sources.push(source);
            }
            kb.set_rule_body_nodes(rid, settled.clone());
            settled
        };

        // WI-282: dispatch dots — only a body that contains one pays the walk.
        // (The KB-global `has_dot_applies` flag is NOT a valid gate — it is set only
        // by the EXPR-occurrence load path [op bodies]; a rule body loads its dot via
        // term→occurrence materialization, which does not set it.)
        // WI-1026 widened the gate to a DIRECT call on a defaulted spec op, which
        // needs the same walk for the same reason — see [`occ_needs_call_dispatch`].
        //
        // WI-603: stamping (`stamp_rule_body_var_types`) is interior-mutable on the
        // shared `Rc<NodeOccurrence>`, so writing the in-hand `Rc`s persists onto the
        // KB's stored body — no re-fetch needed. Stamp the FINAL occurrences: the
        // (possibly rewritten) `new_body` on the dot path, the untouched `body_nodes`
        // otherwise.
        if body_nodes.iter().any(|n| occ_needs_call_dispatch(kb, n)) {
            // Install the var types so a receiver `?x` (an `Expr::Var(DeBruijn)`)
            // resolves to its concrete sort, exactly as an operation's param env
            // resolves an op-body receiver. The env is otherwise empty — a rule body
            // carries no enclosing sort / lexical params; any let/lambda/match inside
            // a dot subtree introduces its own (named `Global`) bindings, threaded by
            // the typer's normal env handling.
            let env = rule_body_env(kb, rid, &var_types);
            let mut changed = false;
            let new_body: Vec<Rc<NodeOccurrence>> = body_nodes
                .iter()
                .map(|n| {
                    // WI-1026: tag whatever THIS atom reports with the atom's own
                    // file. Per-atom rather than per-rule because a rule body can
                    // carry atoms from different files (a `@[simp]`-rewritten or
                    // synthesized atom keeps its origin's span), and the point of
                    // the tag is that the path names where the author must look.
                    let before = errors.len();
                    // WI-1058: a rule's top-level body atoms ARE its goals — the seed of
                    // the position walk.
                    let rewritten = dispatch_calls_in_occ(kb, &env, &simp, n, rule_sym, errors);
                    debug_assert_eq!(
                        sources.len(),
                        before,
                        "WI-745: `sources` must stay parallel to `errors` across each atom",
                    );
                    sources.resize(errors.len(), Some(n.span.source));
                    if !Rc::ptr_eq(&rewritten, n) {
                        changed = true;
                    }
                    rewritten
                })
                .collect();
            // Stamp the rewritten occurrences (`new_body` IS the stored body when a
            // dot fired; otherwise its entries are ptr-eq to `body_nodes`, so this
            // stamps the same occurrences either way), then write back if changed.
            for node in &new_body {
                stamp_rule_body_var_types(node, &var_types);
            }
            // `reassemble`'s ptr-eq short-circuit means an unchanged body re-clones
            // the same `Rc`s; only write back when a dot actually fired.
            if changed {
                kb.set_rule_body_nodes(rid, new_body);
            }
        } else {
            // No dot: `body_nodes` already holds the stored `Rc`s — stamp directly.
            for node in &body_nodes {
                stamp_rule_body_var_types(node, &var_types);
            }
        }
        // After the dispatch walk, which reports a construction it types at the
        // construction: the same field is not reported twice.
        if reports {
            push_clause_disagreements(kb, &typing.disagreements, errors, sources);
        }
        // A sealed load's clauses had theirs installed when that load typed them; the
        // oracle's pass over them must change nothing a seal holds.
        if which != RuleBodies::SealedOnly {
            install_inferred_column_bounds(kb, rid, &var_types);
        }
    }
}

/// A clause's disagreements as load errors (068-implementation §6.2, decision 3), each at its
/// own place. A mismatch an earlier check refused at a place that holds it is that check's
/// error, and is not reported again: a construction's field — a fact's own
/// ([`check_entity_facts`]), a construction the dispatch walk typed — and an operation's
/// return at a result column (WI-1104's check of a spec operation's call).
pub(super) fn push_clause_disagreements(
    kb: &KnowledgeBase,
    found: &[ClauseDisagreement],
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    for d in found {
        if refused_already(errors, sources, d) {
            continue;
        }
        errors.push(d.to_type_error(kb));
        sources.push(d.span.map(|s| s.source));
    }
}

/// Whether `errors` holds a refusal of the same position as `d` — an entity's field, an
/// operation's return — at a place that meets `d`'s.
fn refused_already(
    errors: &[TypeError],
    sources: &[Option<crate::span::SourceId>],
    d: &ClauseDisagreement,
) -> bool {
    let (Some(position), Some(at)) = (refused_position(&d.context), d.span) else {
        return false;
    };
    errors.iter().zip(sources).any(|(e, source)| match e {
        TypeError::TypeMismatch {
            span: Some(sp),
            context,
            ..
        }
        | TypeError::Other {
            span: Some(sp),
            context,
            ..
        } => {
            refused_position(context) == Some(position)
                && *source == Some(at.source)
                && sp.start <= at.span.end
                && at.span.start <= sp.end
        }
        _ => false,
    })
}

/// The position a refusal is about, where two checks can refuse it: an entity's field, an
/// operation's return.
fn refused_position(context: &TypeErrorContext) -> Option<(Symbol, Option<Symbol>)> {
    match context {
        TypeErrorContext::EntityField { entity, field } => Some((*entity, Some(*field))),
        TypeErrorContext::OperationReturn { op_name, .. } => Some((*op_name, None)),
        _ => None,
    }
}

/// ONCE A CLAUSE IS TYPED, A HEAD COLUMN'S INFERRED TYPE IS ITS BOUND, as if written (user,
/// 2026-10-21: inference and writing make no difference once typing is finished). So the
/// column gets what a written bound gets — the domain check [`install_typed_head_domain_goals`]
/// generates, which a citation hands the instance it fixed, and the anchor the requirement
/// sweep reads. Over `fact holder(h: wrap(1))` and `fact holder(h: wrap(red))`, `rule p(?w,
/// ?x) :- holder(h: ?x), ?z <=> same(a: ?w, b: ?x)` cited as `p(wrap(red))` read both
/// solutions under a type that says `Colour`, where the clause with `?w` and `?x` written
/// `Wrap[T = ?e]` read the one.
///
/// A column whose type is a variable, or names none, gets nothing: the first is one nothing
/// in the clause types. A type with no variable is a CHECK-ONLY column's (077 S3b step 5): the
/// type's `check` in front of the body and no `fill`, so the clause answers no value the type's
/// domain leaves out. A written bound is kept, read through the
/// clause's typing ([`unified_column_types`]) so a tie the body makes reaches it. Not for an
/// equation, a sort's own `fill`, or a clause the typed-head pass has already extended.
fn install_inferred_column_bounds(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    var_types: &HashMap<u32, Value>,
) {
    // The typed-head pass's own population ([`install_typed_head_domain_goals`]), and not a
    // sort's `fill` of any kind: a `SortDomain` block's clause is its own generator.
    if kb.is_directional_equation(rid) || own_domain_code(kb, rid).is_some() {
        return;
    }
    let functor = kb.rule_head_value(rid).head(kb).functor_sym();
    if functor.is_some_and(|f| kb.is_equality_connective_functor(f)) {
        return;
    }
    let pass = typed_head_domain_pass(kb);
    if kb.rule_body_nodes(rid).iter().any(|n| n.synthesized_by() == Some(pass)) {
        return;
    }
    let slots = rule_head_var_slots(kb, rid);
    // Most clauses stop here: no unwritten column of it has an inferred type with a variable in
    // it or a sort with constructors at its head, and reading through the bounds cannot put one
    // there.
    let has_bound = |d: u32| kb.rule_type_bounds(rid).iter().any(|(b, _)| *b == d);
    if !slots.iter().any(|(_, _, d)| {
        !has_bound(*d)
            && var_types.get(d).is_some_and(|t| {
                resolved_var(kb, t).is_none()
                    && (type_mentions_flex_var(kb, t)
                        || sort_functor_of_view(kb, t).is_some_and(|s| kb.sort_has_constructors(s)))
            })
    }) {
        return;
    }
    let globals: Vec<VarId> = kb.rule_globals(rid).to_vec();
    let frame: Vec<VarId> = globals.iter().rev().copied().collect();
    let written: Vec<(u32, Value)> = kb
        .rule_type_bounds(rid)
        .to_vec()
        .into_iter()
        .map(|(d, b)| (d, crate::kb::node_occurrence::open_value_type(kb, &b, &frame).0))
        .collect();
    let Some(unified) = unified_column_types(kb, &written, var_types) else {
        return;
    };
    let mut bounds: Vec<(u32, Value)> = written
        .iter()
        .map(|(d, _)| (*d, unified.get(d).cloned().expect("a written bound's slot is unified")))
        .collect();
    let mut added = false;
    let mut check_only: Vec<u32> = Vec::new();
    for &(_, _, d) in &slots {
        if bounds.iter().any(|(seen, _)| *seen == d) {
            continue;
        }
        let Some(ty) = unified.get(&d) else { continue };
        if resolved_var(kb, ty).is_some() {
            continue;
        }
        // 077 S3b step 5 — a type with no variable is a CHECK-ONLY column's: the type's `check`
        // in front of the body, and no `fill` (`install_typed_head_domain_goals`). The clause
        // gives the column its values, and the check refuses one the type does not hold. Where
        // the type has no check, no bound, as at HEAD: a sort whose bound is not fillable or
        // whose `SortDomain` has no route at it, as at a type with no `SortDomain`. Such a column
        // answers what its body binds, unchecked; giving it a check is 077 S3b step 6's
        // (`docs/design/077-s3b-check-member.md`, "S3b.5 — measured", the census).
        if !type_mentions_flex_var(kb, ty) {
            if check_only_column_type(kb, ty) {
                bounds.push((d, ty.clone()));
                check_only.push(d);
                added = true;
            }
            continue;
        }
        // A DATA SORT's type only. A variable passed to a spec's operation
        // (`Bag.first(?x, ?r)`) is read as the spec, `Bag[E = e]`, which says the value's
        // sort PROVIDES it — and a bound is a type the value has: `domain(?x, Bag[E = ?e])`
        // refuses an `intBag(n: 1)`, no nominal spec being read as its providers there.
        if !sort_functor_of_view(kb, ty).is_some_and(|s| kb.sort_has_constructors(s)) {
            continue;
        }
        bounds.push((d, ty.clone()));
        added = true;
    }
    if !added {
        return;
    }
    // Keyed as the loader keys a written bound, so a later load's sweep over the bounds
    // (`expand_rule_head_bound_type_params`) reads every parameter as written: the clause's
    // typing writes each slot, a bare sort's included (`Wrap` in a field type comes as
    // `Wrap[T = t]`), but by another key.
    let bounds: Vec<(u32, Value)> = bounds
        .into_iter()
        .map(|(d, ty)| {
            let t = crate::kb::node_occurrence::value_to_term(kb, &ty)
                .expect("a column's type is a type, which has a term");
            let t = with_written_binding_keys(kb, t);
            (d, Value::term(t))
        })
        .collect();
    // The variables the inferred types bring are the clause's own from here on: frame slots,
    // opened fresh per firing and per citation as a written bound's are. One named like an
    // anonymous `?` — a constructor's per-application variable — is renamed after the
    // parameter it stands in (`Wrap[T = t]` names it `T`), since such a name is read as a slot
    // of its own wherever it is opened.
    let mut brought: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, ty) in &bounds {
        crate::kb::node_occurrence::collect_value_type(kb, ty, &mut brought, &mut seen);
    }
    brought.retain(|v| !globals.iter().any(|g| g.raw() == v.raw()));
    let mut renaming = Substitution::new();
    let mut extra: Vec<VarId> = Vec::with_capacity(brought.len());
    for v in brought {
        if anonymous_var_name(kb, v.name()) {
            let name = bounds
                .iter()
                .find_map(|(_, ty)| {
                    let t = crate::kb::node_occurrence::value_to_term(kb, ty).ok()?;
                    binding_key_of_var(kb, t, v)
                })
                .map(|k| kb.local_name_of(k).to_string())
                .unwrap_or_else(|| "t".to_string());
            let name = kb.intern(&name);
            let named = kb.fresh_var(name);
            let term = kb.alloc(Term::Var(Var::Global(named)));
            renaming.bind_term(kb, v, term);
            extra.push(named);
        } else {
            extra.push(v);
        }
    }
    let mut new_globals: Vec<VarId> = extra.clone();
    new_globals.extend_from_slice(&globals);
    let closed: Vec<(u32, Value)> = bounds
        .into_iter()
        .map(|(d, ty)| {
            let ty = walk_type_deep_value(kb, &renaming, &ty);
            (d, crate::kb::node_occurrence::close_value_type(kb, &ty, &new_globals).0)
        })
        .collect();
    kb.extend_rule_frame_with_bounds(rid, &extra, closed);
    kb.mark_check_only_bounds(rid, &check_only);
}

/// 077 S3b step 5 — whether a column the clause types at `ty`, a type with no variable, is a
/// check-only column: `ty` is a sort with constructors, its bound is fillable, and its
/// `SortDomain` has a dictionary at it, so the typed-head pass has a `check` to put in front.
/// Read on the bound as it is keyed when installed.
fn check_only_column_type(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    if !sort_functor_of_view(kb, ty).is_some_and(|s| kb.sort_has_constructors(s)) {
        return false;
    }
    let t = crate::kb::node_occurrence::value_to_term(kb, ty).expect("a column's type is a type, which has a term");
    let t = with_written_binding_keys(kb, t);
    bound_is_fillable(kb, t) && matches!(ground_domain_route(kb, t, crate::kb::fill_derive::DomainMember::Check), Some(Ok(_)))
}

/// The body of rule `rid` with its dots on a written type replaced by the calls their
/// written spellings make ([`written_type_dots_as_calls`]), stored back where one was
/// replaced. `None` where one was refused: the refusal is in `errors`, tagged with its
/// atom's file as [`type_rule_bodies`] tags its own, and the body is left as written.
fn body_with_written_type_calls(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    body_nodes: Vec<Rc<NodeOccurrence>>,
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) -> Option<Vec<Rc<NodeOccurrence>>> {
    if !body_nodes.iter().any(holds_written_type_dot) {
        return Some(body_nodes);
    }
    // The scope the rule was written in, for the `internal` check a member is held to,
    // and the mark of a rule body's own term, where a constructor is no call.
    let mut env = TypingEnv::empty();
    env.set_rule_scope(kb.rule_domain(rid));
    env.mark_rule_body_dispatch();
    let reported = errors.len();
    let rewritten: Vec<Rc<NodeOccurrence>> = body_nodes
        .iter()
        .map(|n| {
            let node = written_type_dots_as_calls(kb, &env, n, errors);
            sources.resize(errors.len(), Some(n.span.source));
            node
        })
        .collect();
    if errors.len() > reported {
        return None;
    }
    kb.set_rule_body_nodes(rid, rewritten.clone());
    Some(rewritten)
}

/// WI-742 (proposal 060 §2) — the qualified name of the GENERATED typed-head guard,
/// `domain(?x, T)`.
///
/// NOT a [`crate::parse::desugar_target`]: the converter never mints it, so it is
/// outside the set `desugar_target::ALL` obliges its readers to cover. It is looked
/// up rather than written for the same reason `find_dictionary` is — `anthill.kernel`
/// is not implicitly imported, so no source `domain(…)` reaches this symbol unless the
/// author names the namespace.
pub(crate) const TYPE_DOMAIN_GOAL: &str = "anthill.kernel.domain";

/// WI-20260925-SHED7 — the type test a FILLABLE typed-head bound runs in front of its body,
/// `__domain_guard(?x, B)` ([`install_typed_head_domain_goals`],
/// [`crate::kb::resolve::BuiltinTag::TypeDomainGuard`]): [`TYPE_DOMAIN_GOAL`]'s question,
/// except that a ground value whose type the closed reading leaves open passes — the fill
/// appended after the body owns it. Its own builtin rather than a flag on `domain`, so a
/// written `domain(…)` cannot ask for that answer.
pub(crate) const TYPE_DOMAIN_GUARD: &str = "anthill.kernel.__domain_guard";

/// WI-20260911-5G28A S3 — the metacall a typed head's bound reaches its domain through when
/// the bound names a type VARIABLE: `apply_domain(?d, ?x)` runs the domain the `SortDomain`
/// dictionary `?d` names. See [`crate::kb::resolve::BuiltinTag::ApplyDomain`].
pub(crate) const APPLY_DOMAIN_GOAL: &str = "anthill.kernel.apply_domain";

/// Proposal 077 §9, S3b (WI-20261127-V69PS) — `apply_domain`'s twin for `SortDomain`'s other
/// member: `apply_check(?d, ?x)` runs the `check` of the domain the evidence `?d` names. See
/// [`crate::kb::resolve::BuiltinTag::ApplyCheck`].
pub(crate) const APPLY_CHECK_GOAL: &str = "anthill.kernel.apply_check";

/// Proposal 077 §9, S3b — `SortDomain`'s rule member `check`, declared in
/// `anthill/reflect/reflect.anthill` beside its `fill` ([`SORT_DOMAIN_FILL`]).
pub(crate) const SORT_DOMAIN_CHECK: &str = "anthill.reflect.SortDomain.check";

/// 077 S4 step 6 — the name the cases of a sort's `check` are filed under among `SortDomain`'s
/// rule members (`KnowledgeBase::sort_domain_cases_key`). NO PROGRAM CAN WRITE IT: its last part
/// holds a `#`, which no identifier has ([`SORT_DOMAIN_CASES_LOCAL`]), and no scope holds it.
/// MEASURED 2026-12-25, while it was spelled `SortDomain.__checkCase`: the goal
/// `anthill.reflect.SortDomain.__checkCase(?x)` in a rule body loaded, and could never match,
/// where the build before the step refused it ("names nothing").
pub(crate) const SORT_DOMAIN_CASES_KEY: &str = "anthill.reflect.SortDomain.check#cases";

/// The last part of [`SORT_DOMAIN_CASES_KEY`].
pub(crate) const SORT_DOMAIN_CASES_LOCAL: &str = "check#cases";

/// Proposal 077 S3b.6b++ — `__has_domain(?d)`: does the evidence `?d` name a domain? What a spec
/// goal `SortDomain[T = T]` at the clause's own sort's parameter becomes
/// (`rule_goal_routes::lower_own_parameter_spec_goals`), `?d` the domain the rule takes with no
/// line written, which each citation fills at the type it fixes: a provider there holds, and a
/// type with no domain, passed for the conformance test, fails, as `SortDomain[T = Opaque]`
/// written at that type does. See [`crate::kb::resolve::BuiltinTag::HasDomain`].
pub(crate) const HAS_DOMAIN_GOAL: &str = "anthill.kernel.__has_domain";

/// Is `t` a type with a `SortDomain` ([`bound_is_fillable`]), for the run time's `__has_domain`
/// ([`HAS_DOMAIN_GOAL`]): the load's answer, asked of a type a citation passed.
pub(crate) fn type_has_sort_domain(kb: &mut KnowledgeBase, t: TermId) -> bool {
    bound_is_fillable(kb, t)
}

/// Proposal 077 S2c (WI-20261127-V69PS) — the metacall a spec's RULE MEMBER is reached through:
/// `apply_member(?d, Spec, member, args…)` runs the relation that answers `Spec`'s `member` at
/// the provider the dictionary `?d` names. See [`crate::kb::resolve::BuiltinTag::ApplyMember`].
pub(crate) const APPLY_MEMBER_GOAL: &str = "anthill.kernel.apply_member";

/// WI-20260911-5G28A S3 (proposal 060 §2.2) — the kernel spec whose member is a sort's
/// `domain`: evidence that `T` has one. Declared in `anthill/reflect/reflect.anthill`;
/// a sort writes its provision, or has it made at the call ([`domain_made_at_the_call`]).
pub(crate) const SORT_DOMAIN_SPEC: &str = "anthill.reflect.SortDomain";

/// `SortDomain`'s rule `fill(?x)`, which a provider's domain answers (proposal 060 §2.3). It was
/// the member of `Fillable`, which `SortDomain` provided (proposal 067), until `Fillable` was
/// removed (user, 2026-12-19).
pub(crate) const SORT_DOMAIN_FILL: &str = "anthill.reflect.SortDomainFill.fill";

/// The library sort a type's `fill` is a rule of (proposal 077.1): `sort SortDomainFill` with
/// `rule fill(?x)`. `SortDomain` requires it, so a dictionary of `SortDomain` holds one of it in
/// the first slot of its chain. Until the proposal `fill` was a rule of `SortDomain`.
pub(crate) const SORT_DOMAIN_FILL_SPEC: &str = "anthill.reflect.SortDomainFill";

/// WI-20260925-SHED7 — where a `SortDomain` dictionary provided by `sort` holds its FIRST
/// CONDITION: the typer lays such a dictionary out as `SortDomain`'s own chain (empty: it
/// provides no spec and requires none, since `Fillable` was removed, 2026-12-19), then `sort`'s
/// sort-level `requires`, then the provision's conditions ([`dict_layout`]). The derived
/// `fill` clauses read condition `k` at this offset plus `k`, and a dictionary the resolver
/// builds from a type is padded to it, so every `SortDomain` dictionary — built by the
/// typer for a citation or a call, or by the resolver from a type — is read one way.
///
/// Proposal 077.1 — ASKED OF ONE OF THE TWO SPECS, by its member: `SortDomainFill`'s own chain
/// is empty, and `SortDomain`'s holds `SortDomainFill[T = T]`, so the conditions of a
/// `SortDomain` dictionary start one slot later than those of the same sort's `SortDomainFill`
/// dictionary ([`domain_spec_half`]).
pub(crate) fn sort_domain_sub_offset(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    member: crate::kb::fill_derive::DomainMember,
) -> usize {
    domain_spec_half(kb, member) + provider_dict_entries(kb, sort, None).len()
}

/// How many slots the chain of `member`'s spec puts in front of a provider's own: none for
/// `SortDomainFill`, and for `SortDomain` the one of its `requires SortDomainFill[T = T]`,
/// which holds the type's `SortDomainFill` dictionary. Read off the declaration, so a KB whose
/// program declares the sorts otherwise is laid out as it declares them.
pub(crate) fn domain_spec_half(kb: &mut KnowledgeBase, member: crate::kb::fill_derive::DomainMember) -> usize {
    member.spec(kb).map_or(0, |spec| direct_requires_chain_rc(kb, spec).len())
}

/// 077 S3b, the `SortDomain` step (decided with the user 2026-12-16, "One domain per sort") — is
/// `sort`'s provision of `spec` MADE AT THE CALL? It is where `spec` is `SortDomain`, the load
/// recorded that it makes `sort`'s provision (`KnowledgeBase::made_domain`: the sort has a domain
/// and writes none), and no provision of `spec` stands on `sort` — written by the program, or
/// forwarded from a written `SortDomain` — which then answers as any provision does: the domain
/// written on the sort first. Made, it is `sort` providing `spec` at its own type, held where the
/// `SortDomain` of each parameter its domain reads holds ([`made_domain_conditions`]): what
/// a load pass stored as a row of every sort until this step, built now where a call
/// needs it ([`super::synth`]'s `sort_domain_instance`) and laid out from the domain
/// ([`super::requires::provider_dict_chain`]).
pub(crate) fn domain_made_at_the_call(kb: &KnowledgeBase, sort: Symbol, spec: Symbol) -> bool {
    // The record, not "the sort has a domain": a sort that WRITES its domain has the row it
    // writes, and where that row does not stand it provides nothing, made or written. (Until 077
    // S4 step 6 the table of domains held every sort's own type, a written domain's too, and this
    // asked the table.)
    // Proposal 077.1 — of either spec of a domain: the load makes both provisions of a sort
    // that writes no domain, and `SortDomain`'s alone for a sort with constructors that writes
    // its `fill` rules (`KnowledgeBase::made_provision_at`).
    let made = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .is_some_and(|member| kb.made_provision_at(sort, member).is_some());
    if !made {
        return false;
    }
    // A provision of `spec` the sort writes answers, and none is made beside it: the domain
    // written on the sort first (decided with the user 2026-12-16). Where the row's conditions are
    // the domain's, as a block's always are (S2b), the two are one dictionary, so every test passes
    // either way, by design.
    let spec_canon = kb.canonical_sort_sym(spec);
    !super::provides_index::provides_rows_of_provider(kb, sort)
        .any(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
}

/// The binding of `sort`'s `SortDomain` made at the call
/// ([`domain_made_at_the_call`]): the spec's `T` at the sort's own type, `S[P = P, …]`
/// (`MadeDomain::at`), as the row stored for it until the `SortDomain` step bound it.
/// `None` where none is made.
///
/// The readers that ask at which binding a sort provides a spec ([`provider_spec_view_bindings`])
/// and whether it provides it ([`sort_provides`]) read it where no row stands. Until the class of
/// a sort counted its rules (2026-12-27, [`sort_class`]) that made a value of a sort with a domain
/// a `SortDomain` value: `SortDomain` had no dictionary, and a value typed at it was a value of
/// one of its providers. MEASURED then, without this reader: `f(red)` for `f(x: SortDomain)`, at
/// `SortDomain[T = Colour]`, at `SortDomain[T = Wrap[T = Colour]]` for `wrap(v: red)`, an entity
/// field, a list element, a rule head `?x: SortDomain` and an argument of `Fillable` (a spec
/// since removed) were each refused, "expected SortDomain, got Colour", where each loaded with
/// the rows stored. `SortDomain` has a dictionary now, its members being rules, and each of
/// those is refused with this reader too, as a provider's value is at any spec over its
/// parameter; what the reader gives is the provider a position typed `SortDomain[T = Colour]`
/// takes, `Dictionary.instance[SortDomain[T = Colour]]()`, which is `Colour`'s.
pub(crate) fn made_domain_view(
    kb: &KnowledgeBase,
    sort: Symbol,
    spec: Symbol,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    if !domain_made_at_the_call(kb, sort, spec) {
        return None;
    }
    let member = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .expect("made at the call, so a spec of a domain: `domain_made_at_the_call` asks");
    let own_type = kb
        .made_provision_at(sort, member)
        .expect("made at the call, so recorded: `domain_made_at_the_call` asks the record");
    let param = *kb
        .type_param_syms_of(spec)
        .first()
        .expect("`SortDomain` declares `T`");
    let key = kb
        .lookup_symbol(short_name_of(kb.local_name_of(param)))
        .expect("a spec's parameter name is interned where the spec is declared");
    Some(SmallVec::from_elem((key, Value::term(own_type)), 1))
}

/// The conditions of `sort`'s provision of `SortDomain` made at the call
/// ([`domain_made_at_the_call`]): `SortDomain[T = P]` for each parameter `P` its domain reads, in
/// the domain's order (`fill_derive::DomainLayout::conditions`) — the order its `fill` reads them
/// in, at `sub_offset + k`. Built as the row stored for it until the `SortDomain` step was, so a
/// dictionary laid out from them is the one that row gave.
///
/// Proposal 077.1 — of the provision of `member`'s spec: each condition is at the spec its
/// layout names for it (`DomainLayout::condition_members`), `SortDomainFill[T = P]` in a made
/// `SortDomainFill` provision and `SortDomain[T = P]` in a made `SortDomain` one.
pub(crate) fn made_domain_conditions(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    member: crate::kb::fill_derive::DomainMember,
) -> Vec<crate::kb::ProvisionCondition> {
    // Asked only where the provision is made ([`domain_made_at_the_call`]), which holds only where
    // both stand: a miss is a caller's mistake, and an empty answer would lay out a dictionary
    // with no slot for a condition its `fill` reads.
    let layout = crate::kb::fill_derive::domain_layout(kb, sort, member)
        .expect("a domain is made only for a sort that has one");
    let params: Vec<(Symbol, crate::kb::fill_derive::DomainMember)> = layout
        .conditions
        .iter()
        .zip(&layout.condition_members)
        .map(|(&j, &at)| (layout.params[j].decl, at))
        .collect();
    params
        .into_iter()
        .map(|(p, at)| {
            let spec = at
                .spec(kb)
                .expect("a domain is made only where `SortDomainFill` and `SortDomain` are declared");
            let param_ref = kb.make_sort_ref(p);
            let view = crate::kb::eq_derive::spec_view(kb, spec, param_ref);
            crate::kb::ProvisionCondition::Spec(Value::term(view))
        })
        .collect()
}

/// WI-20260925-SHED7 — the typer's own count of a `SortDomain` dictionary's subs for
/// `sort`, both halves ([`dict_layout`]): what `sort_domain_sub_offset` plus the conditions
/// must equal once the provision rows exist.
pub(crate) fn sort_domain_dict_len(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    member: crate::kb::fill_derive::DomainMember,
) -> Option<usize> {
    let spec = member.spec(kb)?;
    let layout = dict_layout(kb, spec, sort, None);
    Some(layout.spec_len + layout.provider_len)
}

/// WI-20260925-SHED7 — is `spec` (canonically) `anthill.reflect.SortDomain`? Asked on every
/// requirement read, so the SHORT name screens first — an index off the `Symbol` — and the
/// qualified resolve runs only for a spec actually spelled `SortDomain`.
pub(crate) fn is_sort_domain_spec(kb: &KnowledgeBase, spec: Symbol) -> bool {
    kb.local_name_of(kb.canonical_sort_sym(spec)) == "SortDomain"
        && kb
        .try_resolve_symbol(SORT_DOMAIN_SPEC)
        .is_some_and(|sd| kb.canonical_sort_sym(sd) == kb.canonical_sort_sym(spec))
}

/// Proposal 077.1 — is `spec` one of the two specs of a domain, `SortDomainFill` or
/// `SortDomain`? What the typer asks where the two are handled alike: a provision of either is
/// made at the call for a sort that writes none, and a dictionary of either is built from the
/// type. Which one, where they differ: `fill_derive::DomainMember::of_spec`.
pub(crate) fn is_domain_spec(kb: &KnowledgeBase, spec: Symbol) -> bool {
    crate::kb::fill_derive::DomainMember::of_spec(kb, spec).is_some()
}

/// The synthesizing pass that owns every generated [`TYPE_DOMAIN_GOAL`] node — the
/// provenance stamp, and with it the IDEMPOTENCE test for
/// [`install_typed_head_domain_goals`].
///
/// Keyed on provenance, not on the functor, and that is the point: an author who
/// imports `anthill.kernel` and writes their own `domain(?x, T)` beside a typed head
/// must not suppress the generated guard. A functor-presence test would do exactly
/// that, and silently.
pub(crate) fn typed_head_domain_pass(kb: &mut KnowledgeBase) -> crate::kb::occurrence::PassId {
    kb.register_pass(TYPED_HEAD_DOMAIN_PASS)
}

const TYPED_HEAD_DOMAIN_PASS: &str = "anthill.kb.passes.typed_head_domain";

/// Did [`install_typed_head_domain_goals`] synthesize a node stamped `by`? The read-only face
/// of [`typed_head_domain_pass`], for the resolver: a lookup in the intern map, never a
/// registration from a resolution.
pub(crate) fn is_typed_head_domain_pass(
    kb: &KnowledgeBase,
    by: crate::kb::occurrence::PassId,
) -> bool {
    kb.symbols
        .lookup(TYPED_HEAD_DOMAIN_PASS)
        .is_some_and(|s| crate::kb::occurrence::PassId::from_symbol(s) == by)
}

/// WI-20261012-ZZ7PH — is `goal` one [`install_typed_head_domain_goals`] generated for a
/// typed head: the type test in front of the body, the fill behind it, the read of the
/// dictionary the fill runs through?
///
/// For a reader of a clause's body that takes the BOUND for what it says —
/// [`crate::kb::ProgramClause::type_bounds`] — and must not read it twice: the SMT
/// emitter gives a bounded variable its sort, and a goal that tests or generates the
/// same type states nothing more of it there. By PROVENANCE, as the pass's own
/// idempotence test is: an author's own `domain(?x, T)` beside a typed head is not one.
pub fn is_typed_head_domain_goal(kb: &KnowledgeBase, goal: &NodeOccurrence) -> bool {
    goal.synthesized_by()
        .is_some_and(|by| is_typed_head_domain_pass(kb, by))
}

/// WI-742 / WI-743 / WI-20260925-SHED7 (proposal 060 §2–§2.3) — compile every `?x: B`
/// annotation on a RELATIONAL rule head into generated goals: the domain's `fill`, APPENDED
/// after the body, and in front of the body the TYPE TEST:
///
/// ```text
/// rule p(?x: B) :- body      ≡      rule p(?x) :- __domain_guard(?x, B), SortDomain[B].check(?x),
///                                                 body, SortDomainFill[B].fill(?x)
/// ```
///
/// of which a call runs what its argument asks for (077 S3b step 4, below).
///
/// This is proposal 060's rule at its third instance: a type-level declaration written in a
/// rule clause becomes a generated body goal. The head stays structurally bare — the
/// annotation was stripped at load (WI-582's `typed_var` marker) — so the discrimination
/// tree indexes a typed head exactly as it indexes the untyped one.
///
/// THE FILL BOTH TESTS AND GENERATES (060-implementation §7.3, "`SortDomain` is the ONLY
/// domain mechanism"). With `?x` bound it fills `?x` in mode (in) — a membership test, which
/// for a derived domain or a primitive's waiting check is also the type test; with `?x`
/// unbound it GENERATES. What it is depends on what the bound names:
///   * a GROUND type with a domain — `apply_domain(B, ?x)`, the dictionary built from the type
///     (`Colour`, `List[T = Letter]`);
///   * a type MENTIONING A VARIABLE — `apply_domain(?d, ?x, B)`, which first CONFORMS (reads
///     `?x`'s type into `B`'s variables: the tie between two columns) and fills through
///     `?d`, the clause's implicit `SortDomain` parameter a citation routes — the read
///     `find_dictionary(SortDomain, SortDomain, ?x, out: ?d)` beside it — or, with no
///     caller, through `B` itself;
///   * a type that provides NO `SortDomain` — an opaque sort, an interface type, a type with a
///     part at one — the conformance check `domain(?x, B)`, PREPENDED: it only tests, and delays
///     on an unbound `?x` exactly as WI-742 built it. Such a type provides `SortDomainFill` all
///     the same (proposal 077.1 §1), so the fill is APPENDED as any other, through the
///     dictionary of that spec ([`UNTESTED_COLUMN_LABEL`]): `?s: Slot` over `entity slot(c:
///     Colour, h: Handle)` gives each `Colour`, the `h` of it left without a value.
///
/// THE FILL IS APPENDED, because a generator ahead of the written body enumerates a recursive
/// type forever before the body can prune it: `word(?w) :- domain(?w, List[T = Letter]), ?w
/// <=> [?, ?, ?]` did not terminate, while the twin with the goal LAST answers 27 and stops
/// (WI-743).
///
/// AND A FILLABLE BOUND'S TYPE TEST ALSO RUNS FIRST — the guard [`TYPE_DOMAIN_GUARD`], WI-742's
/// conformance check with one answer changed. Without it the written body ran on a value of
/// the wrong type before any test did: a body goal that FAULTS on the wrong carrier
/// (`add(2.5, 1, ?y)` under `?x: Int64`) turned the clause's quiet refutation into a fault, a
/// CUT committed before the test ran, and a long body enumerated its answers only for the
/// appended test to refuse each of them. The guard WAITS on an unbound or partly bound `?x`,
/// and that is what keeps the fault out when a LATER goal binds it: the guard was delayed
/// first, so rotation re-asks it before the body goal that delayed after it (a guard that
/// stood aside instead let `add(2.5, 1, ?y)` run first). The one answer changed: a GROUND
/// value whose type the closed reading leaves open (`[]` against `List[T = ?t]`) passes —
/// no binding decides it any more, and the fill, which reads the open type, owns it.
///
/// Where the closed reading leaves a ground value's type open and the fill would REFUSE it
/// (`[[]]` against `List[T = Int64]`), the guard cannot tell it from `[]`, which the fill
/// accepts. The deep check below can.
///
/// 077 S3b STEP 4 — THE DEEP `check` STANDS BESIDE THE GUARD, through the dictionary the fill
/// runs through: `apply_check` with the fill's own operands. Both stand in front of the body,
/// and the clause's open keeps what the call's argument asks for (`resolve`'s
/// `untrusted_column_drops`; proposal 077 question 8, amended with the user 2026-12-11): a
/// TRUSTED call runs none of the three goals (WI-20261124-YFD7F); a value in the argument runs
/// the `check`, which walks it whole and refuses a part its domain leaves out before the body
/// runs on it (`box(v: hb)` at `Box[T = Hue]`, where `Hue`'s written domain leaves `hb` out,
/// passes the guard, which reads the outer type); an unbound variable runs the guard, since the
/// `check` could only wait and would walk again each value the fill generates; and a GROUND
/// argument runs no fill, which would walk the value the `check` walked.
///
/// A SORT'S OWN `fill` CLAUSES GET NOTHING: they are the generator, and their bound is the
/// column type a citation reads — a goal generated from it would run them again
/// (060-typedomains §0). A WRITTEN domain keeps the conformance check it always had.
///
/// THE POPULATION IS EXACTLY THE CLAUSES THE LOADER LET KEEP A BOUND: a directional equation
/// keeps WI-582's match-time reader (`apply_eq_rules`) and is skipped; everything else with
/// a bound is a RELATIONAL head, including a body-less one — `rule p(?x: T) :- true` folds to
/// an empty body (§6.1) and is still a clause that answers — or a GUARDED `=` LAW, whose body
/// a proof from Γ runs when it takes the law as a premise (WI-20261117-V0RPW).
pub(super) fn install_typed_head_domain_goals(kb: &mut KnowledgeBase) {
    let (Some(dom_sym), Some(guard_sym), Some(check_sym)) = (
        kb.try_resolve_symbol(TYPE_DOMAIN_GOAL),
        kb.try_resolve_symbol(TYPE_DOMAIN_GUARD),
        kb.try_resolve_symbol(APPLY_CHECK_GOAL),
    ) else {
        return; // builtins not registered — nothing to generate against
    };
    let pass = typed_head_domain_pass(kb);
    for rid in kb.live_rule_ids() {
        if kb.rule_type_bounds(rid).is_empty() {
            continue;
        }
        if kb.is_directional_equation(rid) {
            continue;
        }
        // WI-20260908-PW9A0 — THE POPULATION ABOVE IS A COUPLING, SO ASSERT IT: an
        // equation that is not a directional one is no relational head, and a goal
        // generated for it would never run (WI-20260820-8RJK8: nothing evaluates a matched
        // equation's body). A backstop, unreachable while `load_rule`'s typed-pattern
        // refusal stands. Except a GUARDED `=` LAW (WI-20261117-V0RPW): a proof from Γ takes
        // it as a premise and runs its body, the bound's goal with it.
        debug_assert!(
            kb.is_guarded_eq_law(rid)
                || !kb
                    .rule_head_value(rid)
                    .head(kb)
                    .functor_sym()
                    .is_some_and(|f| kb.is_equality_connective_functor(f)),
            "install_typed_head_domain_goals reached an EQUATIONAL head: the loader's \
             typed-pattern refusal admitted a bound whose generated goal cannot run, \
             because nothing evaluates a matched equation's body (WI-20260820-8RJK8)",
        );
        // A clause the load makes for a sort's domain has no typed column; a written domain's
        // own clause keeps its guard and is its own generator.
        let own_domain = own_domain_code(kb, rid);
        if own_domain == Some(crate::kb::WrittenIn::Made) {
            continue;
        }
        let written_domain = own_domain.is_some();
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        // IDEMPOTENT by provenance: a second run finds its own stamp and stops. The typer is
        // not guaranteed to run once per KB, and generating twice would fill twice.
        if body.iter().any(|n| n.synthesized_by() == Some(pass)) {
            continue;
        }
        // The provenance anchor is the clause's first body goal where it has one; a
        // body-less clause (`:- true`) has none, so its head span stands in.
        let anchor = match (body.first(), kb.rule_head_span(rid)) {
            (Some(n), _) => Rc::clone(n),
            (None, Some(span)) => {
                NodeOccurrence::new_expr(Expr::Bottom, span, Some(kb.rule_domain(rid)))
            }
            // A panic in every build (WI-20261221-0H36M): a type bound is installed only
            // by the loader, which has the clause's head span, and by `fill_derive`, which
            // copies its source clause's (`install_rule_type_bounds` is `pub(crate)`, so no
            // host installs one); a clause with a bound and no span is that broken.
            (None, None) => {
                panic!("a type bound on a body-less clause with no source head span");
            }
        };
        let bounds: Vec<(u32, Value)> = kb.rule_type_bounds(rid).to_vec();
        let owner = anchor.owner;
        let mut prepended: Vec<Rc<NodeOccurrence>> = Vec::new();
        let mut appended: Vec<Rc<NodeOccurrence>> = Vec::new();
        // 077 S3.3 — the clause's parameter reads, one per type variable its columns' fills
        // read, shared by every column that names it: `(variable's slot, the read's out)`.
        let mut params: Vec<(u32, u32)> = Vec::new();
        let mut param_reads: Vec<Rc<NodeOccurrence>> = Vec::new();
        // The columns that a `fill` alone is added for, each with its type: filled below, once
        // every column that reads `SortDomain` has its reads.
        let mut untested: Vec<(u32, TermId)> = Vec::new();
        for (db_index, bound) in bounds {
            // 077 S3b step 5 — a column the clause's typing typed at a type with no variable:
            // the `check` in front, and no guard and no fill.
            let check_only = kb.is_check_only_bound(rid, db_index);
            // The goals added here are the rule's own, and a rule reads the type a bound
            // stands for: its term, with no name it was written by.
            let bound_tid = crate::kb::node_occurrence::value_to_term(kb, &bound)
                .expect("a rule head's bound is a type, which has a term");
            // A bound written with an ALIAS has its target's domain (`dealias_type`).
            let bound_tid = dealias_type(kb, bound_tid);
            // 077 S3b.6b++ (decided with the user 2026-12-14) — a column at a type checked only
            // at load gets no test: no guard, no `check`. The typer refused at
            // load what is not of the type (`typer_only_type`). Its `fill` gives no value, and a
            // variable with none waits there (proposal 077.1 §1).
            if typer_only_type(kb, &bound) {
                if !written_domain {
                    untested.push((db_index, bound_tid));
                }
                continue;
            }
            // `?x` rides as the SAME DeBruijn index the bound is keyed by
            // (`install_rule_type_bounds` stores `len - 1 - position`), so the goal names
            // the head variable itself and the rule's arity is unchanged.
            let var =
                || NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(db_index)), anchor.span, owner);
            // The bound rides as the interned type term the loader resolved, in a `Spliced`
            // leaf (`Value::carried` cancels the wrapper at the resolver).
            let ty = || {
                NodeOccurrence::new_expr(Expr::Spliced(Value::term(bound_tid)), anchor.span, owner)
            };
            let goal = |functor: Symbol, pos_args: Vec<Rc<NodeOccurrence>>| {
                NodeOccurrence::synthesized_call(
                    functor,
                    pos_args,
                    Vec::new(),
                    Rc::clone(&anchor),
                    pass,
                    owner,
                )
            };
            // What fills the bound, or `None` where only the conformance check can stand: a
            // WRITTEN domain's own clause (it IS the generator), a type with no domain, or a
            // KB that never declared `SortDomain` — the check then still guards the bound.
            // A column under a guard fills as any typed column does (077 S3.5, decided
            // 2026-12-06; 060.1 §9 item 6): its `SortDomain` is implicit beside the guard's
            // requirement, and a citation passes both. A `SortDomain` guard is that domain
            // (077 S3.3).
            let fill: Option<Vec<Rc<NodeOccurrence>>> = if written_domain || !bound_is_fillable(kb, bound_tid) {
                None
            } else if term_mentions_var(kb, bound_tid) {
                // 077 S3.3 (060.1 §9 item 4) — the column's dictionary, built here from the
                // dictionaries its type variables' reads bind, which a citation passes.
                let built = column_domain_dictionary(
                    kb,
                    rid,
                    bound_tid,
                    &mut params,
                    &mut param_reads,
                    &anchor,
                    pass,
                    owner,
                );
                implicit_domain_goals(kb, rid, db_index, bound_tid, built, &anchor, pass, owner)
                    .map(Vec::from)
            } else {
                // WI-20261124-YFD7F S1 — A GROUND bound gets the read too, so a caller can
                // route to every typed column, and its fill reads the dictionary built HERE,
                // where no caller hands one: no type is handed to the run time to fill.
                ground_domain_dictionary(kb, bound_tid, crate::kb::fill_derive::DomainMember::Check).and_then(|dict| {
                    implicit_domain_goals(kb, rid, db_index, dict, None, &anchor, pass, owner)
                        .map(Vec::from)
                })
            };
            // The fill APPENDED, and the guard in front of the body (see the doc above); a bound
            // with no fill keeps the waiting conformance check, which is all it has.
            match fill {
                Some(goals) => {
                    // 077 S3b step 4 — the deep `check` beside the guard, through the dictionary
                    // the fill runs through: the fill's own operands, each a node of its own. The
                    // open keeps one of the two (see the doc above).
                    let Some(Expr::Apply { pos_args, .. }) = goals[0].as_expr() else {
                        unreachable!("a typed column's fill is an application");
                    };
                    let operands = pos_args
                        .iter()
                        .map(|a| {
                            let e = a.as_expr().expect("a fill's operand is an expression").clone();
                            NodeOccurrence::new_expr(e, a.span, a.owner)
                        })
                        .collect();
                    if check_only {
                        // The read stays, after the body: the check's operands name its `out`,
                        // and a trusted call binds it as it binds a fill's.
                        let [_fill, read] = <[Rc<NodeOccurrence>; 2]>::try_from(goals)
                            .unwrap_or_else(|_| unreachable!("a typed column's goals are its fill and its read"));
                        prepended.push(goal(check_sym, operands));
                        appended.push(read);
                    } else {
                        prepended.push(goal(guard_sym, vec![var(), ty()]));
                        prepended.push(goal(check_sym, operands));
                        appended.extend(goals);
                    }
                }
                None => {
                    assert!(!check_only, "a check-only column's type has a domain: the rule typer asked");
                    prepended.push(goal(dom_sym, vec![var(), ty()]));
                    if !written_domain {
                        untested.push((db_index, bound_tid));
                    }
                }
            }
        }
        for (db_index, bound) in untested {
            appended.extend(untested_column_fill(
                kb,
                rid,
                db_index,
                bound,
                &mut params,
                &mut param_reads,
                &anchor,
                pass,
                owner,
            ));
        }
        // The parameter reads after the fills: each runs as no goal
        // (`resolve::is_routing_only_read`), and its place is its slot in the layout.
        appended.extend(param_reads);
        kb.prepend_generated_body_goals(rid, prepended);
        kb.append_generated_body_goals(rid, appended);
    }
}

/// The label of the `fill` goal of a typed column whose type provides no `SortDomain`, or is
/// checked only at load: `apply_domain(D, ?x, untested: true)`, `D` its type's `SortDomainFill`
/// dictionary (proposal 077.1 §1). It gives values to a variable, and TESTS NOTHING: a value with
/// no part left open passes as it is (`KnowledgeBase::lower_apply_domain`), and what tests it is
/// the conformance check in front of the body. The `fill` of a column at a testable type runs
/// through the column's `SortDomain`, and is told from this one by its operands
/// ([`implicit_domain_goals`]).
pub(crate) const UNTESTED_COLUMN_LABEL: &str = "untested";

/// Proposal 077.1 §1, §4 — the `fill` goal of clause `rid`'s column `db_index` at `bound`, a type
/// that provides no `SortDomain` ([`UNTESTED_COLUMN_LABEL`]). The dictionary is built here, as
/// the clause's: a part with no type variable at load, and the part at a type variable from the
/// dictionary the clause is passed for it. That is the one the clause's columns at testable types
/// read (`params`), which holds the `SortDomainFill` too; where none reads one, a read of
/// `SortDomainFill` alone, so that a caller at a type that provides no `SortDomain` passes it, and
/// an operation writes `requires SortDomainFill[X]` for its own type parameter.
///
/// `None` where the type provides no `SortDomainFill`: a spec whose value is its provider, a type
/// the load refuses at a rule's variable, or a KB that declares no `SortDomain`.
#[allow(clippy::too_many_arguments)]
fn untested_column_fill(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    db_index: u32,
    bound: TermId,
    params: &mut Vec<(u32, u32)>,
    reads: &mut Vec<Rc<NodeOccurrence>>,
    anchor: &Rc<NodeOccurrence>,
    pass: crate::kb::occurrence::PassId,
    owner: Option<Symbol>,
) -> Option<Rc<NodeOccurrence>> {
    use crate::kb::fill_derive::DomainMember;
    if !type_provides(kb, bound, DomainMember::Fill) {
        return None;
    }
    let apply = kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?;
    let (fill_spec, check_spec) = (DomainMember::Fill.spec(kb)?, DomainMember::Check.spec(kb)?);
    let syms = ProjectionSyms::resolve(kb)?;
    // Which spec each type variable is read at, asked first with a stand-in for each: a written
    // domain's condition can ask `SortDomain` of one.
    let mut asked: Vec<(u32, DomainMember)> = Vec::new();
    let mut ground = |kb: &mut KnowledgeBase, ty: TermId, want: DomainMember| {
        let spec = want.spec(kb)?;
        ground_part_dictionary(kb, &syms, spec, ty)
    };
    domain_dictionary_at(
        kb,
        &syms,
        DomainMember::Fill,
        bound,
        &mut |kb, v, want| match v {
            Var::DeBruijn(p) => {
                asked.push((p, want));
                Some(kb.alloc(Term::Var(v)))
            }
            _ => None,
        },
        &mut ground,
    )?;
    // The clause's dictionary of each, with the spec it is of.
    let mut held: Vec<(u32, u32, DomainMember)> = params.iter().map(|&(p, d)| (p, d, DomainMember::Check)).collect();
    held.extend(reads.iter().filter_map(|read| fill_param_read(kb, read)));
    asked.sort_by_key(|&(p, want)| (p, want == DomainMember::Fill));
    for (p, want) in asked {
        if held.iter().any(|&(q, _, of)| q == p && (of == DomainMember::Check || of == want)) {
            continue;
        }
        let spec = if want == DomainMember::Check { check_spec } else { fill_spec };
        let (d, read) = domain_param_read(kb, rid, spec, p, anchor, pass, owner)?;
        if want == DomainMember::Check {
            params.push((p, d));
        }
        held.push((p, d, want));
        reads.push(read);
    }
    let dict = domain_dictionary_at(
        kb,
        &syms,
        DomainMember::Fill,
        bound,
        &mut |kb, v, want| {
            let Var::DeBruijn(p) = v else { return None };
            // The one of `want`'s spec, or the `SortDomain` one that holds it.
            let (_, d, of) = held
                .iter()
                .find(|&&(q, _, of)| q == p && of == want)
                .or_else(|| held.iter().find(|&&(q, _, of)| q == p && of == DomainMember::Check))
                .copied()?;
            let d = kb.alloc(Term::Var(Var::DeBruijn(d)));
            domain_evidence_as(kb, d, of, want)
        },
        &mut ground,
    )?;
    let node = |e: Expr| NodeOccurrence::new_expr(e, anchor.span, owner);
    let label = kb.intern(UNTESTED_COLUMN_LABEL);
    Some(NodeOccurrence::synthesized_call(
        apply,
        vec![node(Expr::Spliced(Value::term(dict))), node(Expr::Var(Var::DeBruijn(db_index)))],
        vec![(label, node(Expr::Const(Literal::Bool(true))))],
        Rc::clone(anchor),
        pass,
        owner,
    ))
}

/// A clause's parameter read of `SortDomainFill` ([`domain_param_read`]), as
/// [`untested_column_fill`] holds one: the type variable, the read's `out`, and the spec. `None`
/// for a read of `SortDomain`.
fn fill_param_read(
    kb: &KnowledgeBase,
    read: &Rc<NodeOccurrence>,
) -> Option<(u32, u32, crate::kb::fill_derive::DomainMember)> {
    let p = domain_param_read_slot(kb, read)?;
    if domain_param_read_member(kb, read) != crate::kb::fill_derive::DomainMember::Fill {
        return None;
    }
    let fd = find_dictionary_symbol(kb)?;
    match requirement_read_out(kb, fd, read)?.as_expr()? {
        Expr::Var(Var::DeBruijn(d)) => Some((p, *d, crate::kb::fill_derive::DomainMember::Fill)),
        _ => None,
    }
}

/// Proposal 077 S3.3 (060.1 §9 items 4 and 6) — the `SortDomain` dictionary of the typed column
/// bound `bound` of clause `rid`, built at load from the dictionary of each type variable the
/// bound names: the variable a PARAMETER READ of the clause binds, which a citation passes
/// (`find_dictionary(SortDomain[T = ?#p], SortDomain, ?#p, out: ?#d, domain_param: true)`).
/// One read per variable, shared by every column of the clause (`params`); a read made here is
/// pushed to `reads`, and the frame grows by its `out`.
///
/// `None` where a part of the bound has no domain to build ([`domain_dictionary_over`]): its fill
/// keeps reading the type, and no read is made for it.
#[allow(clippy::too_many_arguments)]
fn column_domain_dictionary(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    bound: TermId,
    params: &mut Vec<(u32, u32)>,
    reads: &mut Vec<Rc<NodeOccurrence>>,
    anchor: &Rc<NodeOccurrence>,
    pass: crate::kb::occurrence::PassId,
    owner: Option<Symbol>,
) -> Option<TermId> {
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    let syms = ProjectionSyms::resolve(kb)?;
    let mut ground = |kb: &mut KnowledgeBase, ty: TermId| ground_part_dictionary(kb, &syms, spec, ty);
    // First with a stand-in for each variable: a bound with a part no domain is built for makes
    // no read.
    let mut named: Vec<u32> = Vec::new();
    domain_dictionary_over(
        kb,
        &syms,
        spec,
        bound,
        &mut |kb, v| match v {
            Var::DeBruijn(p) => {
                named.push(p);
                Some(kb.alloc(Term::Var(v)))
            }
            _ => None,
        },
        &mut ground,
    )?;
    for p in named {
        if params.iter().any(|(q, _)| *q == p) {
            continue;
        }
        let (d, read) = domain_param_read(kb, rid, spec, p, anchor, pass, owner)?;
        params.push((p, d));
        reads.push(read);
    }
    domain_dictionary_over(
        kb,
        &syms,
        spec,
        bound,
        &mut |kb, v| match v {
            Var::DeBruijn(p) => {
                let (_, d) = params.iter().find(|(q, _)| *q == p)?;
                Some(kb.alloc(Term::Var(Var::DeBruijn(*d))))
            }
            _ => None,
        },
        &mut ground,
    )
}

/// The `SortDomain` dictionary of a GROUND part of a bound, as a citation's at that type is built
/// ([`sort_domain_route`]); `None` where it has none.
pub(super) fn ground_part_dictionary(kb: &mut KnowledgeBase, syms: &ProjectionSyms, spec: Symbol, ty: TermId) -> Option<TermId> {
    let (dict, misfits) = ground_sort_domain_route(kb, syms, spec, ty);
    dict.filter(|_| misfits == 0)
}

/// [`sort_domain_route`] at the GROUND type `ty`, as it is built at load — no frame chain, no
/// rigids, no σ: what it builds, and how many misfits it met.
fn ground_sort_domain_route(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    spec: Symbol,
    ty: TermId,
) -> (Option<TermId>, usize) {
    let mut misfits = Vec::new();
    let dict = sort_domain_route(
        kb,
        &DictChain::empty(),
        &[],
        &Substitution::new(),
        spec,
        &Value::term(ty),
        syms,
        &mut misfits,
    );
    (dict, misfits.len())
}

/// Proposal 077 S3.3 — the `SortDomain` dictionary of the type `ty`, built as a citation's at a
/// concrete type is ([`sort_domain_route`]): a sort's chain slots, then one dictionary per
/// condition its domain reads; a tuple's components under its labels; an alias its target's. The
/// dictionary of each VARIABLE is `at_var`'s, and of each GROUND part `at_ground`'s — for a rule's
/// clause, the variable its parameter read binds and the part built at load; for a citation, what
/// the citation passes there. `None` where a part has no domain to build, or a closure gives
/// none.
///
/// Proposal 077.1 — `spec` is `SortDomainFill` or `SortDomain`, and the two closures give the
/// dictionary OF THAT SPEC. A `SortDomain` dictionary holds the type's `SortDomainFill`
/// dictionary in the first slot of its chain, and a block's condition may ask the other spec
/// than its provision's; each such part is built here too ([`domain_dictionary_as`]).
pub(super) fn domain_dictionary_over(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    spec: Symbol,
    ty: TermId,
    at_var: &mut dyn FnMut(&mut KnowledgeBase, Var) -> Option<TermId>,
    at_ground: &mut dyn FnMut(&mut KnowledgeBase, TermId) -> Option<TermId>,
) -> Option<TermId> {
    let given = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .expect("a dictionary of a domain is asked of `SortDomainFill` or of `SortDomain`");
    domain_dictionary_at(
        kb,
        syms,
        given,
        ty,
        &mut |kb, v, want| {
            let dict = at_var(kb, v)?;
            domain_evidence_as(kb, dict, given, want)
        },
        &mut |kb, ty, want| {
            let dict = at_ground(kb, ty)?;
            domain_evidence_as(kb, dict, given, want)
        },
    )
}

/// The evidence `dict` of `given`'s spec, as the evidence of `want`'s at the same type. The same
/// spec: itself. `SortDomainFill` out of `SortDomain`: `__domain_fill(dict)`, the
/// `SortDomainFill` evidence that a `SortDomain` evidence holds (`fill_derive::DOMAIN_FILL_OF`).
/// The other way there is nothing to build from — a `SortDomainFill` dictionary holds no
/// `SortDomain` one — and the answer is `None`.
pub(super) fn domain_evidence_as(
    kb: &mut KnowledgeBase,
    dict: TermId,
    given: crate::kb::fill_derive::DomainMember,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<TermId> {
    use crate::kb::fill_derive::DomainMember;
    match (given, want) {
        _ if given == want => Some(dict),
        (DomainMember::Check, DomainMember::Fill) => {
            let fill_of = kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_FILL_OF)?;
            Some(kb.alloc(Term::Fn {
                functor: fill_of,
                pos_args: SmallVec::from_elem(dict, 1),
                named_args: SmallVec::new(),
            }))
        }
        _ => None,
    }
}

/// [`domain_dictionary_over`] with closures that are told WHICH spec's dictionary a part is
/// asked as: the dictionary of `want`'s spec at `ty`, where `at_var` gives the dictionary of a
/// variable and `at_ground` that of a part with no variable, each of the spec the third argument
/// names. The top is asked as `want`; a part below it as the layout of the sort around it says
/// (`DomainLayout::condition_members`), and the first slot of a `SortDomain` dictionary as
/// `SortDomainFill`.
pub(super) fn domain_dictionary_at(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    want: crate::kb::fill_derive::DomainMember,
    ty: TermId,
    at_var: &mut dyn FnMut(&mut KnowledgeBase, Var, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
    at_ground: &mut dyn FnMut(&mut KnowledgeBase, TermId, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
) -> Option<TermId> {
    domain_dictionary_in(kb, syms, want, ty, at_var, at_ground, &mut BuiltDomains::default())
}

/// [`domain_dictionary_at`] at a part of the type it was asked at: each dictionary of one walk is
/// built once ([`sort_domain_route`] says why), `built` holding those the walk has.
fn domain_dictionary_in(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    want: crate::kb::fill_derive::DomainMember,
    ty: TermId,
    at_var: &mut dyn FnMut(&mut KnowledgeBase, Var, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
    at_ground: &mut dyn FnMut(&mut KnowledgeBase, TermId, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
    built: &mut BuiltDomains,
) -> Option<TermId> {
    if let Some(done) = built.get(&(ty, want)) {
        return *done;
    }
    let dictionary = domain_dictionary_once(kb, syms, want, ty, at_var, at_ground, built);
    built.insert((ty, want), dictionary);
    dictionary
}

/// The dictionary itself, its parts through [`domain_dictionary_in`].
fn domain_dictionary_once(
    kb: &mut KnowledgeBase,
    syms: &ProjectionSyms,
    want: crate::kb::fill_derive::DomainMember,
    ty: TermId,
    at_var: &mut dyn FnMut(&mut KnowledgeBase, Var, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
    at_ground: &mut dyn FnMut(&mut KnowledgeBase, TermId, crate::kb::fill_derive::DomainMember) -> Option<TermId>,
    built: &mut BuiltDomains,
) -> Option<TermId> {
    use crate::kb::fill_derive::DomainMember;
    let spec = want.spec(kb)?;
    if let Term::Var(v) = kb.get_term(ty) {
        let v = *v;
        return at_var(kb, v, want);
    }
    if !term_mentions_var(kb, ty) {
        return at_ground(kb, ty, want);
    }
    if let Some(fields) = schema_fields(kb, &Value::term(ty)) {
        let named_tuple = kb.named_tuple_sort()?;
        let mut subs: Vec<TermId> = Vec::with_capacity(fields.len());
        for (_, component) in &fields {
            let component = crate::kb::node_occurrence::value_to_term(kb, component).ok()?;
            subs.push(domain_dictionary_in(kb, syms, want, component, at_var, at_ground, built)?);
        }
        let labels: Vec<Symbol> = fields.iter().map(|(label, _)| *label).collect();
        let chain_slots = domain_chain_slots(kb, want, &mut |kb, _| {
            domain_dictionary_in(kb, syms, DomainMember::Fill, ty, at_var, at_ground, built)
        })?;
        return tuple_domain_dictionary_term(kb, syms, spec, named_tuple, chain_slots, &subs, &labels);
    }
    // 077 S3b.6b++ — an arrow's provider is `Function`'s at the application it is, and a closed
    // effect row's holds one provider per label ([`sort_domain_route`]).
    if let Some(applied) = arrow_as_function_term(kb, ty) {
        return domain_dictionary_in(kb, syms, want, applied, at_var, at_ground, built);
    }
    match effect_row_of(kb, &ty) {
        Some(EffectRow::Closed(labels)) => {
            if labels.iter().any(|label| effect_leaves_a_parameter_open(kb, label)) {
                return None;
            }
            let rows = effects_rows_sym(kb)?;
            let mut subs = domain_chain_slots(kb, want, &mut |kb, _| {
                domain_dictionary_in(kb, syms, DomainMember::Fill, ty, at_var, at_ground, built)
            })?;
            for label in &labels {
                let label = crate::kb::node_occurrence::value_to_term(kb, label).ok()?;
                subs.push(domain_dictionary_in(kb, syms, want, label, at_var, at_ground, built)?);
            }
            let ops = evidence_ops(kb, rows, spec);
            return Some(build_dictionary_term(kb, syms, rows, &subs, &ops));
        }
        // A row that is one row variable is that variable.
        Some(EffectRow::Tail(var)) => return domain_dictionary_in(kb, syms, want, var, at_var, at_ground, built),
        Some(EffectRow::Open) => return None,
        None => {}
    }
    let head = type_term_head_sym(kb, ty)?;
    let Some(entry) = crate::kb::fill_derive::domain_layout(kb, head, want) else {
        // A TYPE ALIAS has its target's domain (`dealias_type`); a bare name is the only form
        // one takes.
        let bare = kb.alloc(Term::Ref(head));
        let target = dealias_type(kb, bare);
        return if target == bare {
            None
        } else {
            domain_dictionary_in(kb, syms, want, target, at_var, at_ground, built)
        };
    };
    let head = kb.canonical_sort_sym(head);
    // PADDING, as [`sort_domain_route`]'s: no claim about a spec, so no operations.
    let mut subs: Vec<TermId> = (0..entry.sub_offset)
        .map(|_| build_dictionary_term(kb, syms, head, &[], &DictionaryOps::none()))
        .collect();
    // 077 S3b.6b++ — a named requirement's slot holds the provider its binder names
    // ([`named_requirement_route`]), pinned with nothing held: this type has a variable, and one
    // with none is built at `at_ground`'s chain. Where the binder's argument has a variable, the
    // provider it names is not known here, and the slot holds the unwritten mark, as the type
    // read off it leaves `O` unwritten.
    // THE SPEC'S OWN CHAIN, as [`sort_domain_route`] builds it: a `SortDomain` dictionary holds
    // the type's `SortDomainFill` dictionary in the first slot (proposal 077.1).
    let chain_slots = domain_chain_slots(kb, want, &mut |kb, _| {
        domain_dictionary_in(kb, syms, DomainMember::Fill, ty, at_var, at_ground, built)
    })?;
    for (slot, held) in subs.iter_mut().zip(chain_slots) {
        *slot = held;
    }
    for (key, slot, requirement) in sort_domain_binder_slots(kb, head, want) {
        let at = Value::term(ty);
        let open = at
            .named_field(kb, kb.local_name_of(key))
            .map(|a| a.as_term_id().expect("a field of a type term is a term"))
            .is_some_and(|a| term_mentions_var(kb, a));
        subs[slot] = if open {
            let unwritten = kb.type_value_unwritten();
            build_dictionary_term(kb, syms, unwritten, &[], &DictionaryOps::none())
        } else {
            let mut misfits = Vec::new();
            named_requirement_route(
                kb,
                &DictChain::empty(),
                &[],
                &Substitution::new(),
                head,
                &at,
                &requirement,
                key,
                syms,
                &mut misfits,
            )?
        };
    }
    for (k, &j) in entry.conditions.iter().enumerate() {
        // 077 S3b.6b++ — an unwritten parameter holds the unwritten mark ([`sort_domain_route`]).
        let Some(arg) = crate::kb::fill_derive::condition_arg_term(kb, ty, &entry.params[j]) else {
            let unwritten = kb.type_value_unwritten();
            subs.push(build_dictionary_term(kb, syms, unwritten, &[], &DictionaryOps::none()));
            continue;
        };
        // At the condition's own spec.
        subs.push(domain_dictionary_in(kb, syms, entry.condition_members[k], arg, at_var, at_ground, built)?);
    }
    let ops = evidence_ops(kb, head, spec);
    Some(build_dictionary_term(kb, syms, head, &subs, &ops))
}

/// Proposal 077 S3.3 — clause `rid`'s PARAMETER READ of `SortDomain` at its type variable `p`:
/// `find_dictionary(SortDomain[T = ?#p], SortDomain, ?#p, out: ?#d, domain_param: true)`, and
/// `d`, the new clause variable its `out` is. What a citation passes the variable's dictionary
/// in: at a concrete type the dictionary built at load, at the caller's own parameter the
/// caller's read of it, at a parameter the citation's argument is at every instance of an
/// absence (060.1 §8.20). Unrouted, it binds nothing, and the fill reads its bound as the clause
/// fixed it, and faults where that is still open (`KnowledgeBase::lower_apply_domain`; 077 S3.5e
/// took away the read off the value).
///
/// Stamped by the typed-head pass, so it runs as no goal (`resolve::is_routing_only_read`) and
/// every reader of a clause's typed-head goals sees it as one; told from the column's own read by
/// its label ([`is_domain_param_read`]). Not a guard's read (no `carrier_type`): a guard's
/// routing refuses a goal that leaves its requirement unsupplied, and this one, in S3.3, is
/// refused nowhere.
pub(super) fn domain_param_read(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    spec: Symbol,
    p: u32,
    anchor: &Rc<NodeOccurrence>,
    pass: crate::kb::occurrence::PassId,
    owner: Option<Symbol>,
) -> Option<(u32, Rc<NodeOccurrence>)> {
    let fd = find_dictionary_symbol(kb)?;
    let instance = carrier_instance(kb, spec, p)?;
    let out_label = kb.intern(REQUIREMENT_OUT_LABEL);
    let param_label = kb.intern(REQUIREMENT_DOMAIN_PARAM_LABEL);
    let name = kb.intern("domain");
    let d = kb.fresh_var(name);
    let d_index = kb.prepend_rule_frame_var(rid, d);
    let span = anchor.span;
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let read = NodeOccurrence::synthesized_call(
        fd,
        vec![
            node(Expr::Spliced(Value::term(instance))),
            node(Expr::Ref(spec)),
            node(Expr::Var(Var::DeBruijn(p))),
        ],
        vec![
            (out_label, node(Expr::Var(Var::DeBruijn(d_index)))),
            (param_label, node(Expr::Const(Literal::Bool(true)))),
        ],
        Rc::clone(anchor),
        pass,
        owner,
    );
    Some((d_index, read))
}

/// Proposal 077 S3.3 — the type variable whose `SortDomain` `read` is a typed column's PARAMETER
/// READ of ([`domain_param_read`]), by its frame slot in a stored body, or `None` for any other
/// read. By provenance and by label: an author's own `find_dictionary` is never one.
pub(crate) fn domain_param_read_slot(kb: &KnowledgeBase, read: &NodeOccurrence) -> Option<u32> {
    if !is_domain_param_read(kb, read) {
        return None;
    }
    let Some(Expr::Apply { pos_args, .. }) = read.as_expr() else {
        return None;
    };
    match pos_args.get(2)?.as_expr()? {
        Expr::Var(Var::DeBruijn(p)) => Some(*p),
        _ => None,
    }
}

/// Which spec the parameter read `read` reads its type variable's dictionary of
/// ([`domain_param_read`]): `SortDomain`, for a column at a type a value is tested at, or
/// `SortDomainFill`, for one that a `fill` alone is added for ([`untested_column_fill`]).
pub(crate) fn domain_param_read_member(
    kb: &KnowledgeBase,
    read: &NodeOccurrence,
) -> crate::kb::fill_derive::DomainMember {
    let Some(Expr::Apply { pos_args, .. }) = read.as_expr() else {
        unreachable!("a parameter read is an application");
    };
    match pos_args.get(1).and_then(|spec| spec.as_expr()) {
        Some(Expr::Ref(spec)) => crate::kb::fill_derive::DomainMember::of_spec(kb, *spec)
            .expect("a parameter read is of `SortDomainFill` or of `SortDomain`"),
        _ => unreachable!("a parameter read names its spec"),
    }
}

/// Is `read` a typed column's PARAMETER READ ([`domain_param_read`]), stored or opened?
pub(crate) fn is_domain_param_read(kb: &KnowledgeBase, read: &NodeOccurrence) -> bool {
    is_typed_head_domain_goal(kb, read)
        && matches!(
            read.as_expr(),
            Some(Expr::Apply { named_args, .. })
                if named_args.iter().any(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_DOMAIN_PARAM_LABEL)
        )
}

/// The `fill` of a variable typed at the ground type `bound`, which has a domain: through the
/// dictionary built at load ([`ground_domain_dictionary`]), by `apply_domain`, the one dispatch
/// every fill takes (WI-20261115-YR3N7, which added at the call the case of a value of a
/// refining sort; proposal 074 stage 5 removed it, no sort refining one with constructors).
/// `None` where the kernel has no `apply_domain` to call or no dictionary to build.
fn ground_fill_goals(
    kb: &mut KnowledgeBase,
    bound: TermId,
    var: &dyn Fn() -> Rc<NodeOccurrence>,
    span: crate::span::SourceSpan,
    goal: &dyn Fn(Symbol, Vec<Rc<NodeOccurrence>>) -> Rc<NodeOccurrence>,
) -> Option<Vec<Rc<NodeOccurrence>>> {
    let apply = kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?;
    // The two-operand `apply_domain` is handed `SortDomainFill` evidence (proposal 077.1).
    let dict = ground_domain_dictionary(kb, bound, crate::kb::fill_derive::DomainMember::Fill)?;
    let dict = NodeOccurrence::new_expr(Expr::Spliced(Value::term(dict)), span, None);
    Some(vec![goal(apply, vec![dict, var()])])
}

/// WI-20261124-YFD7F S1 — the `SortDomain` dictionary of the ground type `bound`, which has a
/// domain, built at load from the table as a citation's is (`sort_domain_route`): a sort has
/// one domain, so nothing is chosen. `None` only in a KB that never loaded `SortDomain` or the
/// dictionary constructor, where nothing could fill the bound anyway.
///
/// A fillable ground bound always HAS one: its head has a domain and so does every condition it
/// writes ([`bound_is_fillable`]), and none is missing — [`bound_is_fillable`] admits a missing
/// condition argument, but the loader writes every parameter of a head's bound
/// (`load::expand_rule_head_bound_type_params`, a parameter left open is a variable, so the bound
/// is no ground one), a query's typed variable is refused where the expansion leaves one open
/// ([`typed_query_variable_goals`]), and an unwritten parameter with a default is read at its
/// default (`fill_derive::condition_arg`). MEASURED 2026-11-27: `Duo[Colour, Colour]`,
/// `Option[Hue]` through an alias, a list alias, a tuple and a query's `?x: Box` at a defaulted
/// `Box[T = Colour]` each build (`wi_yfd7f_trusted_columns_test`). So a route that builds none
/// is a fault of the table, and is reported as one rather than filled through the type instead.
///
/// Proposal 077.1 — of `member`'s spec: `SortDomain`'s, which a typed column reads, or
/// `SortDomainFill`'s, which a `fill` goal is handed.
pub(super) fn ground_domain_dictionary(
    kb: &mut KnowledgeBase,
    bound: TermId,
    member: crate::kb::fill_derive::DomainMember,
) -> Option<TermId> {
    debug_assert!(
        schema_fields(kb, &Value::term(bound)).is_some()
            || type_test_type(kb, &Value::term(bound)).is_some()
            || type_term_head_sym(kb, bound).is_some_and(|h| kb.fill_answer(h).is_some()),
        "a fillable bound is a tuple, an arrow or has a head with a domain",
    );
    let route = ground_domain_route(kb, bound, member)?;
    Some(route.unwrap_or_else(|misfits| {
        panic!(
            "a fillable ground bound `{}` has a dictionary of its domain at load ({misfits} misfit(s))",
            crate::persistence::print::TermPrinter::new(kb).print_term(bound),
        )
    }))
}

/// The dictionary of `member`'s spec at the ground bound `bound`, built at load; `Err` with the
/// number of misfits where no route builds one, and `None` where the knowledge base has no
/// such spec.
fn ground_domain_route(
    kb: &mut KnowledgeBase,
    bound: TermId,
    member: crate::kb::fill_derive::DomainMember,
) -> Option<Result<TermId, usize>> {
    let spec = member.spec(kb)?;
    let syms = ProjectionSyms::resolve(kb)?;
    let (dict, misfits) = ground_sort_domain_route(kb, &syms, spec, bound);
    Some(dict.ok_or(misfits))
}

/// The goals a query's typed variable `?x: T` adds (proposal 010.1 §3.1): the ones a typed rule
/// head's bound adds ([`install_typed_head_domain_goals`], 060 §2.3). The first goes in front
/// of the query's goals: the conformance guard where `T` has a domain to fill, the waiting
/// conformance check where it has none. The rest go after them: `T`'s `fill`. A type that
/// leaves a parameter unwritten is refused, its domain being a requirement at an open type that
/// a query has no caller to pass.
pub(crate) fn typed_query_variable_goals(
    kb: &mut KnowledgeBase,
    var: VarId,
    bound: TermId,
    // The goal the variable is written in: each goal added is synthesized from it, under
    // [`typed_query_variable_pass`], so the query's typing finds the variable it types.
    from: &Rc<NodeOccurrence>,
) -> Result<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>), String> {
    let span = from.span;
    let pass = typed_query_variable_pass(kb);
    let (Some(dom_sym), Some(guard_sym)) = (
        kb.try_resolve_symbol(TYPE_DOMAIN_GOAL),
        kb.try_resolve_symbol(TYPE_DOMAIN_GUARD),
    ) else {
        return Err("a typed query variable needs the kernel's domain goals, which this KB \
                    has not loaded"
            .to_string());
    };
    let bound = dealias_type(kb, bound);
    // 077 S4, step 6d of S3b — a type written with a type constructor is the type it reduces to
    // ([`written_bound_reduced`]), here as at a rule head's column: the goals below are built
    // from it, and the query's typing reads it off them ([`typed_query_variable_of`]).
    let owner = kb.global_scope().owner();
    let bound = match written_bound_reduced(kb, bound, owner, span) {
        Ok(reduced) => reduced.unwrap_or(bound),
        // The reduction's own fault, which no query causes: the query is refused with it.
        Err(fault) => return Err(fault.to_load_error(kb).to_string()),
    };
    // A spec over its parameter is no value's type (WI-20261006-8DXVK), nor is a sort with a
    // dictionary and no parameter (074 stage 3): a rule's variable typed at one is refused at
    // load (`provision::check_rule_sort_uses`), and a query's is refused here, for the same
    // reason. MEASURED before (077 S3b step 2): `mixed(?x: Marker)` over `fact mixed(1)` and `fact
    // mixed("a")` reached the kernel's test at run time, which warned and answered both values,
    // each on a residual `domain(…, Marker)`.
    let spec_as_type = match parameter_spec_written_as_type(kb, &TermIdView(bound)) {
        Some((spec, param)) => Some((spec, Some(param))),
        None => parameterless_spec_written_as_type(kb, &TermIdView(bound)).map(|spec| (spec, None)),
    };
    if let Some((spec, param)) = spec_as_type {
        let var_name = kb.local_name_of(var.name()).to_owned();
        let spec = kb.qualified_name_of(spec).to_owned();
        let why = match param {
            Some(param) => {
                let param = short_name_of(kb.local_name_of(param)).to_owned();
                format!(
                    "a spec over its parameter `{param}`: a value whose sort provides it is the \
                     `{param}` of a `{spec}`, not a `{spec}`"
                )
            }
            None => "a sort with a dictionary and no parameter: a value typed at it is its \
                     provider, and a value whose sort provides it is not one"
                .to_string(),
        };
        return Err(format!(
            "the query's typed variable `?{var_name}` is typed `{spec}`, {why}, so nothing \
             matches; type it at the provider's own sort"
        ));
    }
    let expanded = crate::kb::load::expand_unwritten_type_params(kb, bound);
    if term_mentions_var(kb, expanded) {
        return Err(format!(
            "the query's typed variable `?{}: {}` leaves a type parameter unwritten: its domain \
             is a requirement at an open type, and a query has no caller to pass it; write the \
             type in full",
            kb.local_name_of(var.name()),
            crate::persistence::print::TermPrinter::new(kb).print_term(bound),
        ));
    }
    let var_occ = || NodeOccurrence::new_expr(Expr::Var(Var::Global(var)), span, None);
    let ty = || NodeOccurrence::new_expr(Expr::Spliced(Value::term(bound)), span, None);
    let goal = |functor: Symbol, pos_args: Vec<Rc<NodeOccurrence>>| {
        NodeOccurrence::synthesized_call(
            functor,
            pos_args,
            Vec::new(),
            Rc::clone(from),
            pass,
            None,
        )
    };
    if bound_is_fillable(kb, bound) {
        if let Some(fill) = ground_fill_goals(kb, bound, &var_occ, span, &goal) {
            return Ok((goal(guard_sym, vec![var_occ(), ty()]), fill));
        }
    }
    // A type that provides no `SortDomain` has a `fill` all the same (proposal 077.1 §1), here as
    // at a rule head's column ([`untested_column_fill`]).
    let fill = if type_provides(kb, bound, crate::kb::fill_derive::DomainMember::Fill) {
        let label = kb.intern(UNTESTED_COLUMN_LABEL);
        let untested = |functor: Symbol, pos_args: Vec<Rc<NodeOccurrence>>| {
            let mark = NodeOccurrence::new_expr(Expr::Const(Literal::Bool(true)), span, None);
            NodeOccurrence::synthesized_call(functor, pos_args, vec![(label, mark)], Rc::clone(from), pass, None)
        };
        ground_fill_goals(kb, bound, &var_occ, span, &untested)
    } else {
        None
    };
    Ok((goal(dom_sym, vec![var_occ(), ty()]), fill.unwrap_or_default()))
}

/// The provenance of the goals a query's typed variable adds ([`typed_query_variable_goals`]).
pub(crate) fn typed_query_variable_pass(kb: &mut KnowledgeBase) -> crate::kb::occurrence::PassId {
    kb.register_pass("anthill.kernel.__typed_query_variable")
}

/// The typed variable a goal of [`typed_query_variable_goals`] checks, where `goal` is its
/// conformance guard or check: the variable, the type, and the goal it is written in.
pub(crate) fn typed_query_variable_of(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
) -> Option<(VarId, Value, Rc<NodeOccurrence>)> {
    if goal.synthesized_by() != Some(typed_query_variable_pass(kb)) {
        return None;
    }
    let (functor, pos_args, _) = goal.as_expr().and_then(expr_call_parts)?;
    let checks = [TYPE_DOMAIN_GUARD, TYPE_DOMAIN_GOAL]
        .iter()
        .any(|qn| kb.try_resolve_symbol(qn) == Some(functor));
    if !checks || pos_args.len() != 2 {
        return None;
    }
    let Some(Expr::Var(Var::Global(var))) = pos_args[0].as_expr() else {
        return None;
    };
    let Some(Expr::Spliced(bound)) = pos_args[1].as_expr() else {
        return None;
    };
    Some((*var, bound.clone(), Rc::clone(goal.synthesized_from()?)))
}

/// Where the domain whose own code clause `rid` is was written, where its head is a relation
/// of a sort's domain — its `fill`, its `check`, the cases behind that, the copy of a rule its
/// `fill` reaches (`KnowledgeBase::domain_code_written_in`): the clauses the typed-head pass and
/// [`install_inferred_column_bounds`] leave to the domain derivation. `None` for any other
/// clause. Read off the table of rule members; until 077 S4 step 6 the table of domains
/// answered it (`own_fill_kind`).
fn own_domain_code(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<crate::kb::WrittenIn> {
    kb.rule_head_value(rid)
        .head(kb)
        .functor_sym()
        .and_then(|f| kb.domain_code_written_in(f))
        .map(|(_, written_in)| written_in)
}

/// The binding key under which `v` stands in `t` (`T` in `Wrap[T = v]`), at any depth.
fn binding_key_of_var(kb: &KnowledgeBase, t: TermId, v: VarId) -> Option<Symbol> {
    let Term::Fn { named_args, pos_args, .. } = kb.get_term(t) else {
        return None;
    };
    for &(k, a) in named_args.iter() {
        if matches!(kb.get_term(a), Term::Var(Var::Global(x)) if x.raw() == v.raw()) {
            return Some(k);
        }
    }
    named_args
        .iter()
        .map(|&(_, a)| a)
        .chain(pos_args.iter().copied())
        .find_map(|a| binding_key_of_var(kb, a, v))
}

/// `t` with each sort application keyed as a written one is: the clause's typing keys a
/// binding by the parameter the sort declares, a written `Wrap[E = …]` by its short name
/// ([`crate::kb::fill_derive::DomainParam`]'s `key`), and the loader's expansion of a bound
/// reads the second — keyed by the first, `Wrap[E = e]` was taken to leave `E` out and came
/// back `Wrap[E = e, E = e2]`.
fn with_written_binding_keys(kb: &mut KnowledgeBase, t: TermId) -> TermId {
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(t).clone()
    else {
        return t;
    };
    let params = kb.domain_params_of(kb.canonical_sort_sym(functor)).unwrap_or_default();
    let pos: SmallVec<[TermId; 4]> = pos_args.iter().map(|&a| with_written_binding_keys(kb, a)).collect();
    let named: SmallVec<[(Symbol, TermId); 2]> = named_args
        .iter()
        .map(|&(k, a)| {
            let key = params.iter().find(|p| p.decl == k).map_or(k, |p| p.key);
            (key, with_written_binding_keys(kb, a))
        })
        .collect();
    if pos == pos_args && named == named_args {
        t
    } else {
        kb.alloc(Term::Fn {
            functor,
            pos_args: pos,
            named_args: named,
        })
    }
}

/// Does the bound's type provide `SortDomain` — can a value be TESTED at it, and a variable filled:
/// its sort provides it, and so does every argument its conditions read. A tuple can where each of
/// its components can. A variable counts: its domain is its parameter read's, which each citation
/// passes, under a guard or not (077 S3.5). A type that provides none — an opaque sort, an
/// interface type, a sort with a field at one — keeps the conformance check, and has a `fill`
/// alone ([`untested_column_fill`]).
pub(super) fn bound_is_fillable(kb: &mut KnowledgeBase, t: TermId) -> bool {
    type_provides(kb, t, crate::kb::fill_derive::DomainMember::Check)
}

/// Proposal 077.1 §1 — does the type `t` provide `want`'s spec, `SortDomainFill` or `SortDomain`:
/// is there a dictionary of it to build ([`domain_dictionary_at`]), a variable of `t` counting as
/// one that has it?
pub(super) fn type_provides(
    kb: &mut KnowledgeBase,
    t: TermId,
    want: crate::kb::fill_derive::DomainMember,
) -> bool {
    type_provides_in(kb, t, want, &mut HashMap::new())
}

/// [`type_provides`] at a part of the type it was asked at: each part is asked once of each spec,
/// as each dictionary of it is built once (`relation::sort_domain_route` says why).
fn type_provides_in(
    kb: &mut KnowledgeBase,
    t: TermId,
    want: crate::kb::fill_derive::DomainMember,
    asked: &mut HashMap<(TermId, crate::kb::fill_derive::DomainMember), bool>,
) -> bool {
    if let Some(&done) = asked.get(&(t, want)) {
        return done;
    }
    let provides = type_provides_once(kb, t, want, asked);
    asked.insert((t, want), provides);
    provides
}

fn type_provides_once(
    kb: &mut KnowledgeBase,
    t: TermId,
    want: crate::kb::fill_derive::DomainMember,
    asked: &mut HashMap<(TermId, crate::kb::fill_derive::DomainMember), bool>,
) -> bool {
    use crate::kb::fill_derive::DomainMember;
    // 077 S3b.6b++ — an arrow is `Function` applied, whose provider is built from its arguments'
    // as any sort's; a closed effect row's from its labels'. An open row has none.
    if let Some(applied) = arrow_as_function_term(kb, t) {
        return type_provides_in(kb, applied, want, asked);
    }
    match effect_row_of(kb, &t) {
        Some(EffectRow::Closed(labels)) => {
            return labels.iter().all(|label| {
                !effect_leaves_a_parameter_open(kb, label)
                    && crate::kb::node_occurrence::value_to_term(kb, label)
                        .is_ok_and(|l| type_provides_in(kb, l, want, asked))
            })
        }
        Some(EffectRow::Tail(var)) => return type_provides_in(kb, var, want, asked),
        Some(EffectRow::Open) => return false,
        None => {}
    }
    if let Some(fields) = schema_fields(kb, &Value::term(t)) {
        return fields
            .iter()
            .all(|(_, c)| matches!(c, Value::Term { id, .. } if type_provides_in(kb, *id, want, asked)));
    }
    // 077 S3b.6b++ — a value in a type's bracket (a `Denoted` type) has its one-value provider.
    if is_denoted_type(kb, &t) {
        return true;
    }
    let head = match kb.get_term(t) {
        Term::Var(_) => return true,
        Term::Ref(s) => *s,
        Term::Fn { functor, .. } => *functor,
        _ => return false,
    };
    let Some(entry) = crate::kb::fill_derive::domain_layout(kb, head, want) else {
        // A type alias has its target's domain; a bare name is the only form one takes.
        let bare = kb.alloc(Term::Ref(head));
        let target = dealias_type(kb, bare);
        return target != bare && type_provides_in(kb, target, want, asked);
    };
    let conditions_hold = entry.conditions.iter().zip(&entry.condition_members).all(|(&j, &of)| {
        crate::kb::fill_derive::condition_arg_term(kb, t, &entry.params[j])
            .is_none_or(|a| type_provides_in(kb, a, of, asked))
    });
    // A `SortDomain` dictionary holds the type's `SortDomainFill` one.
    conditions_hold && (want == DomainMember::Fill || type_provides_in(kb, t, DomainMember::Fill, asked))
}

/// Proposal 077 S3b.6b++ — the ARROW `ty` as the `Function` application it is (kernel-language
/// §4.4: `(Int64) -> Int64` is `Function[A = Int64, B = Int64, E = {}]`), as a term: its
/// `SortDomain` provider is `Function`'s, built at the application as any sort's is. `None` for
/// any other type.
pub(crate) fn arrow_as_function_term(kb: &mut KnowledgeBase, ty: TermId) -> Option<TermId> {
    let applied = arrow_as_function(kb, &ty)?;
    Some(
        crate::kb::node_occurrence::value_to_term(kb, &applied)
            .unwrap_or_else(|e| panic!("an arrow's `Function` application is a type term: {e:?}")),
    )
}

/// Proposal 077 S3b step 6b — the sort whose WHOLE-TYPE TEST checks the type `ty`, and `ty` as the
/// test reads it, where its domain is one (`SearchAnswer::TypeTest`): a marker or
/// `Function` applied, or an ARROW, read as the `Function` application it is (kernel-language
/// §4.4: `(Int64) -> Int64` is `Function[A = Int64, B = Int64, E = {}]`). `None` for any other
/// type.
pub(crate) fn type_test_type(kb: &KnowledgeBase, ty: &Value) -> Option<(Symbol, Value)> {
    let ty = arrow_as_function(kb, ty).unwrap_or_else(|| ty.clone());
    let head = match ty.head(kb) {
        ViewHead::Functor { functor, .. } => functor,
        ViewHead::Ident(s) => s,
        _ => return None,
    };
    let head = kb.canonical_sort_sym(head);
    (kb.domain_answer(head)? == crate::kb::DomainAnswer::Search(crate::kb::SearchAnswer::TypeTest))
        .then_some((head, ty))
}

/// Proposal 077 S3b.6b++ (decided with the user 2026-12-14: "No, typer only") — is `ty` a type
/// checked only at load: a sort with no constructors on which no operation is declared, bare
/// or applied (`Base`, `Marker[T = Int64]`; `SearchAnswer::TyperOnly`)? A column
/// at one gets no goal, and the typer refuses at load a value whose sort does not require it and
/// one whose type it does not know there.
pub(crate) fn typer_only_type(kb: &KnowledgeBase, ty: &Value) -> bool {
    let head = match ty.head(kb) {
        ViewHead::Functor { functor, .. } => functor,
        ViewHead::Ident(s) => s,
        _ => return false,
    };
    crate::kb::fill_derive::is_typer_only_sort(kb, head)
}

/// 077 S3b.6b++ — how the run-time test of a type reads a part of it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TestDepth {
    /// By the part's own test: a value's `check` reads each field of it, each element, with the
    /// `check` of the field's type. At a sort checked only at load, that `check` holds of any
    /// value.
    Value,
    /// As a type, inside a type whose test compares a value's whole type: a function type's, an
    /// effect's ([`fill_derive::tests_the_whole_type`]). A sort checked only at load is told
    /// apart there by its name, and not by its parameters (decided with the user 2026-12-15,
    /// "Check at load"; `resolve::provider_type`): `(Marker[T = Int64]) -> Int64` holds of a
    /// function of `(Marker[T = String]) -> Int64`, and `(Base) -> Int64` does not hold of one of
    /// `(Other) -> Int64`.
    WholeType,
}

impl TestDepth {
    /// The depth of a part read inside a type read at `self` whose head is `base`.
    pub(crate) fn inside(self, kb: &KnowledgeBase, base: Symbol) -> TestDepth {
        match crate::kb::fill_derive::tests_the_whole_type(kb, base) {
            true => TestDepth::WholeType,
            false => self,
        }
    }

    /// The stricter of two depths: a part read at both is held to the reading at [`Self::Value`],
    /// which refuses what [`Self::WholeType`] does, and more.
    pub(crate) fn stricter(self, other: TestDepth) -> TestDepth {
        match (self, other) {
            (TestDepth::WholeType, TestDepth::WholeType) => TestDepth::WholeType,
            _ => TestDepth::Value,
        }
    }

    /// The depth a part is read at where a type read at `self` holds it at `within`: inside a
    /// whole-type test, if either is.
    pub(crate) fn then(self, within: TestDepth) -> TestDepth {
        match (self, within) {
            (TestDepth::Value, TestDepth::Value) => TestDepth::Value,
            _ => TestDepth::WholeType,
        }
    }
}

/// 077 S3b.6b++ — the first part of `ty` whose run-time test, at a sort checked only at load
/// ([`typer_only_type`]), tells no value apart: `ty` itself, or a type argument, a tuple's field,
/// a function type's part or an effect's at any depth ([`typer_only_part_at`]).
pub(crate) fn typer_only_part(kb: &KnowledgeBase, ty: &Value) -> Option<Value> {
    typer_only_part_at(kb, ty, TestDepth::Value)
}

/// [`typer_only_part`] of `ty` read at `depth`. At [`TestDepth::Value`], a part at a sort
/// checked only at load: `Marker[T = Int64]` of `List[T = Marker[T = Int64]]`, `Base` of
/// `List[T = Base]`. At [`TestDepth::WholeType`], one at such a sort with type parameters, whose
/// parameters the test does not read: `Marker[T = Int64]` of `(Marker[T = Int64]) -> Int64`, and
/// not `Base` of `(Base) -> Int64`.
pub(crate) fn typer_only_part_at(kb: &KnowledgeBase, ty: &Value, depth: TestDepth) -> Option<Value> {
    typer_only_part_found(kb, ty, depth).map(|(part, _)| part)
}

/// [`typer_only_part_at`], and the depth the part was found at: what a refusal says the test at
/// run time does there.
pub(crate) fn typer_only_part_found(kb: &KnowledgeBase, ty: &Value, depth: TestDepth) -> Option<(Value, TestDepth)> {
    if typer_only_type(kb, ty) {
        let told_apart = match depth {
            TestDepth::Value => false,
            TestDepth::WholeType => match ty.head(kb) {
                ViewHead::Functor { functor, .. } | ViewHead::Ident(functor) => {
                    kb.type_param_syms_of(kb.canonical_sort_sym(functor)).is_empty()
                }
                _ => false,
            },
        };
        return (!told_apart).then(|| (ty.clone(), depth));
    }
    match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, bindings } => {
            let depth = depth.inside(kb, base);
            bindings.iter().find_map(|(_, v)| typer_only_part_found(kb, v, depth))
        }
        TypeExtractor::NamedTuple(fields) => fields.iter().find_map(|(_, v)| typer_only_part_found(kb, v, depth)),
        TypeExtractor::Arrow { param, result, effects, .. } => [param, result, effects]
            .iter()
            .find_map(|v| typer_only_part_found(kb, v, TestDepth::WholeType)),
        TypeExtractor::EffectsRows(row) => typer_only_part_found(kb, &row, depth),
        _ => None,
    }
}

/// 077 S3b.6b++ — what the test at run time does at a part checked only at load, found at `depth`
/// ([`typer_only_part_found`]): the words a refusal ends with.
pub(crate) fn typer_only_part_words(depth: TestDepth) -> &'static str {
    match depth {
        TestDepth::Value => "when the program runs, no test reads a value there",
        TestDepth::WholeType => {
            "when the program runs, the test of a function type reads its name there, and not its parameters"
        }
    }
}

/// Does the stored type term mention a variable — a rule-scoped one, or the enclosing sort's
/// parameter opened per activation? Either way it is not known until the clause runs.
pub(super) fn term_mentions_var(kb: &KnowledgeBase, t: TermId) -> bool {
    term_any_subterm(kb, t, &|_, term| matches!(term, Term::Var(_)))
}

/// WI-20260911-5G28A S3, WI-20260925-SHED7, WI-20261124-YFD7F S1 — the two goals every
/// FILLABLE typed column gets:
///
/// ```text
/// apply_domain(?d, ?x, B),  find_dictionary(SortDomain, SortDomain, ?x, out: ?d)
/// ```
///
/// `apply_domain` conforms and fills — through `?d` when a caller routed one, through `B`
/// otherwise. `B` is the bound where it mentions a variable, which the conform reads `?x`'s
/// type into; where the bound is GROUND it is the bound's dictionary, built at load
/// ([`ground_domain_dictionary`]) — the conform has nothing to read, and the fill is handed
/// no type at run time (YFD7F S1). Where the bound mentions a variable and its dictionary is
/// built at load from the clause's parameter reads (`built`, 077 S3.3), it rides as a fourth
/// operand, `apply_domain(?d, ?x, B, D)`: with no `?d`, the fill reads `D` once every parameter
/// it names was passed, and `B` only where one was not. The read is the IMPLICIT PARAMETER a
/// caller routes to: its shape is the anchor form on purpose, so `requirement_read_out` finds
/// it, the typer routes the caller's `SortDomain` slot to it (§7.3 S2) and the resolver binds
/// `?d` when it opens the clause; unrouted, it runs as no goal
/// (`resolve::is_routing_only_read`). `?d` is a new clause variable, so the frame GROWS — by
/// prepending, which leaves every existing De Bruijn index where it was
/// ([`KnowledgeBase::extend_rule_frame_with_bounds`]).
///
/// `None` where the KB never declared the spec or the builtins it is spelled with — a bare
/// KB with no `anthill.reflect`, where nothing could hand the clause a domain anyway.
#[allow(clippy::too_many_arguments)]
fn implicit_domain_goals(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    db_index: u32,
    // The bound where it mentions a variable; for a ground bound, its dictionary.
    bound_tid: TermId,
    // 077 S3.3 — the bound's dictionary built from the clause's parameter reads, where it is.
    built: Option<TermId>,
    anchor: &Rc<NodeOccurrence>,
    pass: crate::kb::occurrence::PassId,
    owner: Option<Symbol>,
) -> Option<[Rc<NodeOccurrence>; 2]> {
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    let apply = kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?;
    let fd = find_dictionary_symbol(kb)?;
    let out_label = kb.intern(REQUIREMENT_OUT_LABEL);
    let xd_name = kb.intern("domain");
    let xd = kb.fresh_var(xd_name);
    let xd_index = kb.prepend_rule_frame_var(rid, xd);

    let span = anchor.span;
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let run = NodeOccurrence::synthesized_call(
        apply,
        [
            node(Expr::Var(Var::DeBruijn(xd_index))),
            node(Expr::Var(Var::DeBruijn(db_index))),
            node(Expr::Spliced(Value::term(bound_tid))),
        ]
        .into_iter()
        .chain(built.map(|d| node(Expr::Spliced(Value::term(d)))))
        .collect(),
        Vec::new(),
        Rc::clone(anchor),
        pass,
        owner,
    );
    let read = NodeOccurrence::synthesized_call(
        fd,
        vec![
            node(Expr::Ref(spec)),
            node(Expr::Ref(spec)),
            node(Expr::Var(Var::DeBruijn(db_index))),
        ],
        vec![(out_label, node(Expr::Var(Var::DeBruijn(xd_index))))],
        Rc::clone(anchor),
        pass,
        owner,
    );
    Some([run, read])
}

/// WI-743 — the sort a stored TYPE TERM heads with: `Colour` for `Ref(Colour)`,
/// `List` for `List[T = ?T]`. `None` for anything that is not a nominal type head
/// (a variable bound, an arrow, a tuple) — none of which a sort derives a domain for.
fn type_term_head_sym(kb: &KnowledgeBase, t: TermId) -> Option<Symbol> {
    match kb.get_term(t) {
        crate::kb::term::Term::Ref(s) => Some(*s),
        crate::kb::term::Term::Fn { functor, .. } => Some(*functor),
        _ => None,
    }
}

/// Whether a requirement weave ran on clause `rid`'s `body` — and so a run of the typer typed it,
/// the weave running after the typing. A call through a named requirement, `d.tag(?r)` under
/// `require d: Desc[T = A]` (060.1 §8.6), is an `apply_within` the LOADER builds, before any
/// typing ([`crate::kb::load`]'s `named_requirement_call`): read as woven, such a clause was never
/// typed, and its body fixed its guarded parameter unrefused (077 S3.4, MEASURED: `rule n1[A](?x: A,
/// ?r) :- require d: Desc[T = A], seed(?x), d.tag(?r)` over `fact seed(leaf())` loaded, where the
/// same rule with `require Desc[T = A]` and `Desc.tag(?r)` is refused). Only a clause with a written
/// requirement has such a call, and the weave of its requirements prepends a read to every clause
/// that has one ([`install_rule_provider_dictionaries`]), so that read says the clause was woven. A
/// clause with none holds an `apply_within` only where a weave put it ([`occ_holds_woven_call`]).
pub(super) fn body_was_woven(
    kb: &KnowledgeBase,
    rid: RuleId,
    body: &[Rc<NodeOccurrence>],
    carrier_reads: crate::kb::occurrence::PassId,
) -> bool {
    if kb.rule_provider_requirements(rid).is_empty() {
        body.iter().any(occ_holds_woven_call)
    } else {
        body.iter().any(|n| n.synthesized_by() == Some(carrier_reads))
    }
}

/// Does this rule-body occurrence hold a WOVEN call — an `apply_within` a requirement weave
/// put there (`rule_requirements::weave_calls`, WI-1040 and WI-20260925-P7VP4), or the loader
/// built for a call through a named requirement ([`body_was_woven`] tells the two apart)?
/// Iterative, like the other rule-body walks.
pub(crate) fn occ_holds_woven_call(occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(o) = stack.pop() {
        let Some(expr) = o.as_expr() else { continue };
        if matches!(expr, Expr::ApplyWithin { .. }) {
            return true;
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}
