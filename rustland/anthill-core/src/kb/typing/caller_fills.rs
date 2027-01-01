//! Proposal 060, "The rule", item 2 (WI-20261221-KRBX3) — THE `fill` GOALS OF A CLAUSE: for each
//! variable that a body writes and its rule head does not, at the type the clause's typing gives
//! it, the goal `SortDomainFill[B].fill(?b)` at the end of that body; the same at the end of a
//! query. A typed column of the rule that is called gives no value: the clause, or the query,
//! that writes the variable does.
//!
//! THE GOAL IS WRITTEN AS A PROGRAM WRITES IT, with the mark of the pass, before the passes that
//! read a `fill` goal's type: at a concrete type ([`lower_concrete_member_goals`]), at a type
//! parameter of the rule or of its sort, and at a type built of one. So there is one way in which a
//! goal finds the provider it runs through.
//!
//! WHERE IT STANDS. A side of `|` is a body of its own for a variable that the body writes inside
//! `|` alone: the goal stands at the end of each side that writes it. A negation and a quantifier
//! are goals like any other: `not(isRed(?c)), SortDomainFill[Colour].fill(?c)`.

use super::*;

/// The pass that writes the goals.
const CALLER_FILL_PASS: &str = "caller_fill";

/// Is `goal` one that this pass wrote?
pub(super) fn is_caller_fill(kb: &mut KnowledgeBase, goal: &Rc<NodeOccurrence>) -> bool {
    let pass = kb.register_pass(CALLER_FILL_PASS);
    goal.synthesized_by() == Some(pass)
}

/// `body`, a clause's as it is stored, without the goals that this pass added: each goal the program
/// writes has its own variable of the head again ([`with_narrows`]).
pub(crate) fn body_without_added_goals(kb: &KnowledgeBase, body: Vec<Rc<NodeOccurrence>>) -> Vec<Rc<NodeOccurrence>> {
    let Some(pass) = kb.symbols.lookup(CALLER_FILL_PASS).map(crate::kb::occurrence::PassId::from_symbol) else {
        return body;
    };
    let added = |goal: &Rc<NodeOccurrence>| {
        let mut at = Some(Rc::clone(goal));
        while let Some(node) = at {
            if node.synthesized_by() == Some(pass) {
                return true;
            }
            at = node.synthesized_from().cloned();
        }
        false
    };
    if !body.iter().any(|g| {
        let mut sites = vec![Rc::clone(g)];
        nested_goals(kb, g, &mut sites);
        sites.iter().any(added)
    }) {
        return body;
    }
    // Each new variable of a `narrow`, with the head's that it stands for.
    fn copies(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>, out: &mut Vec<(u32, u32)>) {
        let Some((functor, pos_args, _)) = goal.as_expr().and_then(clause_call_parts) else { return };
        if let (Some(crate::kb::resolve::BuiltinTag::CopyOpen), [x, v, _]) = (kb.builtin_of(functor), pos_args) {
            out.extend(v.var_key(kb).zip(x.var_key(kb)));
        }
        goal.as_expr().into_iter().for_each(|e| for_each_child(e, |c| copies(kb, c, out)));
    }
    let mut renamed = Vec::new();
    body.iter().for_each(|g| copies(kb, g, &mut renamed));
    fn written(
        kb: &KnowledgeBase,
        goal: &Rc<NodeOccurrence>,
        added: &dyn Fn(&Rc<NodeOccurrence>) -> bool,
    ) -> Option<Rc<NodeOccurrence>> {
        let parts = goal.as_expr().and_then(clause_call_parts);
        if added(goal) {
            let (functor, pos_args, _) = parts?;
            if !kb.is_goal_conjunction(functor, pos_args.len()) {
                return None;
            }
            // A goal with those added beside it.
            let mut left = pos_args.iter().filter_map(|g| written(kb, g, added));
            let goal = left.next();
            assert!(left.next().is_none(), "the goals added to a goal stand beside that goal alone");
            return goal;
        }
        Some(map_proved_children(kb, goal, &|kb, n| added(n).then(|| written(kb, n, added)).flatten()))
    }
    body.iter()
        .filter_map(|g| written(kb, g, &added))
        .map(|g| renamed.iter().fold(g, |g, (v, x)| with_var_replaced(kb, &g, *v, *x)))
        .collect()
}

/// Clause `rid` with its `fill` goals ([module doc](self)), where it is typed: `var_types` and
/// `for_fills` are its typing's.
pub(super) fn add_body_fills(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    var_types: &HashMap<u32, Value>,
    for_fills: &FillTypes,
) {
    if kb.is_clause_of_a_refused_load(rid)
        || kb.is_directional_equation(rid)
        || own_domain_code(kb, rid) == Some(crate::kb::WrittenIn::Made)
    {
        return;
    }
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let pass = kb.register_pass(CALLER_FILL_PASS);
    let mut sites = body.clone();
    body.iter().for_each(|g| nested_goals(kb, g, &mut sites));
    if sites.iter().any(|g| g.synthesized_by() == Some(pass)) {
        return;
    }
    let written = body.len();
    // An equation is rewritten with, and its typed variables are tested where it is matched.
    let body = if !is_equation(kb, rid) { with_narrows(kb, rid, body, pass, var_types) } else { body };
    let narrowed = body.len() != written || body.iter().zip(kb.rule_body_nodes(rid)).any(|(a, b)| !Rc::ptr_eq(a, b));
    let mut head = Vec::new();
    if let Value::Term { id, .. } = kb.rule_head_value(rid) {
        head_var_keys(kb, *id, &mut head);
    }
    let bounds = kb.rule_type_bounds(rid).to_vec();
    let columns: HashSet<u32> = rule_head_var_slots(kb, rid).iter().map(|(_, _, d)| *d).collect();
    let of_fill = unproved_values::is_fill_rule(kb, rid);
    let patterns = unproved_values::vars_of_provided_patterns(kb, rid);
    // Those of a head pattern that the body does not write. What a `fill` rule builds is a value with
    // each part: `rule fill(bx(?v)) :- true`.
    let typed = head.clone().into_iter().filter(|_| of_fill);
    // A part that a made `check` tests has its value from the caller, as any value of the head has,
    // or it stands in the list of open parts.
    let of_check = unproved_values::is_rule_of_a_made_check(kb, rid);
    let tested = if of_check { tested_by(kb, &body, &mut Vec::new()) } else { HashSet::new() };
    let patterns = if of_check { HashSet::new() } else { patterns };
    let mut in_head_alone: Vec<u32> =
        typed.chain(patterns.iter().copied()).filter(|d| head.contains(d) && !columns.contains(d)).collect();
    in_head_alone.sort_unstable();
    in_head_alone.dedup();
    let no_body = (body.is_empty() && !in_head_alone.is_empty()).then(|| head_goal_anchor(kb, rid, &body));
    let filled = with_fills(kb, &body, &in_head_alone, no_body.as_ref(), &|kb, d, leaves, end| {
        let bound = bounds.iter().find(|(b, _)| *b == d).map(|(_, ty)| ty.clone());
        // A typed variable in a pattern of the head is no column: a value that the rule builds holds
        // it, and no other rule has it.
        if tested.contains(&d) {
            return None;
        }
        let in_pattern = || !columns.contains(&d) && (of_fill || patterns.contains(&d));
        if head.contains(&d) && end == End::Body && !in_pattern() {
            return None;
        }
        let ty = bound.or_else(|| type_at(var_types, for_fills, d, leaves))?;
        // What a goal beside its own rule leaves open is the sort's own parameter.
        let ty = walk_type_deep_value(kb, &for_fills.at_own, &ty);
        let ty = without_open_requirements(kb, &ty);
        let passed = type_vars_of(kb, &ty).into_iter().all(|v| match v {
            Var::Global(g) | Var::Rigid(g) if is_own_sort_parameter(kb, rid, g) => true,
            v => citation_fixes(kb, rid, v),
        });
        passed.then_some(ty)
    });
    if let Some(goals) = filled.or(narrowed.then_some(body)) {
        if written == 0 {
            kb.prepend_generated_body_goals(rid, goals);
        } else {
            kb.set_rule_body_nodes(rid, goals);
        }
    }
}

/// Proposal 060 §3, "The rule", item 1 — clause `rid`'s `body` with a test after each goal that may
/// give a typed variable of the rule head a value with no proof ([`goals_giving_unproved`]):
///
/// ```text
/// copy_open(?h, ?v, ?open), g(?v), SortDomain[T].check(?v, [], ?open), ?h <=> ?v, … SortDomain.fillEach(?open)
/// ```
///
/// for a goal `g(?h)`. The `check` and the `<=>` after it are the body of `narrow`, whose goal the
/// clause's typing would have to route. A value that `?h` has goes to the goal; what the goal gives
/// reaches `?h` through the test alone. The `fillEach` stands at the end of the body, and in front of
/// a cut that is written after the goal: a cut keeps the first answer of the goals before it, with
/// its values (§3). For a goal in a side of `|` or under a quantifier it stands right after the test.
fn with_narrows(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    body: Vec<Rc<NodeOccurrence>>,
    pass: crate::kb::occurrence::PassId,
    var_types: &HashMap<u32, Value>,
) -> Vec<Rc<NodeOccurrence>> {
    use crate::kb::fill_derive::DomainMember;
    let bounds = kb.rule_type_bounds(rid).to_vec();
    let heads: HashSet<u32> = bounds.iter().map(|(d, _)| *d).collect();
    let patterns = unproved_values::provided_patterns(kb, rid);
    if heads.is_empty() && patterns.is_empty() {
        return body;
    }
    let given = goals_giving_unproved(kb, Some(rid), &bounds, &body, &heads, var_types);
    // A column that holds a pattern has no type, so what a typed variable of the pattern gets from
    // it has no proof. The `fill` rules of a sort are what its `check` is made of, and that `check`
    // tests each part of a value.
    let of_domain = unproved_values::is_fill_rule(kb, rid) || unproved_values::is_rule_of_a_made_check(kb, rid);
    let of_vars: Vec<(u32, Value)> = if !of_domain {
        let columns: HashSet<u32> = rule_head_var_slots(kb, rid).iter().map(|(_, _, d)| *d).collect();
        bounds.iter().filter(|(d, _)| !columns.contains(d)).cloned().collect()
    } else {
        Vec::new()
    };
    let in_pattern: Vec<(Rc<NodeOccurrence>, Value)> = of_vars
        .into_iter()
        .map(|(d, ty)| {
            let (span, owner) = body.first().map_or((crate::kb::node_occurrence::empty_span(), None), |g| (g.span, g.owner));
            (NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(d)), span, owner), ty)
        })
        .chain(patterns.into_iter().map(|(_, pattern, ty)| (pattern, ty)))
        .collect();
    if given.is_empty() && in_pattern.is_empty() {
        return body;
    }
    let (Some(copy), Some(check), Some(unify), Some(fill_each), Some(and), Some(nil), Some(spec)) = (
        kb.try_resolve_symbol(COPY_OPEN_GOAL),
        kb.try_resolve_symbol(SORT_DOMAIN_CHECK),
        kb.try_resolve_symbol("anthill.kernel.unify"),
        kb.try_resolve_symbol(SORT_DOMAIN_FILL_EACH),
        kb.try_resolve_symbol("anthill.kernel.push_and"),
        kb.try_resolve_symbol("anthill.prelude.List.nil"),
        DomainMember::Check.spec(kb),
    ) else {
        return body;
    };
    let Some(key) = spec_carrier_param_or_sole(kb, spec) else { return body };
    // Each `fillEach`, with the goal of the body that it is for; none for the head's own.
    let mut at_end: Vec<(Option<Rc<NodeOccurrence>>, Rc<NodeOccurrence>)> = Vec::new();
    let mut in_body: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)> = Vec::new();
    let mut nested: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
    for (site, vars) in given {
        let node = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
        // A typed variable of the head has its type at each node, as the clause's typing leaves it.
        let var = |d: u32| {
            let var = node(Expr::Var(Var::DeBruijn(d)));
            if let Some((_, ty)) = bounds.iter().find(|(b, _)| *b == d) {
                var.set_inferred_type(var_types.get(&d).unwrap_or(ty).clone());
            }
            var
        };
        let call = |f: Symbol, args: Vec<Rc<NodeOccurrence>>, recv_type: Option<Value>| {
            let call = Expr::Apply { functor: f, pos_args: args, named_args: Vec::new(), type_args: Vec::new(), recv_type };
            NodeOccurrence::synthesized_expr(call, Rc::clone(&site), pass, site.owner)
        };
        let mut before = Vec::new();
        let mut after = Vec::new();
        let mut fills = Vec::new();
        let mut goal = Rc::clone(&site);
        for d in vars {
            let (_, bound) = bounds.iter().find(|(b, _)| *b == d).expect("a typed variable has its bound");
            let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, bound) else { continue };
            let ty = dealias_type(kb, ty);
            if !type_provides(kb, ty, DomainMember::Check) {
                continue;
            }
            let new = |kb: &mut KnowledgeBase, name: &str| {
                let name = kb.intern(name);
                let new = kb.fresh_var(name);
                kb.prepend_rule_frame_var(rid, new)
            };
            let (v, open) = (new(kb, "value"), new(kb, "open"));
            let base = kb.make_sort_ref(spec);
            let at = parameterized_value(kb, base, &[(key, Value::term(ty))], site.span, site.owner);
            before.push(call(copy, vec![var(d), var(v), var(open)], None));
            goal = with_var_replaced(kb, &goal, d, v);
            after.push(call(check, vec![var(v), node(Expr::Ref(nil)), var(open)], Some(at)));
            after.push(call(unify, vec![var(d), var(v)], None));
            fills.push(call(fill_each, vec![var(open)], None));
        }
        if before.is_empty() {
            continue;
        }
        before.push(goal);
        before.extend(after);
        if body.iter().any(|g| Rc::ptr_eq(g, &site)) {
            at_end.extend(fills.into_iter().map(|fill| (Some(Rc::clone(&site)), fill)));
            in_body.push((site, before));
        } else {
            before.extend(fills);
            let mut goals = before.into_iter().rev();
            let last = goals.next().expect("the goals of a test");
            let all = goals.fold(last, |rest, g| {
                NodeOccurrence::synthesized_call(and, vec![g, rest], Vec::new(), Rc::clone(&site), pass, site.owner)
            });
            nested.push((site, all));
        }
    }
    let mut out = Vec::new();
    for (tested, bound) in in_pattern {
        let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, &bound) else { continue };
        let ty = dealias_type(kb, ty);
        if !type_provides(kb, ty, DomainMember::Check) {
            continue;
        }
        let (span, owner) = match body.first() {
            Some(first) => (first.span, first.owner),
            None => (crate::kb::node_occurrence::empty_span(), None),
        };
        let name = kb.intern("open");
        let open = kb.fresh_var(name);
        let open = kb.prepend_rule_frame_var(rid, open);
        let base = kb.make_sort_ref(spec);
        let at = parameterized_value(kb, base, &[(key, Value::term(ty))], span, owner);
        let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
        let var = |d: u32| node(Expr::Var(Var::DeBruijn(d)));
        let call = |f: Symbol, args: Vec<Rc<NodeOccurrence>>, recv_type: Option<Value>| {
            let call = Expr::Apply { functor: f, pos_args: args, named_args: Vec::new(), type_args: Vec::new(), recv_type };
            NodeOccurrence::synthesized_expr(call, body.first().unwrap_or(&tested).clone(), pass, owner)
        };
        out.push(call(check, vec![Rc::clone(&tested), node(Expr::Ref(nil)), var(open)], Some(at)));
        at_end.push((None, call(fill_each, vec![var(open)], None)));
    }
    let mut cuts = Vec::new();
    cuts_after(kb, &body, &mut Vec::new(), &mut cuts);
    let is_top = |goal: &Rc<NodeOccurrence>| body.iter().any(|g| Rc::ptr_eq(g, goal));
    // Those in front of a cut. One at the top of the body is on each way to what is after it.
    let mut kept: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut at_cuts: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)> = Vec::new();
    for (site, fill) in at_end {
        let after = |before: &[Rc<NodeOccurrence>]| site.as_ref().is_none_or(|s| before.iter().any(|g| Rc::ptr_eq(g, s)));
        let mut ends = false;
        for (cut, before) in &cuts {
            if ends || !after(before) {
                continue;
            }
            ends = is_top(cut);
            match at_cuts.iter_mut().find(|(c, _)| Rc::ptr_eq(c, cut)) {
                Some((_, fills)) => fills.push(Rc::clone(&fill)),
                None => at_cuts.push((Rc::clone(cut), vec![Rc::clone(&fill)])),
            }
        }
        if !ends {
            kept.push(fill);
        }
    }
    for goal in &body {
        if let Some((_, fills)) = at_cuts.iter().find(|(cut, _)| Rc::ptr_eq(cut, goal)) {
            out.extend(fills.iter().cloned());
        }
        match in_body.iter().find(|(site, _)| Rc::ptr_eq(site, goal)) {
            Some((_, goals)) => out.extend(goals.iter().cloned()),
            None => out.push(Rc::clone(goal)),
        }
    }
    out.extend(kept);
    for (cut, fills) in at_cuts.into_iter().filter(|(cut, _)| !is_top(cut)) {
        let all = fills.into_iter().rev().fold(Rc::clone(&cut), |rest, fill| {
            NodeOccurrence::synthesized_call(and, vec![fill, rest], Vec::new(), Rc::clone(&cut), pass, cut.owner)
        });
        nested.push((cut, all));
    }
    if nested.is_empty() { out } else { sites_replaced(kb, &out, &nested) }
}

/// The variables that the goals `body` of a made `check` test whatever else holds: each that a `check`
/// is called on, and each that stands at a column that every rule of the called relation tests, where
/// that relation is the copy of a rule that the sort's `fill` calls: `sub(?x)` over `rule sub(?t:
/// KTree) :- fill(?t)`. A second test of such a part doubles the work at each level of a value.
/// `asking` holds the relations being read.
pub(super) fn tested_by(kb: &KnowledgeBase, body: &[Rc<NodeOccurrence>], asking: &mut Vec<Symbol>) -> HashSet<u32> {
    let mut tested = HashSet::new();
    let (Some(syms), and) = (kb.sort_domain_member_syms(), kb.try_resolve_symbol("anthill.kernel.push_and")) else {
        return tested;
    };
    let mut goals: Vec<&Rc<NodeOccurrence>> = body.iter().collect();
    while let Some(goal) = goals.pop() {
        let Some((functor, pos_args, _)) = goal.as_expr().and_then(clause_call_parts) else { continue };
        if Some(functor) == and {
            goals.extend(pos_args);
            continue;
        }
        let of_sort = kb.domain_code_written_in(functor).map(|(sort, _)| sort);
        let filed = of_sort.and_then(|sort| {
            kb.rule_member(sort, kb.canonical_sort_sym(syms.check_spec), kb.canonical_sym(syms.check))
        });
        let is_check = kb.canonical_sym(functor) == kb.canonical_sym(syms.check)
            || filed.is_some_and(|filed| filed.relation == functor);
        if is_check {
            tested.extend(pos_args.first().and_then(|x| x.var_key(kb)));
            continue;
        }
        if of_sort.is_none() || asking.contains(&functor) {
            continue;
        }
        asking.push(functor);
        let mut columns: Option<HashSet<usize>> = None;
        for rid in kb.rules_by_functor_iter(functor) {
            let of_rule = tested_by(kb, kb.rule_body_nodes(rid), asking);
            let here: HashSet<usize> = rule_head_var_slots(kb, rid)
                .into_iter()
                .filter_map(|(slot, _, d)| match slot {
                    SlotKey::Pos(i) if of_rule.contains(&d) => Some(i),
                    _ => None,
                })
                .collect();
            columns = Some(match columns {
                Some(seen) => seen.intersection(&here).cloned().collect(),
                None => here,
            });
        }
        asking.pop();
        for i in columns.unwrap_or_default() {
            tested.extend(pos_args.get(i).and_then(|x| x.var_key(kb)));
        }
    }
    tested
}

/// `occ` with the variable `to` in place of `from`.
fn with_var_replaced(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, from: u32, to: u32) -> Rc<NodeOccurrence> {
    if occ.var_key(kb) == Some(from) {
        return NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(to)), occ.span, occ.owner);
    }
    let Some(expr) = occ.as_expr() else { return Rc::clone(occ) };
    let mut children = Vec::new();
    for_each_child(expr, |c| children.push(with_var_replaced(kb, c, from, to)));
    crate::kb::simp_rewrite::reassemble(occ, &children)
}

/// The type of the variable `d`, whose nodes in the body that is to be ended are `leaves`: the
/// clause's, or the one its scope there gives it.
fn type_at(
    var_types: &HashMap<u32, Value>,
    for_fills: &FillTypes,
    d: u32,
    leaves: &[Rc<NodeOccurrence>],
) -> Option<Value> {
    let of_a_leaf = || for_fills.leaf_types.iter().find(|(l, _)| leaves.iter().any(|at| Rc::ptr_eq(at, l))).map(|(_, ty)| ty);
    var_types.get(&d).or_else(of_a_leaf).cloned()
}

/// The goals of a constraint, each that may give a variable with a written type a value with no
/// proof followed by the test of that value, as the rule `SortDomain[T].narrowAndFill` says it:
///
/// ```text
/// no ?x: pl(?x: Int64), q(?x) -: …      (pl(?x), SortDomain[Int64].check(?x, [], ?open), SortDomain.fillEach(?open)), q(?x)
/// ```
///
/// The three are one goal: the constraint's condition keeps its number of goals.
pub(super) fn with_constraint_tests(
    kb: &mut KnowledgeBase,
    goals: Vec<Rc<NodeOccurrence>>,
    bounds: &[(VarId, Value)],
    var_types: &HashMap<u32, Value>,
) -> Vec<Rc<NodeOccurrence>> {
    if bounds.is_empty() {
        return goals;
    }
    let written: Vec<(u32, Value)> = bounds.iter().map(|(v, ty)| (v.raw(), ty.clone())).collect();
    let heads: HashSet<u32> = written.iter().map(|(d, _)| *d).collect();
    let given = goals_giving_unproved(kb, None, &written, &goals, &heads, var_types);
    let mut tested: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
    for (site, vars) in given {
        let mut all = Rc::clone(&site);
        for d in vars {
            let (var, bound) = bounds.iter().find(|(v, _)| v.raw() == d).expect("a typed variable has its bound");
            let Some(test) = test_of_written_type(kb, &site, *var, bound, true) else { continue };
            all = both_goals(kb, &site, all, test);
        }
        if !Rc::ptr_eq(&all, &site) {
            tested.push((site, all));
        }
    }
    if tested.is_empty() { goals } else { sites_replaced(kb, &goals, &tested) }
}

/// `SortDomain[T].check(?x, [], ?open), SortDomain.fillEach(?open)` at `site`, one goal, `T` the type
/// that the program writes for the variable; `None` where nothing tests a value of `T`. Without
/// `parts`, `SortDomain[T].check(?x, [], ?)`, which waits where a part of the value has none.
fn test_of_written_type(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    var: VarId,
    bound: &Value,
    parts: bool,
) -> Option<Rc<NodeOccurrence>> {
    use crate::kb::fill_derive::DomainMember;
    let check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK)?;
    let fill_each = kb.try_resolve_symbol(SORT_DOMAIN_FILL_EACH)?;
    let nil = kb.try_resolve_symbol("anthill.prelude.List.nil")?;
    let spec = DomainMember::Check.spec(kb)?;
    let key = spec_carrier_param_or_sole(kb, spec)?;
    let ty = crate::kb::node_occurrence::value_to_term(kb, bound).expect("a written type is a term");
    let ty = dealias_type(kb, ty);
    if !type_vars_of(kb, &Value::term(ty)).is_empty() || !type_provides(kb, ty, DomainMember::Check) {
        return None;
    }
    let pass = kb.register_pass(CALLER_FILL_PASS);
    let node = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
    let call = |f: Symbol, args: Vec<Rc<NodeOccurrence>>, recv_type: Option<Value>| {
        let call = Expr::Apply { functor: f, pos_args: args, named_args: Vec::new(), type_args: Vec::new(), recv_type };
        NodeOccurrence::synthesized_expr(call, Rc::clone(site), pass, site.owner)
    };
    let name = kb.intern(if parts { OPEN_PARTS } else { "_" });
    let open = node(Expr::Var(Var::Global(kb.fresh_var(name))));
    let base = kb.make_sort_ref(spec);
    let at = parameterized_value(kb, base, &[(key, Value::term(ty))], site.span, site.owner);
    let value = node(Expr::Var(Var::Global(var)));
    value.set_inferred_type(bound.clone());
    let test = call(check, vec![value, node(Expr::Ref(nil)), Rc::clone(&open)], Some(at));
    if !parts {
        return Some(test);
    }
    let rest = call(fill_each, vec![open], None);
    Some(both_goals(kb, site, test, rest))
}

/// The name of the variable that holds the open parts in the test of a query's or a constraint's typed
/// variable. No program can write it. A rule is opened with no names, and `copy_open` holds the
/// variables that a test in a rule adds.
const OPEN_PARTS: &str = "?open";

/// Did the load add `var` to a query, rather than the query write it? No answer shows such a one.
pub fn is_added_to_a_query(kb: &KnowledgeBase, var: VarId) -> bool {
    kb.local_name_of(var.name()) == OPEN_PARTS
}

/// The two goals as one, at `site`.
fn both_goals(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    first: Rc<NodeOccurrence>,
    second: Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    let and = kb.resolve_symbol("anthill.kernel.push_and");
    let pass = kb.register_pass(CALLER_FILL_PASS);
    NodeOccurrence::synthesized_call(and, vec![first, second], Vec::new(), Rc::clone(site), pass, site.owner)
}

/// A query's `goals` with the test of each variable whose type the query writes, where a value of it
/// may have no proof. Over `fact seed(red)` and `fact seed(7)`, the query `seed(?x: Colour)` gives
/// `red`: a goal at the top of the query is followed by the test, as in a constraint
/// ([`with_constraint_tests`]). Under `not`, in a side of `|` or in a quantifier's body the type is
/// that goal's alone, and the variable may have a value from outside it, of another type: the test
/// stands in front of the goal, and has no variable of its own, for which a `not` would wait. It is
/// beside the variable's mark ([`typed_query_variable_mark`]).
///
/// [`typed_query_variable_mark`]: super::rules
pub(super) fn with_query_tests(
    kb: &mut KnowledgeBase,
    goals: Vec<Rc<NodeOccurrence>>,
    var_types: &HashMap<u32, Value>,
) -> Vec<Rc<NodeOccurrence>> {
    let mut sites = goals.clone();
    goals.iter().for_each(|g| nested_goals(kb, g, &mut sites));
    let mut at_top = Vec::new();
    goals.iter().for_each(|g| super::rule_goal_routes::conjuncts(kb, g, &mut at_top));
    let mut bounds: Vec<(VarId, Value)> = Vec::new();
    let mut tested: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
    for site in sites {
        let Some((var, bound, _)) = typed_query_variable_of(kb, &site) else { continue };
        if at_top.iter().any(|g| Rc::ptr_eq(g, &site)) {
            bounds.push((var, bound));
        } else if let Some(test) = test_of_written_type(kb, &site, var, &bound, false) {
            let both = both_goals(kb, &site, Rc::clone(&site), test);
            tested.push((site, both));
        }
    }
    let goals = if tested.is_empty() { goals } else { sites_replaced(kb, &goals, &tested) };
    with_constraint_tests(kb, goals, &bounds, var_types)
}

/// Does `side`, a side of `|` in a query, write the type of the variable `d`?
fn writes_type_of(kb: &mut KnowledgeBase, side: &Rc<NodeOccurrence>, d: u32) -> bool {
    let mut sites = vec![Rc::clone(side)];
    nested_goals(kb, side, &mut sites);
    sites.iter().any(|site| typed_query_variable_of(kb, site).is_some_and(|(var, ..)| var.raw() == d))
}

/// A query's `goals` with its `fill` goals ([module doc](self)). `typed`: the variables whose type
/// the query writes; `var_types` and `for_fills`: its typing's.
pub(super) fn with_query_fills(
    kb: &mut KnowledgeBase,
    goals: Vec<Rc<NodeOccurrence>>,
    typed: &[TypedQueryVariable],
    var_types: &HashMap<u32, Value>,
    for_fills: &FillTypes,
) -> Vec<Rc<NodeOccurrence>> {
    let filled = with_fills(kb, &goals, &[], None, &|kb, d, leaves, _| {
        // Two branches may each write its type: the goal's own is on its variable.
        let mut of_d = typed.iter().filter(|t| t.var.raw() == d);
        let written = of_d.next().map(|t| match of_d.next() {
            Some(_) => leaves.iter().find_map(|l| l.inferred_type()).unwrap_or_else(|| t.bound.clone()),
            None => t.bound.clone(),
        });
        let ty = written.or_else(|| type_at(var_types, for_fills, d, leaves))?;
        let ty = without_open_requirements(kb, &ty);
        type_vars_of(kb, &ty).is_empty().then_some(ty)
    });
    filled.unwrap_or(goals)
}

/// What a `fill` goal stands in front of.
#[derive(Clone, Copy, PartialEq)]
enum End {
    /// The end of the body that the variable is written in.
    Body,
    /// A cut (proposal 060 §3): the goals before it have the variable.
    Cut,
}

/// The type that a variable, by its key, has at the nodes given, where a `fill` goal is to give it
/// a value; `None` where it is given none.
type TypeOf<'a> = dyn Fn(&mut KnowledgeBase, u32, &[Rc<NodeOccurrence>], End) -> Option<Value> + 'a;

/// `body` with a `fill` goal for each variable that `type_of` gives a type which provides
/// `SortDomainFill`; `None` where there is none. `no_body`: where the goals of a rule with no body
/// stand.
fn with_fills(
    kb: &mut KnowledgeBase,
    body: &[Rc<NodeOccurrence>],
    more: &[u32],
    no_body: Option<&Rc<NodeOccurrence>>,
    type_of: &TypeOf<'_>,
) -> Option<Vec<Rc<NodeOccurrence>>> {
    use crate::kb::fill_derive::DomainMember;
    let written = Written::of(kb, body);
    let filled = filled_on_each_way(kb, body);
    let functor = kb.try_resolve_symbol(SORT_DOMAIN_FILL)?;
    let spec = DomainMember::Fill.spec(kb)?;
    let key = spec_carrier_param_or_sole(kb, spec)?;
    let and = kb.try_resolve_symbol("anthill.kernel.push_and")?;
    let pass = kb.register_pass(CALLER_FILL_PASS);
    let mut at_end: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut of_sides: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)> = Vec::new();
    let goal = |kb: &mut KnowledgeBase, var: Var, end: &Rc<NodeOccurrence>, leaves: &[Rc<NodeOccurrence>], at: End| {
            let ty = type_of(kb, key_of(var), leaves, at)?;
            // `Nothing` has no value to give: `?x <=> Error.raise(e)`.
            if is_list_of_tasks(kb, &ty) || matches!(type_head(kb, &ty), TypeHead::Nothing) {
                return None;
            }
            let term = crate::kb::node_occurrence::value_to_term(kb, &ty).ok()?;
            let term = dealias_type(kb, term);
            if !type_provides(kb, term, DomainMember::Fill) {
                // No rule gives its values, a constructor's own type (`Buf.buf[Int64]`): the goal
                // waits for one, as the `fill` of a type with no listed values does.
                let waits = kb.resolve_symbol("anthill.reflect.nonvar");
                let var = NodeOccurrence::new_expr(Expr::Var(var), end.span, end.owner);
                var.set_inferred_type(ty);
                return Some(NodeOccurrence::synthesized_call(waits, vec![var], Vec::new(), Rc::clone(end), pass, end.owner));
            }
            let base = kb.make_sort_ref(spec);
            let at = parameterized_value(kb, base, &[(key, Value::term(term))], end.span, end.owner);
            let var = NodeOccurrence::new_expr(Expr::Var(var), end.span, end.owner);
            var.set_inferred_type(ty);
            let fill = Expr::Apply {
                functor,
                pos_args: vec![var],
                named_args: Vec::new(),
                type_args: Vec::new(),
                recv_type: Some(at),
            };
            Some(NodeOccurrence::synthesized_expr(fill, Rc::clone(end), pass, end.owner))
    };
    let mut cuts = Vec::new();
    cuts_after(kb, body, &mut Vec::new(), &mut cuts);
    let mut at_cuts: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)> = Vec::new();
    for (cut, before) in cuts {
        let before = Written::of(kb, &before);
        let fills: Vec<_> =
            before.vars().filter_map(|(var, leaves)| goal(kb, var, &cut, leaves, End::Cut)).collect();
        if !fills.is_empty() {
            at_cuts.push((cut, fills));
        }
    }
    for (var, leaves) in written.vars() {
        let d = key_of(var);
        if filled.contains(&d) {
            continue;
        }
        let mut sides = Vec::new();
        if ends_in_sides(kb, body, d, &mut sides) {
            for (side, leaves) in sides {
                if !unproved_values::side_gives_a_type(kb, &side, d) && !writes_type_of(kb, &side, d) {
                    continue;
                }
                if filled_on_each_way(kb, std::slice::from_ref(&side)).contains(&d) {
                    continue;
                }
                let Some(fill) = goal(kb, var, &side, &leaves, End::Body) else { continue };
                match of_sides.iter_mut().find(|(s, _)| Rc::ptr_eq(s, &side)) {
                    Some((_, fills)) => fills.push(fill),
                    None => of_sides.push((side, vec![fill])),
                }
            }
        } else {
            let end = body.last().expect("a variable is written in a goal");
            at_end.extend(goal(kb, var, end, leaves, End::Body));
        }
    }
    for d in more.iter().filter(|d| !filled.contains(d) && !written.found.iter().any(|(v, _)| key_of(*v) == **d)) {
        let end = body.last().or(no_body).expect("where a rule with no body stands");
        at_end.extend(goal(kb, Var::DeBruijn(*d), end, &[], End::Body));
    }
    if at_end.is_empty() && of_sides.is_empty() && at_cuts.is_empty() {
        return None;
    }
    let placed = Placed { of_sides, at_cuts, and, pass };
    let mut out: Vec<Rc<NodeOccurrence>> = Vec::new();
    for g in body {
        match placed.at_cuts.iter().find(|(cut, _)| Rc::ptr_eq(cut, g)) {
            Some((_, fills)) => out.extend(fills.iter().chain([g]).cloned()),
            None => out.push(map_proved_children(kb, g, &|kb, n| placed.at(kb, n))),
        }
    }
    out.extend(at_end);
    Some(out)
}

/// The `fill` goals that stand inside a goal of a body: after a side of `|`, and in front of a cut.
struct Placed {
    of_sides: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)>,
    at_cuts: Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)>,
    and: Symbol,
    pass: crate::kb::occurrence::PassId,
}

impl Placed {
    /// `n` with the goals that stand at it, and those inside it.
    fn at(&self, kb: &KnowledgeBase, n: &Rc<NodeOccurrence>) -> Option<Rc<NodeOccurrence>> {
        let find = |all: &[(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)]| {
            all.iter().find(|(at, _)| Rc::ptr_eq(at, n)).map(|(_, fills)| fills.clone())
        };
        let (before, after) = (find(&self.at_cuts), find(&self.of_sides));
        if before.is_none() && after.is_none() {
            return None;
        }
        let both = |a: Rc<NodeOccurrence>, b: Rc<NodeOccurrence>| {
            NodeOccurrence::synthesized_call(self.and, vec![a, b], Vec::new(), Rc::clone(n), self.pass, n.owner)
        };
        let inner = map_proved_children(kb, n, &|kb, m| self.at(kb, m));
        let inner = before.unwrap_or_default().into_iter().rev().fold(inner, |goal, fill| both(fill, goal));
        Some(after.unwrap_or_default().into_iter().fold(inner, both))
    }
}

/// Each cut of `goals`, with the goals written before it: `before`, and those that stand in front
/// of it here. The goals of another side of `|` are not before it. A cut under a quantifier or a
/// negation is that goal's own.
fn cuts_after(
    kb: &KnowledgeBase,
    goals: &[Rc<NodeOccurrence>],
    before: &mut Vec<Rc<NodeOccurrence>>,
    cuts: &mut Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)>,
) {
    use crate::kb::resolve::BuiltinTag;
    for goal in goals {
        if kb.get_builtin_view(&Value::Node(Rc::clone(goal))) == Some(BuiltinTag::Cut) {
            cuts.push((Rc::clone(goal), before.clone()));
            continue;
        }
        if let Some((functor, pos_args, _)) = goal.as_expr().and_then(clause_call_parts) {
            if kb.is_goal_conjunction(functor, pos_args.len()) {
                cuts_after(kb, pos_args, before, cuts);
                continue;
            }
            if kb.is_goal_connective(functor, pos_args.len()) || kb.builtin_of(functor) == Some(BuiltinTag::PushChoice) {
                for side in pos_args {
                    cuts_after(kb, std::slice::from_ref(side), &mut before.clone(), cuts);
                }
            }
        }
        before.push(Rc::clone(goal));
    }
}

/// The variables that a `fill` goal of `goals` gives a value on each way through them, as the program
/// writes it or as the load lowered it. One in a side of `|` is for that side alone, so `?c` of
/// `SortDomainFill[Colour].fill(?c) & isRed(?c) | isAny(?c)` is not given one here; and a goal under a
/// negation or a quantifier gives its variable no value outside.
fn filled_on_each_way(kb: &KnowledgeBase, goals: &[Rc<NodeOccurrence>]) -> HashSet<u32> {
    use crate::kb::resolve::BuiltinTag;
    let fill = kb.sort_domain_member_syms().map(|syms| kb.canonical_sym(syms.fill));
    let mut filled = HashSet::new();
    for goal in goals {
        let Some((functor, pos_args, _)) = goal.as_expr().and_then(clause_call_parts) else { continue };
        if kb.is_goal_conjunction(functor, pos_args.len()) {
            filled.extend(filled_on_each_way(kb, pos_args));
        } else if kb.is_goal_connective(functor, pos_args.len()) || kb.builtin_of(functor) == Some(BuiltinTag::PushChoice) {
            let sides = pos_args.iter().map(|side| filled_on_each_way(kb, std::slice::from_ref(side)));
            filled.extend(sides.reduce(|a, b| a.intersection(&b).copied().collect()).unwrap_or_default());
        } else if let (Some(BuiltinTag::ApplyDomain), [_, x, ..]) = (kb.builtin_of(functor), pos_args) {
            filled.extend(x.var_key(kb));
        } else if let (true, [x]) = (fill == Some(kb.canonical_sym(functor)), pos_args) {
            filled.extend(x.var_key(kb));
        }
    }
    filled
}

/// Whether `body` writes `d` inside `|` alone; then `sides` are the sides that write it, each with
/// the variable's nodes in it, a side that itself writes it inside `|` alone by the sides of that
/// one.
fn ends_in_sides(
    kb: &KnowledgeBase,
    body: &[Rc<NodeOccurrence>],
    d: u32,
    sides: &mut Vec<(Rc<NodeOccurrence>, Vec<Rc<NodeOccurrence>>)>,
) -> bool {
    let mark = sides.len();
    let leaves_in = |goal: &Rc<NodeOccurrence>| {
        let written = Written::of(kb, std::slice::from_ref(goal));
        let leaves = written.vars().find(|(v, _)| key_of(*v) == d).map(|(_, leaves)| leaves.to_vec());
        leaves
    };
    for goal in body {
        if leaves_in(goal).is_none() {
            continue;
        }
        let parts = goal.as_expr().and_then(clause_call_parts);
        let inside = match parts {
            Some((functor, pos_args, _)) if kb.is_goal_conjunction(functor, pos_args.len()) => {
                ends_in_sides(kb, pos_args, d, sides)
            }
            Some((functor, pos_args, _))
                if kb.is_goal_connective(functor, pos_args.len())
                    || kb.builtin_of(functor) == Some(crate::kb::resolve::BuiltinTag::PushChoice) =>
            {
                for side in pos_args {
                    let mut inner = Vec::new();
                    if ends_in_sides(kb, std::slice::from_ref(side), d, &mut inner) {
                        sides.extend(inner);
                    } else if let Some(leaves) = leaves_in(side) {
                        sides.push((Rc::clone(side), leaves));
                    }
                }
                true
            }
            _ => false,
        };
        if !inside {
            sides.truncate(mark);
            return false;
        }
    }
    sides.len() > mark
}

/// The variables that goals write, in the order they stand, each with its nodes: not a binder of a
/// quantifier, nor what stands in a quote, which is data.
#[derive(Default)]
struct Written {
    found: Vec<(Var, Vec<Rc<NodeOccurrence>>)>,
    bound: HashSet<u32>,
}

impl Written {
    fn of(kb: &KnowledgeBase, goals: &[Rc<NodeOccurrence>]) -> Written {
        let mut written = Written::default();
        goals.iter().for_each(|g| written.read(kb, g, BodyPos::Goal(GoalCommit::Top)));
        written
    }

    fn vars(&self) -> impl Iterator<Item = (Var, &[Rc<NodeOccurrence>])> {
        self.found.iter().filter(|(v, _)| !self.bound.contains(&key_of(*v))).map(|(v, leaves)| (*v, &leaves[..]))
    }

    fn read(&mut self, kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, pos: BodyPos) {
        use crate::kb::resolve::BuiltinTag;
        if pos == BodyPos::Untyped {
            for_each_var_leaf(occ, &mut |v, _| {
                self.bound.insert(key_of(v));
            });
            return;
        }
        let Some(expr) = occ.as_expr() else { return };
        if let Expr::Var(v) = expr {
            match self.found.iter_mut().find(|(seen, _)| key_of(*seen) == key_of(*v)) {
                Some((_, leaves)) => leaves.push(Rc::clone(occ)),
                None => self.found.push((*v, vec![Rc::clone(occ)])),
            }
            return;
        }
        if type_written_as_term(kb, expr) || is_quoted_call(kb, expr) {
            return;
        }
        if let Some((functor, pos_args, _)) = clause_call_parts(expr) {
            match (kb.builtin_of(functor), pos_args) {
                (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), [binder, ..]) => {
                    for_each_var_leaf(binder, &mut |v, _| {
                        self.bound.insert(key_of(v));
                    });
                }
                (Some(BuiltinTag::ApplyDomain), [_, x, ..]) => {
                    self.read(kb, x, pos);
                    return;
                }
                _ => {}
            }
        }
        // A goal whose relation is a variable holds the type arguments it may have, `?p(1)`, and, with
        // no argument, a variable in the place of its arguments, `?p()`: none that the program writes.
        let syntax = clause_call_parts(expr).filter(|(f, ..)| is_reflect_syntax(kb, *f));
        let named = syntax.map_or(&[][..], |(_, _, named)| named);
        let applied = clause_call_parts(expr).is_some_and(|(f, ..)| kb.builtin_of(f) == Some(BuiltinTag::HoApply));
        let hidden = |c: &Rc<NodeOccurrence>| {
            named.iter().any(|(k, v)| {
                let name = kb.local_name_of(*k);
                (name == "type_args" || applied && name == "args") && Rc::ptr_eq(v, c)
            })
        };
        let mut children = Vec::new();
        for_each_child(expr, |c| children.push(Rc::clone(c)));
        let positions = child_body_positions(kb, expr, pos, children.len());
        for (c, p) in children.iter().zip(positions) {
            if hidden(c) {
                continue;
            }
            self.read(kb, c, p);
        }
    }
}

/// `ty` without the requirements with a name that it leaves open, as the program writes it: over
/// `sort MySet[T] requires O: WeakOrd[T]`, `MySet[Int64]`. A value's own choice of `O` is made where
/// it is built, and no domain reads it.
fn without_open_requirements(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    requirements_left_out(kb, ty).unwrap_or_else(|| ty.clone())
}

/// [`without_open_requirements`], or `None` where `ty` leaves none open.
fn requirements_left_out(kb: &mut KnowledgeBase, ty: &Value) -> Option<Value> {
    let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, ty) else { return None };
    let slots: Vec<String> = kb
        .named_requirement_slots(kb.canonical_sort_sym(base))
        .iter()
        .map(|s| kb.local_name_of(s.binder).to_owned())
        .collect();
    let mut changed = false;
    let mut kept = Vec::new();
    for (name, arg) in bindings {
        if slots.iter().any(|s| s == kb.local_name_of(name)) && matches!(arg.head(kb), ViewHead::Var(_)) {
            changed = true;
            continue;
        }
        let inside = requirements_left_out(kb, &arg);
        changed |= inside.is_some();
        kept.push((name, inside.unwrap_or(arg)));
    }
    if !changed {
        return None;
    }
    let (span, owner) = site_of(ty);
    let base = kb.make_sort_ref(base);
    Some(match kept.is_empty() {
        true => Value::term(base),
        false => parameterized_value(kb, base, &kept, span, owner),
    })
}

/// Is `ty` the type of what a `check` lists, `List[SortDomainTask]`? A `check` alone makes such a
/// list, and where it has no answer, as under a `not` that holds, there is none to give:
/// `not(SortDomain[Colour].check(?x, [], ?))`.
fn is_list_of_tasks(kb: &KnowledgeBase, ty: &Value) -> bool {
    let named = |sort: Symbol, name: &str| kb.qualified_name_of(sort) == name;
    let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, ty) else { return false };
    let [(_, of)] = &bindings[..] else { return false };
    named(base, "anthill.prelude.List")
        && matches!(extract_type(kb, of), TypeExtractor::SortRef(task) if named(task, "anthill.reflect.SortDomainTask"))
}

/// The variables of `goal`, a query's.
pub(crate) fn variables_of_goal(kb: &KnowledgeBase, goal: &Value) -> Vec<u32> {
    let Value::Node(occ) = goal else {
        unreachable!("the query typer returns occurrences");
    };
    // A provider is large at a nested type, and holds no variable that the goals write.
    if let Some((functor, [_, value, ..], _)) = occ.as_expr().and_then(clause_call_parts) {
        if kb.builtin_of(functor) == Some(crate::kb::resolve::BuiltinTag::ApplyDomain) {
            return value.var_key(kb).into_iter().collect();
        }
    }
    let mut vars = Vec::new();
    for_each_var_leaf(occ, &mut |_, leaf| vars.extend(leaf.var_key(kb)));
    vars
}

/// The variable's key, as [`TermView::var_key`] gives it.
fn key_of(v: Var) -> u32 {
    match v {
        Var::DeBruijn(d) => d,
        Var::Global(g) | Var::Rigid(g) => g.raw(),
    }
}
