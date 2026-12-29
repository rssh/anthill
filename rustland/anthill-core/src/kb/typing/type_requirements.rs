//! Proposal 077.1 §6 (WI-20261225-C0GK0 stage 4) — A REQUIREMENT WRITTEN ON A SORT IS A CONDITION
//! OF ITS TWO BLOCKS (kernel-language §8.7). A `fill` builds values, so it needs what a
//! construction needs: over `sort Ranked[E] requires Rank[E] entity ranked(v: E)`, the type
//! `Ranked[Colour]` provides `SortDomainFill` only where `Rank[Colour]` is provided. Of a type that
//! holds it too: `List[Ranked[Colour]]`, and a sort with a field at it.
//!
//! WHO IS ASKED FOR IT. At a type with no variable, the program's provisions: [`unmet_at_closed`],
//! which `type_provides` and the builders of a domain's dictionary read. At a clause's own type
//! parameter, a requirement that the clause writes, or its sort; at an operation's, one that the
//! operation or its sort writes, as for a construction in its body.
//!
//! The sort-level slots of a domain's dictionary keep their padding (`relation::sort_domain_route`):
//! no clause reads them, a block's rule having no way to write a goal at its sort's requirement.
//!
//! NOT ASKED: a requirement with a name (`requires O: WeakOrd[T]`). It is a parameter of the type,
//! and the type writes its provider (`named_requirement_route`).
use super::*;
use crate::kb::SymbolKind;

/// One requirement that a type owes: `Rank[Colour]` of `Ranked[Colour]`.
pub(super) struct TypeRequirement {
    /// As the sort writes it, with the type's arguments for the sort's parameters.
    pub(super) entry: RequiresEntry,
    /// The part of the type whose sort writes it.
    pub(super) of: TermId,
}

/// How many heads and leaves the type `t` has.
fn type_size(kb: &KnowledgeBase, t: TermId) -> usize {
    match kb.get_term(t) {
        Term::Fn { pos_args, named_args, .. } => {
            1 + pos_args.iter().map(|a| type_size(kb, *a)).sum::<usize>()
                + named_args.iter().map(|(_, a)| type_size(kb, *a)).sum::<usize>()
        }
        _ => 1,
    }
}

/// `v` with each parameter of a sort that `args` binds at its argument, a parameter written by
/// name or by its variable.
fn at_arguments(kb: &mut KnowledgeBase, v: &Value, args: &[(Symbol, VarId, TermId)]) -> Value {
    rewrite_type_leaves(kb, v, &|kb, leaf| {
        let var = match leaf.head(kb) {
            ViewHead::Var(Var::Global(v)) => v,
            _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, leaf)?)?,
        };
        args.iter().find(|(_, p, _)| *p == var).map(|(_, _, a)| Value::term(*a))
    })
    .unwrap_or_else(|| v.clone())
}

/// The requirements that a construction of a value of `ty` needs: those that the sort of `ty`
/// writes, those of the types of its fields, and those of its arguments.
pub(super) fn requirements_of_type(kb: &mut KnowledgeBase, ty: TermId) -> Vec<TypeRequirement> {
    let mut out: Vec<TypeRequirement> = Vec::new();
    let mut seen: HashSet<TermId> = HashSet::new();
    let mut work: Vec<(TermId, Vec<(Symbol, usize)>)> = vec![(ty, Vec::new())];
    while let Some((t, path)) = work.pop() {
        let t = dealias_type(kb, t);
        if !seen.insert(t) {
            continue;
        }
        if let Some(applied) = arrow_as_function_term(kb, t) {
            work.push((applied, path));
            continue;
        }
        if is_denoted_type(kb, &t) {
            continue;
        }
        let head = match kb.get_term(t).clone() {
            Term::Ref(s) => Some(s),
            Term::Fn { functor, pos_args, named_args } => {
                for a in pos_args.iter().copied().chain(named_args.iter().map(|(_, a)| *a)) {
                    work.push((a, path.clone()));
                }
                kb.has_kind(functor, SymbolKind::Sort).then_some(functor)
            }
            _ => None,
        };
        let Some(sort) = head.filter(|&s| kb.has_kind(s, SymbolKind::Sort)) else { continue };
        let sort = kb.canonical_sort_sym(sort);
        let mut args = Vec::new();
        for p in crate::kb::fill_derive::declared_params(kb, sort) {
            if let (Some(a), Some(var)) =
                (crate::kb::fill_derive::condition_arg_term(kb, t, &p), type_param_global_var(kb, p.decl))
            {
                args.push((p.decl, var, a));
            }
        }
        for entry in direct_requires_chain_rc(kb, sort).iter() {
            let spec = at_arguments(kb, &entry.spec, &args);
            out.push(TypeRequirement { entry: RequiresEntry { spec, ..entry.clone() }, of: t });
        }
        // The fields: not of a type larger than one of its sort that it stands in, which a sort
        // that holds itself at a growing type (`Nest[Pair[A, A]]` in `Nest[A]`) gives without end.
        let size = type_size(kb, t);
        if path.iter().any(|(s, n)| *s == sort && size > *n) {
            continue;
        }
        let mut path = path;
        path.push((sort, size));
        for ctor in kb.constructors_of_sort(sort) {
            for (_, field) in kb.entity_field_types(ctor).map(<[_]>::to_vec).unwrap_or_default() {
                let field = at_arguments(kb, &field, &args);
                if let Ok(field) = crate::kb::node_occurrence::value_to_term(kb, &field) {
                    work.push((field, path.clone()));
                }
            }
        }
    }
    out
}

/// A requirement of a type that nothing meets.
#[derive(Clone, Debug)]
pub(super) struct UnmetRequirement {
    /// The spec it asks.
    pub(super) spec: Symbol,
    /// As it is asked: `Rank[Colour]`.
    pub(super) requirement: String,
    /// The sort that writes it, and the type at which it does.
    pub(super) sort: Symbol,
    pub(super) of: String,
    /// It is asked at a type that holds a variable.
    pub(super) open: bool,
    /// The search's account, where it is of more than a missing provision.
    pub(super) why: String,
    /// The clause's sort states it where no goal can pass it, which `why` says.
    pub(super) of_the_sort: bool,
}

/// What a requirement meets.
enum Answer {
    Met,
    /// With the search's account.
    Unmet(String),
    /// The clause's sort states it where no goal can pass it: why.
    NotPassed(String),
}

/// The first requirement of `ty` that `ask` finds unmet.
fn first_unmet(
    kb: &mut KnowledgeBase,
    ty: TermId,
    show: &dyn Fn(&mut KnowledgeBase, &Value) -> Value,
    ask: &mut dyn FnMut(&mut KnowledgeBase, &RequiresEntry, bool) -> Answer,
) -> Option<UnmetRequirement> {
    for TypeRequirement { entry, of } in requirements_of_type(kb, ty) {
        if entry.binder.is_some() {
            continue;
        }
        let Some(goal) = goal_from_requires_entry(kb, &entry) else { continue };
        let open = !goal.bindings.iter().all(|(_, b)| instance_names_no_variable(kb, b));
        let (why, of_the_sort) = match ask(kb, &entry, open) {
            Answer::Met => continue,
            Answer::Unmet(why) => (why, false),
            Answer::NotPassed(why) => (why, true),
        };
        let sort = sort_functor_of_view(kb, &Value::term(of)).expect("a sort writes the requirement");
        let of = show(kb, &Value::term(of));
        let shown = RequiresEntry { spec: show(kb, &entry.spec), ..entry.clone() };
        return Some(UnmetRequirement {
            spec: entry.required_sort,
            requirement: render_requires_entry(kb, &shown),
            sort,
            of: type_display_at_sort_params(kb, &of),
            open,
            why,
            of_the_sort,
        });
    }
    None
}

/// Is a requirement of a spec of a domain, `SortDomain` or `SortDomainFill`, provided at the type
/// it is asked at, that type's own requirements left aside: they are asked beside this one.
fn domain_provided(kb: &mut KnowledgeBase, entry: &RequiresEntry, want: crate::kb::fill_derive::DomainMember) -> Answer {
    let provided = domain_requirement_type(kb, entry).is_some_and(|t| type_provides_leaving_requirements(kb, t, want));
    match provided {
        true => Answer::Met,
        false => Answer::Unmet(String::new()),
    }
}

/// [`domain_provided`] at a type with a variable: `held` says of a variable whether whoever writes
/// it holds the spec there. Each part of the type is asked once. Asked of the search instead
/// ([`resolve`]), a part was asked at each place that holds it, twice as often at every level:
/// `SortDomain` requires `SortDomainFill`, and a sort may require `SortDomain` of its parameter.
/// MEASURED: `rule open[A](?x: LBox[…LBox[A]…], ?a: A) :- SortDomain[A], true` 40 deep, over `sort
/// LBox[E] requires SortDomain[E]`, did not load in a minute.
fn domain_held(
    kb: &mut KnowledgeBase,
    ty: TermId,
    want: crate::kb::fill_derive::DomainMember,
    held: &mut dyn FnMut(&mut KnowledgeBase, Var, crate::kb::fill_derive::DomainMember) -> Answer,
) -> Answer {
    let Some(syms) = ProjectionSyms::resolve(kb) else {
        return Answer::Unmet(String::new());
    };
    // What a part has stands in for its dictionary, which nothing reads.
    let some = kb.alloc(Term::Const(Literal::Bool(true)));
    let mut unmet = Answer::Unmet(String::new());
    let mut asked: HashMap<(Var, crate::kb::fill_derive::DomainMember), bool> = HashMap::new();
    let found = domain_dictionary_at(
        kb,
        &syms,
        want,
        ty,
        &mut |kb, v, of| {
            let met = match asked.get(&(v, of)) {
                Some(met) => *met,
                None => {
                    let met = match held(kb, v, of) {
                        Answer::Met => true,
                        why => {
                            unmet = why;
                            false
                        }
                    };
                    asked.insert((v, of), met);
                    met
                }
            };
            met.then_some(some)
        },
        &mut |kb, part, of| type_provides_leaving_requirements(kb, part, of).then_some(some),
    );
    match found {
        Some(_) => Answer::Met,
        None => unmet,
    }
}

/// The requirement of `spec` at the variable `v`.
fn requirement_at_var(kb: &mut KnowledgeBase, spec: Symbol, v: Var) -> Option<RequiresEntry> {
    let instance = spec_at_its_carrier(kb, spec, &Value::Var(v))?;
    Some(RequiresEntry {
        required_sort: kb.canonical_sort_sym(spec),
        spec: requirement_spec_view(kb, spec, &instance)?,
        supply: SupplySource::Required,
        binder: None,
    })
}

/// The type at which `entry`, a requirement of a spec of a domain, is asked.
fn domain_requirement_type(kb: &mut KnowledgeBase, entry: &RequiresEntry) -> Option<TermId> {
    let goal = goal_from_requires_entry(kb, entry)?;
    let (_, at) = goal.bindings.first()?;
    crate::kb::node_occurrence::value_to_term(kb, at).ok()
}

/// A tie between two providers is met, as it is for a construction: the value is built, and the
/// use that selects one is where the tie is settled or refused (kernel-language §5.2).
fn answer_of(kb: &KnowledgeBase, found: &ResolutionResult) -> Answer {
    match found {
        ResolutionResult::Resolved(_) | ResolutionResult::Ambiguous { .. } => Answer::Met,
        failure => Answer::Unmet(describe_resolution_failure(kb, failure)),
    }
}

/// The first requirement of `ty` with no variable that the program's provisions do not meet. One
/// that holds a variable is not asked: whoever writes the variable is
/// ([`refuse_typed_variables_with_unmet_requirements`]).
pub(super) fn unmet_at_closed(kb: &mut KnowledgeBase, ty: TermId) -> Option<UnmetRequirement> {
    first_unmet(kb, ty, &|_, v| v.clone(), &mut |kb, entry, open| {
        if open {
            return Answer::Met;
        }
        if let Some(want) = crate::kb::fill_derive::DomainMember::of_spec(kb, entry.required_sort) {
            return domain_provided(kb, entry, want);
        }
        let goal = goal_from_requires_entry(kb, entry).expect("asked of a requirement with a goal");
        let empty = Substitution::new();
        let found = resolve_at_caller(kb, &DictChain::empty(), &[], &empty, &goal, None);
        answer_of(kb, &found)
    })
}

/// The first requirement of `ty`, a type in an operation's body, that neither the provisions nor
/// what the operation holds meets: `chain` its requirements, `param_rigids` and `subst` its typing's.
pub(super) fn unmet_at_operation(
    kb: &mut KnowledgeBase,
    ty: TermId,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
    subst: &Substitution,
) -> Option<UnmetRequirement> {
    use crate::kb::fill_derive::DomainMember;
    first_unmet(kb, ty, &|_, v| v.clone(), &mut |kb, entry, _| {
        if let Some(want) = DomainMember::of_spec(kb, entry.required_sort) {
            let Some(at) = domain_requirement_type(kb, entry) else {
                return Answer::Unmet(String::new());
            };
            return domain_held(kb, at, want, &mut |kb, v, of| {
                // A variable nothing in the call fixes is the call's to refuse ([`domain_route_at`]).
                if !matches!(v, Var::Rigid(_)) {
                    return Answer::Met;
                }
                let goal = of
                    .spec(kb)
                    .and_then(|spec| requirement_at_var(kb, spec, v))
                    .and_then(|entry| goal_from_requires_entry(kb, &entry));
                let Some(goal) = goal else { return Answer::Unmet(String::new()) };
                let found = resolve_at_caller(kb, chain, param_rigids, subst, &goal, None);
                answer_of(kb, &found)
            });
        }
        let goal = goal_from_requires_entry(kb, entry).expect("asked of a requirement with a goal");
        let found = resolve_at_caller(kb, chain, param_rigids, subst, &goal, None);
        answer_of(kb, &found)
    })
}

/// The first requirement of `ty`, a type in the frame of clause `rid`, that neither the provisions
/// nor what the clause writes or its sort states meets. `taken` gets each requirement of the
/// clause's sort that one of them is met by, in the clause's frame.
pub(super) fn unmet_at_clause(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    ty: TermId,
    taken: &mut Vec<RequiresEntry>,
) -> Option<UnmetRequirement> {
    use crate::kb::fill_derive::DomainMember;
    // One variable per frame slot, and the parameters of the clause's sort by their own.
    let frame: Vec<VarId> = kb.rule_globals(rid).iter().rev().copied().collect();
    let opened = |kb: &mut KnowledgeBase, v: &Value| {
        let v = crate::kb::node_occurrence::open_value_type(kb, v, &frame).0;
        type_params_as_vars(kb, &v)
    };
    let mut held: Vec<RequiresEntry> = Vec::new();
    for r in kb.rule_provider_requirements(rid).to_vec() {
        let instance = opened(kb, &Value::term(r.instance));
        let Some(spec) = sort_functor_of_view(kb, &instance) else { continue };
        let Some(view) = requirement_spec_view(kb, spec, &instance) else { continue };
        held.push(RequiresEntry {
            required_sort: kb.canonical_sort_sym(spec),
            spec: view,
            supply: SupplySource::Required,
            binder: None,
        });
    }
    let written = held.len();
    let mut held_whole: Vec<(TermId, DomainMember)> = Vec::new();
    for entry in &held {
        if let Some(of) = DomainMember::of_spec(kb, entry.required_sort) {
            if let Some(at) = domain_requirement_type(kb, entry) {
                if !matches!(kb.get_term(at), Term::Var(_)) && term_mentions_var(kb, at) {
                    held_whole.push((at, of));
                }
            }
        }
    }
    let sort = kb.rule_domain(rid);
    for entry in direct_requires_chain_rc(kb, sort).iter() {
        let spec = type_params_as_vars(kb, &entry.spec);
        held.push(RequiresEntry { spec, ..entry.clone() });
    }
    // The rule's type parameters by the names it writes.
    let names: Vec<(Symbol, u32)> = kb.rule_type_params(rid).to_vec();
    let show = |kb: &mut KnowledgeBase, v: &Value| {
        rewrite_type_leaves(kb, v, &|kb, leaf| match leaf.head(kb) {
            ViewHead::Var(Var::DeBruijn(d)) => match names.iter().find(|(_, slot)| *slot == d) {
                Some((name, _)) => Some(Value::term(kb.alloc(Term::Ref(*name)))),
                None => {
                    let var = *frame.get(d as usize)?;
                    Some(match kb.type_param_of_canonical_var(var) {
                        Some(param) => Value::term(kb.make_name_term_from_sym(param)),
                        None => Value::Var(Var::Global(var)),
                    })
                }
            },
            _ => None,
        })
        .unwrap_or_else(|| v.clone())
    };
    let mut search = |kb: &mut KnowledgeBase, entry: &RequiresEntry, open: bool| {
        let mut goal = goal_from_requires_entry(kb, entry).expect("asked of a requirement with a goal");
        let mut vars: Vec<VarId> = Vec::new();
        for (_, b) in goal.bindings.iter_mut() {
            *b = opened(kb, b);
            type_global_vars(kb, b, &mut vars);
            // The clause's variables are rigid in it: a requirement at `B` answers nothing at `C`.
            if let Some(rigid) = rewrite_type_leaves(kb, b, &|kb, leaf| match leaf.head(kb) {
                ViewHead::Var(Var::Global(v)) => Some(Value::term(kb.alloc(Term::Var(Var::Rigid(v))))),
                _ => None,
            }) {
                *b = rigid;
            }
        }
        let rigids: Vec<(VarId, TermId)> =
            vars.iter().map(|&v| (v, kb.alloc(Term::Var(Var::Rigid(v))))).collect();
        let empty = Substitution::new();
        let sigma = SigmaCtx { subst: &empty, param_rigids: &rigids };
        // A requirement at a type with no variable is asked of the provisions, and of what the
        // clause writes: no caller of the clause is asked for one that its sort alone states.
        let held = if open { &held[..] } else { &held[..written] };
        let scope = ResolutionScope {
            available_requires: held,
            sigma: Some(&sigma),
            pin: None,
            sub_goal_requires: &[],
        };
        let found = resolve(kb, &goal, &scope);
        let from_scope = match &found {
            ResolutionResult::Resolved(tree) => scope_entries_of(tree),
            // A requirement that another one brings (kernel-language §5.3): `Rank[E]` under
            // `Upper[E]`, where `sort Upper[T] requires Rank[T]`.
            _ => match scope_requirement_tie(kb, &scope, &goal, false).is_none() {
                true => scope_chain_cover(kb, &scope, &goal).map(|(i, _)| i).into_iter().collect(),
                false => Vec::new(),
            },
        };
        if from_scope.is_empty() {
            return answer_of(kb, &found);
        }
        for i in from_scope.into_iter().filter(|i| *i >= written) {
            if !sort_requirement_can_be_taken(kb, rid, &held[i]) {
                return Answer::NotPassed(format!(
                    "`{}` states `{}`, which no goal can pass to the rule: it is not at a parameter of the sort",
                    short_name_of(kb.qualified_name_of(sort)),
                    render_requires_entry(kb, &held[i]),
                ));
            }
            taken.push(held[i].clone());
        }
        Answer::Met
    };
    first_unmet(kb, ty, &show, &mut |kb, entry, open| {
        let Some(want) = DomainMember::of_spec(kb, entry.required_sort) else {
            return search(kb, entry, open);
        };
        let Some(at) = domain_requirement_type(kb, entry) else {
            return Answer::Unmet(String::new());
        };
        let at = opened(kb, &Value::term(at));
        let mut at = crate::kb::node_occurrence::value_to_term(kb, &at).expect("a type of a term is a term");
        // A part at which the clause writes the requirement whole, `SortDomain[List[A]]`.
        let mut whole: Vec<(Var, DomainMember)> = Vec::new();
        for (part, of) in &held_whole {
            let name = kb.intern("held");
            let var = Var::Global(kb.fresh_var(name));
            let stand_in = kb.alloc(Term::Var(var));
            let (replaced, any) = replace_subterm(kb, at, *part, stand_in);
            if any {
                at = replaced;
                whole.push((var, *of));
            }
        }
        domain_held(kb, at, want, &mut |kb, v, of| {
            if let Some((_, held)) = whole.iter().find(|(var, _)| *var == v) {
                // A `SortDomain` holds its `SortDomainFill`.
                return match *held == of || *held == DomainMember::Check {
                    true => Answer::Met,
                    false => Answer::Unmet(String::new()),
                };
            }
            // Every type provides `SortDomainFill`, with nothing written for a parameter's.
            if of == DomainMember::Fill {
                return Answer::Met;
            }
            let entry = of.spec(kb).and_then(|spec| requirement_at_var(kb, spec, v));
            match entry {
                Some(entry) => search(kb, &entry, true),
                None => Answer::Unmet(String::new()),
            }
        })
    })
}

/// The entries of its scope that `tree` was built from. Each part is read once: a part stands at
/// several places of the tree ([`ResolvedRequiresNode::part_key`]), at two in each level of a
/// nested type whose sort provides a spec and one that the spec requires.
fn scope_entries_of(tree: &ResolvedRequiresNode) -> Vec<usize> {
    let mut found = Vec::new();
    let mut read = HashSet::new();
    let mut work = vec![tree];
    while let Some(part) = work.pop() {
        if part.part_key().is_some_and(|key| !read.insert(key)) {
            continue;
        }
        match part {
            ResolvedRequiresNode::FromScope { scope_index, .. } => found.push(*scope_index),
            ResolvedRequiresNode::Conditional { sub_resolutions, .. } => work.extend(sub_resolutions.iter()),
            ResolvedRequiresNode::Leaf { .. } => {}
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// Why nothing meets `unmet`: `owes` says so of one that is asked at a variable's type.
pub(super) fn unmet_why(unmet: &UnmetRequirement, owes: Option<&str>) -> String {
    match owes {
        Some(owes) => owes.to_owned(),
        None if unmet.why.is_empty() => "no provider: a value of the type needs it, and nothing provides it".to_owned(),
        None => format!("no provider, and a value of the type needs it: {}", unmet.why),
    }
}

/// What a refusal for `unmet` says: what was expected, and why it is not there ([`unmet_why`]).
pub(super) fn unmet_text(kb: &KnowledgeBase, unmet: &UnmetRequirement, owes: Option<&str>) -> (String, String) {
    let UnmetRequirement { requirement, of, sort, .. } = unmet;
    let sort = short_name_of(kb.qualified_name_of(*sort));
    let expected = format!("`{requirement}`, which the sort `{sort}` requires at the type `{of}`");
    (expected, unmet_why(unmet, owes))
}

/// Proposal 077.1 §6 — A TYPED VARIABLE OF A RULE HEAD AT A TYPE WHOSE REQUIREMENT NOTHING MEETS is
/// refused at load, as an operation that builds a value of the type is. At the rule's own type
/// parameter the rule writes the requirement, `rule rankedOf[E](?r: Ranked[E]) :- Rank[E], …`; at
/// the parameter of its sort, the sort does, and the rule takes the sort's requirement as it takes
/// one that it hands on to a goal, so that a goal at a type with none is refused.
///
/// Not of a column that the clause's typing typed: that is no typed variable, and what the clause
/// lacks for it is said of the goal or the call that gives it the type. Nor of an equation's, which
/// fills nothing.
pub(super) fn refuse_typed_variables_with_unmet_requirements(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    let pass = kb.register_pass(SORT_REQUIREMENT_READ_PASS);
    for rid in kb.live_rule_ids() {
        if kb.rule_type_bounds(rid).is_empty()
            || kb.has_equational_head(rid)
            || rule_body_is_typed_once(kb, rid)
            || kb.is_clause_of_a_refused_load(rid)
            || kb.has_a_refused_guard(rid)
            || own_domain_code(kb, rid).is_some()
        {
            continue;
        }
        let Some(relation) = kb.rule_head_value(rid).head(kb).functor_sym() else { continue };
        let of_a_block = kb.is_clause_of_a_block(rid);
        let mut taken: Vec<RequiresEntry> = Vec::new();
        for (slot, bound) in kb.rule_type_bounds(rid).to_vec() {
            if kb.is_inferred_bound(rid, slot) {
                continue;
            }
            let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, &bound) else { continue };
            // A spec over its parameter is no value's type, and is refused for that
            // (`provision::check_rule_sort_uses`): one fault, one refusal.
            if parameter_spec_written_as_type(kb, &TermIdView(ty)).is_some() {
                continue;
            }
            let Some(unmet) = unmet_at_clause(kb, rid, ty, &mut taken) else { continue };
            let owes = unmet.open.then(|| what_the_clause_owes(kb, rid, &unmet));
            let (expected, actual) = unmet_text(kb, &unmet, owes.as_deref());
            let site = kb.rule_head_span(rid);
            refused.push((
                TypeError::Other {
                    site: TypeError::here(),
                    span: site.map(|s| s.span),
                    context: TypeErrorContext::rule(relation, RuleField::Head),
                    expected,
                    actual,
                },
                site.map(|s| s.source),
            ));
            break;
        }
        if !of_a_block && !kb.is_fact(rid) {
            take_requirements_of_the_sort(kb, rid, fd, pass, &taken);
        }
    }
}

/// What clause `rid` writes to hold `unmet`, a requirement at a type that holds a variable of its.
pub(super) fn what_the_clause_owes(kb: &KnowledgeBase, rid: RuleId, unmet: &UnmetRequirement) -> String {
    if unmet.of_the_sort {
        return unmet.why.clone();
    }
    let relation = kb.rule_head_value(rid).head(kb).functor_sym();
    let relation = relation.map_or("r", |r| short_name_of(kb.qualified_name_of(r))).to_owned();
    let spec = short_name_of(kb.qualified_name_of(unmet.spec)).to_owned();
    let sort = kb.rule_domain(rid);
    let of_the_sort = !kb.type_param_syms_of(sort).is_empty();
    let or_the_sort = match of_the_sort {
        true => format!(
            ", and `{}` states none: at a parameter of that sort, write `requires {spec}[…]` on it",
            short_name_of(kb.qualified_name_of(sort))
        ),
        false => String::new(),
    };
    format!(
        "no such requirement: the rule does not write it{or_the_sort}; at a type parameter of the rule, write it in the \
         rule, `rule {relation}[E](…) :- {spec}[E], …`"
    )
}

/// Give clause `rid` the read of each requirement of its sort in `taken`, as it takes one that it
/// hands on to a goal ([`add_sort_requirement_read`]): a citation of the clause then passes it, and
/// is refused at a type with none.
pub(super) fn take_requirements_of_the_sort(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    taken: &[RequiresEntry],
) -> bool {
    let mut took = false;
    for entry in taken {
        let framed = in_frame(kb, rid, &entry.spec);
        took |= take_sort_requirement(kb, rid, fd, pass, entry.required_sort, &framed);
    }
    took
}

/// `ty`, a type over the variables of clause `rid`, in the clause's frame.
fn in_frame(kb: &mut KnowledgeBase, rid: RuleId, ty: &Value) -> Value {
    let globals = kb.rule_globals(rid).to_vec();
    crate::kb::node_occurrence::close_value_type(kb, ty, &globals).0
}

/// Can clause `rid` take `entry`, a requirement of its sort ([`take_requirements_of_the_sort`])?
fn sort_requirement_can_be_taken(kb: &mut KnowledgeBase, rid: RuleId, entry: &RequiresEntry) -> bool {
    let framed = in_frame(kb, rid, &entry.spec);
    sort_requirement_is_readable(kb, rid, entry.required_sort, &framed)
}
