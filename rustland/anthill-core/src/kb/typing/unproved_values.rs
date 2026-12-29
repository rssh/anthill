//! Proposal 077.1 §2, §4 (WI-20261225-C0GK0 stage 3) — A VALUE THAT THE LOAD HAS NOT TYPECHECKED,
//! AT A TYPE THAT PROVIDES NO `SortDomain`, is refused where the clause passes it. Such a type (a
//! function type, an interface type, an opaque sort, `sort Base end`, a type with a part or a field
//! of one) has no test, so nothing would say, when the program runs, whether the value is of it.
//!
//! WHICH VALUES (proposal 060 §3). A variable that stands at a column whose relation writes no type
//! for it, in some clause, may get any value there: a fact with no declared type is one
//! (`fact rawFn(inc)`), and so is the clause's own head, whose caller may pass anything. So may
//! what `<=>` or `===` joins with such a variable: another variable, a part of it, or a value built
//! of it. A TYPED VARIABLE OF THE RULE HEAD is the exception, and passes nothing on: what a goal
//! gives it is tested at its type before it gets it, or is refused here at its own column.
//!
//! WHICH POSITIONS. The clause's own typed columns, at the type its head writes or, for a clause
//! under an operation, its signature, a goal's column at the type that a clause of
//! its relation writes, a parameter of an operation, and a query's typed variable; inside a
//! construction that stands at one of them, a field, at its declared type; and in a construction
//! that `<=>` joins, or that stands at a column with no written type, a field of a closed type.
//!
//! AT A TYPE PARAMETER OF THE CLAUSE (§4) a value is tested with the `SortDomain` that the clause's
//! callers pass, so the clause writes the requirement, `SortDomain[E]`, or its sort does.
//!
//! NOT READ HERE: a pattern of the clause's own head, a goal over an entity's facts, and the
//! receiver of a dot. They are typed positions too (060 §2), and a value
//! with no proof there is refused for every type together, with the rewrite of proposal 060
//! (WI-20261221-KRBX3 stage S3.2).

use super::rule_constraints::{ClauseConstraints, ClauseDisagreement, ClauseSite, ConstrainedArg, Misfit};
use super::*;

/// Where a variable gets a value that has no proof.
#[derive(Clone, Copy)]
enum Unproved {
    /// A goal's column with no written type: the relation.
    Goal(Symbol),
    /// The clause's own head, at a column with no written type.
    OwnHead,
}

/// A variable at a typed position.
struct AtTyped {
    var: Rc<NodeOccurrence>,
    d: u32,
    context: TypeErrorContext,
    /// The type written there; `None` in a construction, at a field whose type is its sort's
    /// parameter: what the clause's typing gives the variable is its type there.
    ty: Option<Value>,
}

#[derive(Default)]
struct Reading {
    unproved: Vec<(u32, Unproved)>,
    typed: Vec<AtTyped>,
    /// The sides of each `<=>` and `===`.
    joined: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>,
    /// What each `not(…)` says, apart: it gives no value to a variable that stands outside it.
    negated: Vec<(Rc<NodeOccurrence>, Reading)>,
}

/// The values of the clause at `site`, typed by `st`, that have no proof and stand where nothing
/// can test them (the module's doc). `rigids`: the clause's type parameters, each with the rigid
/// its typing reads it at.
pub(super) fn unproved_values(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
) -> Vec<ClauseDisagreement> {
    if kb.sort_domain_member_syms().is_none() {
        return Vec::new();
    }
    let mut read = Reading::default();
    // The clause's own typed columns, and a query's typed variables, each with its type.
    let mut own: Vec<(u32, Value, TypeErrorContext)> = Vec::new();
    // Those of them that the signature of the operation types, whose definition the clause is.
    let mut by_signature: HashSet<u32> = HashSet::new();
    match site {
        ClauseSite::Rule { rid, .. } => {
            if is_equation(kb, rid) || own_domain_code(kb, rid) == Some(crate::kb::WrittenIn::Made) {
                return Vec::new();
            }
            let rule = site.name(kb);
            for (d, bound) in written_bounds(kb, rid) {
                let context = TypeErrorContext::RuleBound { rule, var: clause_var_name(kb, rid, d) };
                own.push((d, bound, context));
            }
            let functor = match kb.rule_head_value(rid).head(kb) {
                ViewHead::Functor { functor, .. } | ViewHead::Ident(functor) => Some(functor),
                _ => None,
            };
            for (slot, name, d) in rule_head_var_slots(kb, rid) {
                if own.iter().any(|(b, ..)| *b == d) {
                    continue;
                }
                match signature_type(kb, functor, slot) {
                    Some(ty) => {
                        by_signature.insert(d);
                        // At `Set[T]` nothing tests a value, whatever `T` is.
                        if !type_names_a_variable(kb, &ty) || has_no_test(kb, &ty) {
                            own.push((d, ty, TypeErrorContext::RuleBound { rule, var: name }));
                        }
                    }
                    None => read.unproved.push((d, Unproved::OwnHead)),
                }
            }
        }
        ClauseSite::Query { goals, constraint, .. } => {
            let rule = site.name(kb);
            for (var, bound) in constraint.map(|c| c.bounds.to_vec()).unwrap_or_default() {
                own.push((var.raw(), bound, TypeErrorContext::RuleBound { rule, var: var.name() }));
            }
            for goal in goals {
                if let Some((var, bound, _)) = typed_query_variable_of(kb, goal) {
                    own.push((var.raw(), bound, TypeErrorContext::RuleBound { rule, var: var.name() }));
                }
            }
        }
    }
    let head: HashSet<u32> = match site {
        ClauseSite::Rule { rid, .. } => rule_head_var_slots(kb, rid).iter().map(|(_, _, d)| *d).collect(),
        ClauseSite::Query { .. } => HashSet::new(),
    };
    let body = site.body(kb);
    for goal in &body {
        read_goal(kb, goal, &mut read);
    }
    take_in_negations(kb, &body, &head, &mut read);
    let proven: HashSet<u32> = own.iter().map(|(d, ..)| *d).chain(by_signature).collect();
    let unproved = close_over_joins(kb, &read, &proven);
    let mut found: Vec<ClauseDisagreement> = Vec::new();
    // A value that a goal, or a join, gives a typed variable of the head.
    for (d, ty, context) in own {
        let Some((_, from)) = unproved.iter().find(|(v, _)| *v == d) else { continue };
        let span = body.iter().find_map(|g| var_occurrence_in(kb, g, d)).map(|o| o.span).or(st.at);
        let var = context_var(&context);
        found.extend(refusal(kb, site, st, rigids, d, Some(&ty), *from, var, span, context));
    }
    // A construction that `<=>` makes a typed variable stands at the variable's type.
    let mut typed = std::mem::take(&mut read.typed);
    for (a, b) in &read.joined {
        for (side, other) in [(a, b), (b, a)] {
            if side.var_key(kb).is_some_and(|d| proven.contains(&d)) && other.var_key(kb).is_none() {
                let mut inside = Reading::default();
                read_typed_argument(kb, other, None, None, &mut inside);
                typed.extend(inside.typed);
            }
        }
    }
    let mut read_at: Vec<*const NodeOccurrence> = Vec::new();
    for at in typed {
        // A construction at two positions of the clause's typing is read at each.
        if proven.contains(&at.d) || read_at.contains(&Rc::as_ptr(&at.var)) {
            continue;
        }
        let Some((_, from)) = unproved.iter().find(|(v, _)| *v == at.d) else { continue };
        let var = occurrence_var_name(kb, site, &at.var);
        let span = Some(at.var.span);
        if let Some(refused) = refusal(kb, site, st, rigids, at.d, at.ty.as_ref(), *from, var, span, at.context) {
            read_at.push(Rc::as_ptr(&at.var));
            found.push(refused);
        }
    }
    if found.is_empty() {
        found.extend(undeclared_check(kb, site, st, &body));
    }
    found
}

/// Proposal 077.1 §4 — a goal `SortDomain[A].check(?x)` of a rule at its sort's parameter `A`, where
/// neither the rule nor its sort writes the requirement `SortDomain[A]`: a goal that calls the rule
/// reads the rule's head and its requirements, and nothing there says that it tests. A rule of a
/// block tests with the condition of its provision, and is refused where it writes none (§8.7).
fn undeclared_check(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    body: &[Rc<NodeOccurrence>],
) -> Option<ClauseDisagreement> {
    fn goals(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, check: Symbol, out: &mut Vec<(Rc<NodeOccurrence>, Value)>) {
        let Some(expr) = occ.as_expr() else { return };
        if let Expr::Apply { functor, recv_type: Some(recv), .. } = expr {
            if kb.canonical_sym(*functor) == kb.canonical_sym(check) {
                out.extend(recv.named_field(kb, "T").map(|at| (Rc::clone(occ), at.to_value())));
            }
        }
        for_each_child(expr, |c| goals(kb, c, check, out));
    }
    let ClauseSite::Rule { rid, .. } = site else { return None };
    if kb.is_clause_of_a_block(rid) {
        return None;
    }
    let check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK)?;
    let mut written = Vec::new();
    for goal in body {
        goals(kb, goal, check, &mut written);
    }
    for (goal, at) in written {
        let param = match at.head(kb) {
            ViewHead::Var(Var::Global(v)) => v,
            // The frame's slot, where a typed variable of the head put the parameter there.
            ViewHead::Var(Var::DeBruijn(k)) => {
                let globals = kb.rule_globals(rid);
                let Some(at) = globals.len().checked_sub(1 + k as usize) else { continue };
                globals[at]
            }
            _ => continue,
        };
        if !is_own_sort_parameter(kb, rid, param) || holds_sort_domain_at(kb, site, st, param) {
            continue;
        }
        let name = written_name(kb, site, st, param)?;
        return Some(ClauseDisagreement {
            span: Some(goal.span),
            context: TypeErrorContext::rule(site.name(kb), RuleField::Body),
            misfit: Misfit::Said {
                expected: format!(
                    "the requirement `SortDomain[{name}]`, which a rule that tests a value at its type \
                     parameter writes in its body"
                ),
                actual: format!("the goal `SortDomain[{name}].check(…)`, and no such requirement"),
            },
        });
    }
    None
}

/// The type that the signature of the operation `functor` writes for the column `slot` of a clause
/// under it: a clause of an operation with no body is its definition (kernel-language §5.3), so
/// `operation same(a: Set[Int64], b: Set[Int64]) -> Bool` types both columns of `rule same(?a, ?b)
/// :- eq(?a, ?b)`. The column after the parameters is the result's.
fn signature_type(kb: &KnowledgeBase, functor: Option<Symbol>, slot: SlotKey) -> Option<Value> {
    let op = crate::kb::op_info::lookup_operation_info(kb, functor?)?;
    match slot {
        SlotKey::Pos(i) if i == op.params.len() => Some(op.return_type.clone()),
        SlotKey::Pos(i) => op.params.get(i).map(|(_, ty)| ty.clone()),
        SlotKey::Named(name) => op
            .params
            .iter()
            .find(|(param, _)| kb.local_name_of(*param) == kb.local_name_of(name))
            .map(|(_, ty)| ty.clone()),
    }
}

/// The bounds that clause `rid`'s head writes: not one that the rule typer took from the clause's
/// typing (`KnowledgeBase::is_check_only_bound`).
fn written_bounds(kb: &KnowledgeBase, rid: RuleId) -> Vec<(u32, Value)> {
    kb.rule_type_bounds(rid)
        .iter()
        .filter(|(d, _)| !kb.is_check_only_bound(rid, *d))
        .cloned()
        .collect()
}

fn type_names_a_variable(kb: &KnowledgeBase, ty: &Value) -> bool {
    !super::rule_goal_routes::instance_names_no_variable(kb, ty)
}

fn context_var(context: &TypeErrorContext) -> Symbol {
    match context {
        TypeErrorContext::RuleBound { var, .. } => *var,
        _ => unreachable!("a clause's own typed column is a bound of its head"),
    }
}

/// What `occ`, a goal or an expression of the body, says of the variables in it.
fn read_goal(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, read: &mut Reading) {
    use crate::kb::resolve::BuiltinTag;
    let Some(expr) = occ.as_expr() else { return };
    if type_written_as_term(kb, expr) {
        return;
    }
    if let Some((functor, pos_args, named_args)) = clause_call_parts(expr) {
        let builtin = kb.builtin_of(functor);
        if let (Some(BuiltinTag::Unify | BuiltinTag::StructEq), [a, b]) = (builtin, pos_args) {
            read.joined.push((Rc::clone(a), Rc::clone(b)));
            read_fields(kb, a, read);
            read_fields(kb, b, read);
        } else if let Some(op) = crate::kb::op_info::lookup_operation_info(kb, functor) {
            for (i, (param, ty)) in op.params.iter().enumerate() {
                let arg = pos_args.get(i).or_else(|| {
                    let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*param));
                    named.map(|(_, a)| a)
                });
                if let Some(arg) = arg {
                    let context = TypeErrorContext::OperationArgument { op_name: functor, param: *param };
                    read_typed_argument(kb, arg, Some(ty), Some(context), read);
                }
            }
        } else if builtin.is_none() && kb.entity_field_types(functor).is_none() {
            read_relation_goal(kb, functor, pos_args, named_args, read);
        }
        if builtin == Some(BuiltinTag::Not) {
            let mut inside = Reading::default();
            for_each_child(expr, |c| read_goal(kb, c, &mut inside));
            read.negated.push((Rc::clone(occ), inside));
            return;
        }
    }
    for_each_child(expr, |c| read_goal(kb, c, read));
}

/// A goal on a relation of rules or of facts: each column is typed at what a clause's head writes
/// there, and gives a value with no proof unless every clause writes a type there.
fn read_relation_goal(
    kb: &KnowledgeBase,
    relation: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    read: &mut Reading,
) {
    let clauses: Vec<(Vec<(SlotKey, Symbol, u32)>, Vec<(u32, Value)>)> = kb
        .rules_by_functor_iter(relation)
        .map(|rid| (rule_head_var_slots(kb, rid), written_bounds(kb, rid)))
        .collect();
    // A rule that a spec declares: its clauses are its providers'.
    if clauses.is_empty() {
        return;
    }
    let columns = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| (SlotKey::Pos(i), a))
        .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), a)));
    for (slot, arg) in columns {
        let mut every_clause = true;
        for (slots, bounds) in &clauses {
            let written = slots
                .iter()
                .find(|(key, ..)| *key == slot)
                .and_then(|(_, name, d)| bounds.iter().find(|(b, _)| b == d).map(|(_, ty)| (*name, ty)));
            let label = match slot {
                SlotKey::Pos(i) => kb.symbols.positional_label_symbol(i),
                SlotKey::Named(_) => None,
            };
            match written {
                Some((name, ty)) => {
                    let context = TypeErrorContext::RuleColumn { relation, column: label.unwrap_or(name) };
                    read_typed_argument(kb, arg, Some(ty), Some(context), read);
                }
                None => every_clause = false,
            }
        }
        if !every_clause {
            read_fields(kb, arg, read);
            let mut vars = Vec::new();
            unproved_parts(kb, arg, &mut vars);
            read.unproved.extend(vars.into_iter().map(|d| (d, Unproved::Goal(relation))));
        }
    }
}

/// `arg` stands at a typed position: a variable at `ty`, the type written there, and in a
/// construction each variable at its field. `context` is `None` only for a construction that no
/// call holds, whose fields have their own.
fn read_typed_argument(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    ty: Option<&Value>,
    context: Option<TypeErrorContext>,
    read: &mut Reading,
) {
    if let Some(d) = arg.var_key(kb) {
        let Some(context) = context else { return };
        read.typed.push(AtTyped { var: Rc::clone(arg), d, context, ty: ty.cloned() });
        return;
    }
    for_each_part(kb, arg, &mut |field, declared, part| {
        let context = match field {
            Some((entity, field)) => Some(TypeErrorContext::EntityField { entity, field }),
            None => context.clone(),
        };
        read_typed_argument(kb, part, declared, context, read);
    });
}

/// `occ` stands at no typed position: each construction in it takes, at a field of a closed type, a
/// value of that type (proposal 060 §2). A field at a parameter of its sort takes any value there.
fn read_fields(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, read: &mut Reading) {
    for_each_part(kb, occ, &mut |field, declared, part| match (field, declared) {
        (Some((entity, field)), Some(ty)) => {
            read_typed_argument(kb, part, Some(ty), Some(TypeErrorContext::EntityField { entity, field }), read);
        }
        _ => read_fields(kb, part, read),
    });
}

/// The variables of `occ`, a value with no proof, that have none in turn: itself, or a part of a
/// construction at a field whose type is its sort's parameter. A field of a closed type holds a
/// value of it wherever the construction was made: the load typechecks a constructor's call.
fn unproved_parts(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut Vec<u32>) {
    if let Some(d) = occ.var_key(kb) {
        out.push(d);
        return;
    }
    for_each_part(kb, occ, &mut |_, declared, part| {
        if declared.is_none() {
            unproved_parts(kb, part, out);
        }
    });
}

/// Each part of the construction `occ`, with its constructor and field, and the field's type; no
/// field for a tuple's component or a list's element, and no type for one of these and for a field
/// whose type names a parameter of its sort. Nothing for an expression that is no
/// construction: a call's value is its operation's result, at the type it declares.
fn for_each_part(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    f: &mut dyn FnMut(Option<(Symbol, Symbol)>, Option<&Value>, &Rc<NodeOccurrence>),
) {
    let Some(expr) = occ.as_expr() else { return };
    match expr {
        Expr::ListLit(elements) | Expr::SetLit(elements) => {
            for e in elements {
                f(None, None, e);
            }
        }
        Expr::TupleLit { positional, named } => {
            for e in positional.iter().chain(named.iter().map(|(_, e)| e)) {
                f(None, None, e);
            }
        }
        _ => {
            let Some((functor, pos_args, named_args)) = clause_call_parts(expr) else { return };
            if !is_construction_functor(kb, functor) {
                return;
            }
            let fields: Vec<(Symbol, Value)> = kb.entity_field_types(functor).unwrap_or_default().to_vec();
            for (i, (field, ty)) in fields.iter().enumerate() {
                let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*field));
                if let Some(part) = pos_args.get(i).or(named.map(|(_, a)| a)) {
                    let closed = !type_names_a_variable(kb, ty);
                    f(Some((functor, *field)), closed.then_some(ty), part);
                }
            }
        }
    }
}

/// What the negations of `body` say, taken into `read`: the typed positions, as anywhere, and
/// where a value has no proof only for a variable that stands in the negation alone. A negation
/// gives nothing to any other: `rule r(?h: Handle) :- not(raw(?h))` reads `?h`.
fn take_in_negations(kb: &KnowledgeBase, body: &[Rc<NodeOccurrence>], head: &HashSet<u32>, read: &mut Reading) {
    fn occurrences(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, d: u32) -> usize {
        if occ.var_key(kb) == Some(d) {
            return 1;
        }
        let mut n = 0;
        if let Some(expr) = occ.as_expr() {
            for_each_child(expr, |c| n += occurrences(kb, c, d));
        }
        n
    }
    for (negation, mut inside) in std::mem::take(&mut read.negated) {
        take_in_negations(kb, body, head, &mut inside);
        let only_here = |d: u32| {
            !head.contains(&d)
                && occurrences(kb, &negation, d) == body.iter().map(|g| occurrences(kb, g, d)).sum::<usize>()
        };
        read.typed.extend(inside.typed);
        read.unproved.extend(inside.unproved.into_iter().filter(|(d, _)| only_here(*d)));
        read.joined.extend(inside.joined.into_iter().filter(|(a, b)| {
            let mut vars = Vec::new();
            unproved_parts(kb, a, &mut vars);
            unproved_parts(kb, b, &mut vars);
            vars.into_iter().all(only_here)
        }));
    }
}

/// The variables with no proof, closed over the joins of `read`: what stands on one side of
/// `<=>` with no proof gives none to the other side. `proven`, the typed variables of the head,
/// pass nothing on.
fn close_over_joins(kb: &KnowledgeBase, read: &Reading, proven: &HashSet<u32>) -> Vec<(u32, Unproved)> {
    let sides: Vec<[Vec<u32>; 2]> = read
        .joined
        .iter()
        .map(|(a, b)| {
            let (mut of_a, mut of_b) = (Vec::new(), Vec::new());
            unproved_parts(kb, a, &mut of_a);
            unproved_parts(kb, b, &mut of_b);
            [of_a, of_b]
        })
        .collect();
    let mut unproved: Vec<(u32, Unproved)> = Vec::new();
    for &(d, from) in &read.unproved {
        if !unproved.iter().any(|(v, _)| *v == d) {
            unproved.push((d, from));
        }
    }
    loop {
        let before = unproved.len();
        for [a, b] in &sides {
            for (from_side, to_side) in [(a, b), (b, a)] {
                let given = unproved.iter().find(|(v, _)| from_side.contains(v) && !proven.contains(v)).copied();
                let Some((_, from)) = given else { continue };
                for &d in to_side {
                    if !unproved.iter().any(|(v, _)| *v == d) {
                        unproved.push((d, from));
                    }
                }
            }
        }
        if unproved.len() == before {
            return unproved;
        }
    }
}

/// The refusal of the variable `d`, named `var`, whose value has no proof (`from`), at a position
/// of the type `ty`; `None` where the value can be tested there.
#[allow(clippy::too_many_arguments)]
fn refusal(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
    d: u32,
    ty: Option<&Value>,
    from: Unproved,
    var: Symbol,
    span: Option<crate::span::SourceSpan>,
    context: TypeErrorContext,
) -> Option<ClauseDisagreement> {
    let given = st.var_types.get(&d).cloned().map(|t| walk_type_deep_value(kb, &st.subst, &t));
    // A type that names a variable is read as the clause's typing leaves it at the value, unless
    // it has no test whatever the variable is (`Stream[?T]`).
    let at = match ty {
        Some(ty) if !type_names_a_variable(kb, ty) || has_no_test(kb, ty) => ty.clone(),
        _ => given?,
    };
    let shown = type_display_name_value(kb, &at);
    let who = kb.local_name_of(var).to_string();
    let source = |kb: &KnowledgeBase| match from {
        Unproved::Goal(relation) => format!(
            "the value of `?{who}`, which the load has not typechecked: it comes from `{}`, whose \
             column has no written type",
            kb.local_name_of(relation),
        ),
        Unproved::OwnHead => format!(
            "the value of `?{who}`, which the load has not typechecked: it comes from the rule's own \
             head, whose column has no written type; write its type there",
        ),
    };
    let expected = if has_no_test(kb, &at) {
        format!(
            "a value that the load has typechecked: `{shown}` provides no `SortDomain`, so nothing can \
             test a value there when the program runs",
        )
    } else {
        let missing = clause_params_in(kb, rigids, &at)
            .into_iter()
            .map(|(_, param)| param)
            // A type parameter that the load refused has its own report.
            .find(|&param| !is_refused_param(kb, site, st, param) && !holds_sort_domain_at(kb, site, st, param))?;
        match written_name(kb, site, st, missing) {
            Some(name) => format!(
                "the requirement `SortDomain[{name}]`, which a rule that tests a value at its type \
                 parameter writes in its body",
            ),
            None => "a type parameter that the rule names, as `A` in `rule r[A](?x: A)`, and the \
                     requirement `SortDomain[A]` in its body, which a rule that tests a value at its \
                     type parameter writes"
                .to_string(),
        }
    };
    let actual = source(kb);
    Some(ClauseDisagreement { span, context, misfit: Misfit::Said { expected, actual } })
}

/// Did the load refuse `param` as a type parameter of the clause at `site`?
fn is_refused_param(kb: &KnowledgeBase, site: ClauseSite<'_>, st: &ClauseConstraints, param: VarId) -> bool {
    let ClauseSite::Rule { rid, .. } = site else { return false };
    let Some(slot) = st.type_frame.iter().position(|v| *v == param) else { return false };
    let globals = kb.rule_globals(rid);
    globals.len().checked_sub(1 + slot).is_some_and(|at| kb.is_refused_introducer(globals[at]))
}

/// The name under which the clause at `site` can write its type parameter `param`: its sort's, or
/// one its head introduces. `None` for one that the head leaves unnamed (`?x: Summable.T`) or
/// writes as a variable (`List[?e]`), at which no requirement can be written.
fn written_name(kb: &KnowledgeBase, site: ClauseSite<'_>, st: &ClauseConstraints, param: VarId) -> Option<String> {
    let of_sort = kb.type_param_of_canonical_var(param);
    let name = of_sort.or_else(|| {
        let ClauseSite::Rule { rid, .. } = site else { return None };
        let slot = st.type_frame.iter().position(|v| *v == param)? as u32;
        kb.rule_type_params(rid).iter().find(|(_, at)| *at == slot).map(|(name, _)| *name)
    })?;
    Some(kb.local_name_of(name).to_string())
}

/// Is `ty` a type that a variable may have and that provides no `SortDomain`? `Term` takes every
/// value, so a value there needs no test.
pub(super) fn has_no_test(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    use crate::kb::fill_derive::DomainMember;
    if is_reflect_term_type(kb, ty) {
        return false;
    }
    let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, ty) else {
        return false;
    };
    type_provides(kb, ty, DomainMember::Fill) && !type_provides(kb, ty, DomainMember::Check)
}

/// Does the clause at `site` hold the `SortDomain` of its type parameter `param`: written in its
/// body, brought by a requirement it writes, or stated by its sort (kernel-language §5.3)?
fn holds_sort_domain_at(kb: &mut KnowledgeBase, site: ClauseSite<'_>, st: &ClauseConstraints, param: VarId) -> bool {
    let ClauseSite::Rule { rid, .. } = site else { return true };
    let Some(spec) = kb.try_resolve_symbol(SORT_DOMAIN_SPEC) else { return true };
    let spec = kb.canonical_sort_sym(spec);
    if let Some(slot) = st.type_frame.iter().position(|v| *v == param) {
        let slot = slot as u32;
        let at = Value::term(kb.alloc(Term::Var(Var::DeBruijn(slot))));
        let site = kb.rule_body_nodes(rid).first().cloned();
        if site.is_some_and(|site| clause_holds_spec_at(kb, rid, spec, &at, &site)) {
            return true;
        }
    }
    // Stated by the sort, where no typed variable of the rule put the parameter in its frame.
    let domain = kb.rule_domain(rid);
    let stated = requires_chain(kb, domain).iter().any(|entry| {
        same_sort_canonical(kb, entry.required_sort, spec)
            && spec_binding_value(kb, &entry.spec, "T").is_some_and(|at| {
                let var = match at.head(kb) {
                    ViewHead::Var(Var::Global(v)) => Some(v),
                    _ => ref_or_nullary_name_view(kb, &at).and_then(|name| type_param_global_var(kb, name)),
                };
                var == Some(param)
            })
    });
    if stated {
        return true;
    }
    let written = kb.rule_body_nodes(rid).to_vec();
    written.iter().any(|goal| {
        let mut goal = goal;
        while let Some(from) = goal.synthesized_from() {
            goal = from;
        }
        domain_goal_at(kb, spec, goal).is_some_and(|at| own_sort_param_vars_in(kb, rid, at).contains(&param))
    })
}

/// The type `T` of a goal `SortDomain[T]` that a clause writes; `None` for any other goal.
fn domain_goal_at(kb: &mut KnowledgeBase, spec: Symbol, goal: &Rc<NodeOccurrence>) -> Option<TermId> {
    let Some(Expr::Apply { functor, pos_args, recv_type: None, .. }) = goal.as_expr() else {
        return None;
    };
    if !pos_args.is_empty() || kb.canonical_sort_sym(*functor) != spec {
        return None;
    }
    let instance = crate::kb::node_occurrence::value_to_term(kb, &Value::Node(Rc::clone(goal))).ok()?;
    let at = Value::term(instance).named_field(kb, "T").map(|t| t.to_value())?;
    crate::kb::node_occurrence::value_to_term(kb, &at).ok()
}
