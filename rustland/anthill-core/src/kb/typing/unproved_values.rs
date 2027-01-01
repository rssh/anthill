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

use super::rule_constraints::{ClauseConstraints, ClauseDisagreement, ClauseSite, ConstrainedArg, Misfit};
use super::*;

/// Where a variable gets a value that has no proof.
#[derive(Clone, Copy)]
enum Unproved {
    /// A goal's column with no written type: the relation.
    Goal(Symbol),
    /// The clause's own head, at a column with no written type.
    OwnHead,
    /// A position at `Term`, which takes every value (kernel-language §6.3).
    AtTerm(TermAt),
    /// A field of this entity whose type leaves a type argument out: the field says that its value
    /// is of some type there, and not which (proposal 077.1 §5).
    /// `own`: the field that the variable itself stands in, this one or one inside it.
    LeftOut { entity: Symbol, field: Symbol, own: (Symbol, Symbol) },
}

/// What writes a type that is `Term`, or that holds it, as `List[Term]` does.
#[derive(Clone, Copy, PartialEq)]
enum TermAt {
    /// A column of this relation.
    Column(Symbol),
    /// This field of the entity.
    Field(Symbol, Symbol),
    /// The result of this operation.
    Result(Symbol),
    /// The clause's own head.
    Head,
    /// An element of a collection, by the type that the clause's typing gives the collection.
    Element,
}

/// A variable in a field of a construction: the fields it stands in, from the outermost one to its
/// own, each with its entity and its type. Or a variable that gets the result of an operation, with
/// the operation and its result type in place of the field.
#[derive(Clone)]
struct InField {
    var: Rc<NodeOccurrence>,
    d: u32,
    fields: Vec<(Symbol, Symbol, Value)>,
    /// The variable gets a construction that the operation's result is a part of.
    inside: bool,
}

/// A variable at a typed position.
#[derive(Clone)]
struct AtTyped {
    var: Rc<NodeOccurrence>,
    d: u32,
    context: TypeErrorContext,
    /// The type written there; `None` in a construction, at a field whose type is its sort's
    /// parameter: what the clause's typing gives the variable is its type there.
    ty: Option<Value>,
    how: Stands,
}

/// How a variable stands at its typed position.
#[derive(Clone, Copy, PartialEq)]
enum Stands {
    /// As an argument, or as a part of one.
    Passed,
    /// As the receiver of a dot.
    Receiver,
    /// In a construction that `<=>` joins with a typed variable of the rule head: the value is
    /// tested where that variable gets it (proposal 060 §3).
    HeadJoin,
}

#[derive(Clone, Default)]
struct Reading {
    unproved: Vec<(u32, Unproved)>,
    typed: Vec<AtTyped>,
    /// The sides of each `<=>` and `===`.
    joined: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>,
    /// The constructions at a typed position whose `check` the load runs ([`super::written_values`]).
    written: Vec<(Rc<NodeOccurrence>, TypeErrorContext)>,
    /// What stands at a type that names a sort with no constructors and with `fill` rules that the
    /// program writes, with that type ([`narrower_values`]).
    at_own_fill: Vec<(Rc<NodeOccurrence>, Value, TypeErrorContext)>,
    /// The type that the program writes at each position where a variable stands.
    at_types: Vec<(u32, Value)>,
    /// The variable of each `forall … in` and `some … in`.
    binders: Vec<u32>,
    /// The variables in a field, for those whose type leaves a type argument out
    /// ([`settle_open_fields`]).
    in_field: Vec<InField>,
    /// What stands where a goal or a construction may give any value at a part of it, with the type
    /// written there ([`settle_terms`]).
    at_terms: Vec<(Rc<NodeOccurrence>, Value, TermAt)>,
    /// The variables that stand at a type which holds `Term` inside it, `List[Term]`, with that type:
    /// what is taken out of such a value may be any value ([`spread_terms`]).
    holders: Vec<(u32, Value, TermAt)>,
    /// The variable of each `forall … in` and `some … in` with its collection, a pair of `joined` too.
    drawn: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>,
    /// What gets the result of a call, or an element of it (`true`), with the call, where the result type
    /// names a type parameter ([`settle_results`]).
    results: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>, bool)>,
    /// Those of `in_field` and of `at_terms` that are where a variable gets such a value, and no position that takes one.
    given_at: Vec<*const NodeOccurrence>,
    /// What each `not(…)` says, apart: it gives no value to a variable that stands outside it.
    negated: Vec<(Rc<NodeOccurrence>, Reading)>,
    /// What the branches of each `a | b` say, apart: one branch gives no value to another.
    branches: Vec<Vec<Reading>>,
    /// The typed positions in the branches of each other `a | b` of the clause.
    beside: Vec<AtTyped>,
    /// In what one branch says: the typed positions outside its `|`.
    around: Vec<AtTyped>,
}

impl Reading {
    /// Each goal's typed positions with all that can hold beside them: a position in a branch of
    /// `a | b`, with what that branch says and what stands outside the `|`.
    fn alternatives(mut self) -> Vec<Reading> {
        let branches = std::mem::take(&mut self.branches);
        let mut out = Vec::new();
        for (i, choice) in branches.iter().enumerate() {
            let mut outside = self.sources();
            outside.around.clone_from(&self.typed);
            for (_, other) in branches.iter().enumerate().filter(|(j, _)| *j != i) {
                other.iter().for_each(|b| {
                    outside.take_in(b.sources());
                    b.typed_in_every_branch(&mut outside.beside);
                });
            }
            for branch in choice {
                for mut alternative in branch.clone().alternatives() {
                    alternative.take_in(outside.clone());
                    out.push(alternative);
                }
            }
        }
        branches.iter().flatten().for_each(|b| self.take_in(b.sources()));
        out.push(self);
        out
    }

    fn typed_in_every_branch(&self, out: &mut Vec<AtTyped>) {
        out.extend(self.typed.iter().cloned());
        self.branches.iter().flatten().for_each(|b| b.typed_in_every_branch(out));
    }

    /// The values and the joins that this says, in every branch.
    fn sources(&self) -> Reading {
        let mut all = Reading {
            unproved: self.unproved.clone(),
            joined: self.joined.clone(),
            in_field: self.in_field.clone(),
            holders: self.holders.clone(),
            drawn: self.drawn.clone(),
            given_at: self.given_at.clone(),
            ..Reading::default()
        };
        self.branches.iter().flatten().for_each(|b| all.take_in(b.sources()));
        all
    }

    fn take_in(&mut self, other: Reading) {
        self.unproved.extend(other.unproved);
        self.in_field.extend(other.in_field);
        self.holders.extend(other.holders);
        self.drawn.extend(other.drawn);
        self.given_at.extend(other.given_at);
        self.joined.extend(other.joined);
        self.typed.extend(other.typed);
        self.written.extend(other.written);
        self.at_own_fill.extend(other.at_own_fill);
        self.at_types.extend(other.at_types);
        self.binders.extend(other.binders);
        self.beside.extend(other.beside);
        self.around.extend(other.around);
    }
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
    // A `fill` rule runs for a variable that has no value, so the variables of its head have none
    // before its goals give them one: they are new variables of its body (proposal 077.1 §7).
    let fills = matches!(site, ClauseSite::Rule { rid, .. } if is_fill_rule(kb, rid));
    // The clause's own typed columns, and a query's typed variables, each with its type.
    let mut own: Vec<(u32, Value, TypeErrorContext)> = Vec::new();
    // Those of them that the signature of the operation types, whose definition the clause is.
    let mut by_signature: HashSet<u32> = HashSet::new();
    // Those that stand at `Term` in the head.
    let mut of_head_at_term: HashSet<u32> = HashSet::new();
    match site {
        ClauseSite::Rule { rid, .. } => {
            if is_equation(kb, rid)
                || own_domain_code(kb, rid) == Some(crate::kb::WrittenIn::Made)
                || is_rule_of_a_made_check(kb, rid)
            {
                return Vec::new();
            }
            let rule = site.name(kb);
            for (d, bound) in kb.rule_type_bounds(rid).to_vec() {
                let context = TypeErrorContext::RuleBound { rule, var: clause_var_name(kb, rid, d) };
                own.push((d, bound, context));
            }
            let at_term = terms_of_head(kb, rid);
            of_head_at_term.extend(at_term.iter().filter(|(_, ty)| is_reflect_term_type(kb, ty)).map(|(d, _)| *d));
            note_terms(kb, at_term, TermAt::Head, &mut read);
            let functor = match kb.rule_head_value(rid).head(kb) {
                ViewHead::Functor { functor, .. } | ViewHead::Ident(functor) => Some(functor),
                _ => None,
            };
            if !fills {
                head_patterns(kb, rid, functor, &mut read.unproved, &mut by_signature);
                for (slot, _, d) in rule_head_var_slots(kb, rid) {
                    if functor.is_some_and(|f| declared_column(kb, f, slot).is_some()) {
                        by_signature.insert(d);
                    }
                }
            }
            for (slot, name, d) in rule_head_var_slots(kb, rid) {
                if own.iter().any(|(b, ..)| *b == d) || by_signature.contains(&d) {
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
                    None if fills => {}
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
        ClauseSite::Rule { rid, .. } if !fills => rule_head_var_slots(kb, rid).iter().map(|(_, _, d)| *d).collect(),
        _ => HashSet::new(),
    };
    let body = site.body(kb);
    for goal in &body {
        read_goal(kb, goal, BodyPos::Goal(GoalCommit::Top), &mut read);
    }
    settle_open_fields(kb, &mut read, &|kb, d| {
        st.var_types.get(&d).cloned().map(|t| walk_type_deep_value(kb, &st.subst, &t))
    });
    take_in_negations(kb, &body, &head, &mut read);
    // A type argument left out in the type of a constraint's variable is one unknown type: the
    // type proves the value a `List`, and no `List[Int64]`.
    let left_out: HashSet<u32> = match site {
        ClauseSite::Query { .. } => own.iter().filter(|(_, ty, _)| leaves_an_argument_out(kb, ty)).map(|(d, ..)| *d).collect(),
        _ => HashSet::new(),
    };
    let proven: HashSet<u32> = own
        .iter()
        .map(|(d, ..)| *d)
        .filter(|d| !left_out.contains(d))
        .chain(by_signature)
        .filter(|d| !of_head_at_term.contains(d))
        .collect();
    let unproved = close_over_joins(kb, &read.sources(), &proven);
    let mut found: Vec<ClauseDisagreement> = Vec::new();
    let listed: Vec<(u32, Value, TypeErrorContext)> =
        own.iter().filter(|(_, ty, _)| names_a_sort_listed_by_its_fill(kb, ty)).cloned().collect();
    let of_own: Vec<(u32, Value)> = own.iter().map(|(d, ty, _)| (*d, ty.clone())).collect();
    let queried: Vec<(u32, TypeErrorContext)> = own.iter().map(|(d, _, context)| (*d, context.clone())).collect();
    // A value that a goal, or a join, gives a typed variable of the head.
    let sources = read.sources();
    for (d, ty, context) in own {
        let Some((_, from)) = unproved.iter().find(|(v, _)| *v == d) else { continue };
        if !matches!(from, Unproved::LeftOut { .. }) && takes_its_terms(kb, &sources, d, &ty, &proven) {
            continue;
        }
        let span = body.iter().find_map(|g| var_occurrence_in(kb, g, d)).map(|o| o.span).or(st.at);
        let var = context_var(&context);
        found.extend(refusal(kb, site, st, rigids, d, Some(&ty), *from, var, span, context));
    }
    // A query's typed variable that a join makes a construction: a query narrows no value.
    let mut written = Vec::new();
    if matches!(site, ClauseSite::Query { .. }) {
        let made = made_by_joins(kb, &read.sources(), &proven);
        for (d, context) in &queried {
            let at = body.iter().find_map(|g| var_occurrence_in(kb, g, *d));
            let given = made.iter().filter(|(v, _)| v == d);
            written.extend(given.map(|(_, of)| (Rc::clone(of), context.clone(), at.clone())));
        }
    }
    let mut judged: Vec<(AtTyped, Unproved)> = Vec::new();
    for mut read in read.alternatives() {
        let unproved = close_over_joins(kb, &read, &proven);
        // A construction that `<=>` makes a typed variable stands at the variable's type.
        let mut typed = std::mem::take(&mut read.typed);
        for (a, b) in &read.joined {
            for (side, other) in [(a, b), (b, a)] {
                if side.var_key(kb).is_some_and(|d| proven.contains(&d)) && other.var_key(kb).is_none() {
                    let mut inside = Reading::default();
                    read_typed_argument(kb, other, None, None, &mut inside);
                    for at in inside.typed.iter_mut().filter(|at| at.ty.is_none()) {
                        at.how = Stands::HeadJoin;
                    }
                    typed.extend(inside.typed);
                }
            }
        }
        written.extend(std::mem::take(&mut read.written).into_iter().map(|(of, context)| (of, context, None)));
        let made = made_by_joins(kb, &read, &proven);
        for at in typed.iter().filter(|at| !proven.contains(&at.d) && at.how != Stands::HeadJoin) {
            let given = made.iter().filter(|(d, _)| *d == at.d);
            written.extend(given.map(|(_, of)| (Rc::clone(of), at.context.clone(), Some(Rc::clone(&at.var)))));
        }
        let mut at_own_fill = std::mem::take(&mut read.at_own_fill);
        for (d, ty, context) in &listed {
            for (a, b) in &read.joined {
                let other = [(a, b), (b, a)].into_iter().find(|(side, _)| side.var_key(kb) == Some(*d)).map(|(_, o)| o);
                at_own_fill.extend(other.map(|o| (Rc::clone(o), ty.clone(), context.clone())));
            }
        }
        for (arg, ty, context) in &at_own_fill {
            let Some((expected, actual)) = function_at_other_sorts(kb, arg, ty) else { continue };
            let span = kb.source_text(arg.span).map(|_| arg.span).or(st.at);
            found.push(ClauseDisagreement { span, context: context.clone(), misfit: Misfit::Said { expected, actual } });
        }
        at_own_fill.retain(|(_, ty, _)| names_a_sort_listed_by_its_fill(kb, ty));
        let at_own_fill = parts_at_own_fill(kb, &read, at_own_fill);
        let written = if at_own_fill.is_empty() { Vec::new() } else { types_of_vars(kb, st, &read, &of_own) };
        narrower_values(kb, site, st, at_own_fill, &written, &mut found);
        let around = read.around.iter().filter(|at| !proven.contains(&at.d));
        found.extend(typed.iter().chain(around).filter_map(|at| given_another_type(kb, st, &read, at)));
        for at in typed.into_iter().filter(|at| !proven.contains(&at.d)) {
            let Some((_, from)) = unproved.iter().find(|(v, _)| *v == at.d) else { continue };
            if matches!(from, Unproved::AtTerm(_)) && read.given_at.contains(&Rc::as_ptr(&at.var)) {
                continue;
            }
            if !matches!(from, Unproved::LeftOut { .. }) {
                let written = at.ty.clone().filter(|ty| !type_names_a_variable(kb, ty));
                let given = || st.var_types.get(&at.d).cloned().map(|t| walk_type_deep_value(kb, &st.subst, &t));
                let ty = written.or_else(given);
                if ty.is_some_and(|ty| takes_its_terms(kb, &read, at.d, &ty, &proven)) {
                    continue;
                }
            }
            if let Unproved::LeftOut { own, .. } = from {
                let closed = at.ty.as_ref().filter(|ty| !type_names_a_variable(kb, ty));
                let takes_it = |kb: &mut KnowledgeBase, ty: &Value| !says_more(kb, ty, &field_type(kb, *own));
                if read.given_at.contains(&Rc::as_ptr(&at.var)) || closed.is_some_and(|ty| takes_it(kb, ty)) {
                    continue;
                }
            }
            judged.push((at, *from));
        }
    }
    note_written(kb, site, st, written);
    if let (ClauseSite::Rule { rid, .. }, true) = (site, fills) {
        for (d, field) in given_by_fill_rule(kb, rid) {
            let Some((_, from)) = unproved.iter().find(|(v, _)| *v == d && !proven.contains(v)) else { continue };
            let Some(var) = body.iter().find_map(|g| var_occurrence_in(kb, g, d)) else { continue };
            match (field, from) {
                // A field that the body builds is judged where the body builds it.
                (Some((entity, field, ty)), _) => {
                    let context = TypeErrorContext::EntityField { entity, field };
                    judged.push((AtTyped { var, d, context, ty: Some(ty), how: Stands::Passed }, *from));
                }
                (None, Unproved::Goal(relation)) if judged.is_empty() && found.is_empty() => {
                    found.push(no_proof_for_fill(kb, rid, &var, *relation));
                }
                (None, _) => {}
            }
        }
    }
    // A typed variable of a constraint or of a query is as one of a rule head
    // (kernel-language §6.2, §8.1).
    let mut named: HashSet<u32> = head.union(&proven).copied().collect();
    if let (ClauseSite::Rule { head, .. }, false) = (site, fills) {
        let mut all = Vec::new();
        head_var_keys(kb, head, &mut all);
        named.extend(all);
    }
    let mut new = NewVariables { head: &named, seen: HashSet::new(), found: Vec::new() };
    // A constraint writes what must hold before the condition that it holds under.
    let denial = match site {
        ClauseSite::Rule { head, .. } => kb.head_functor(head).is_none(),
        ClauseSite::Query { constraint, .. } => constraint.is_some(),
    };
    if denial {
        for goal in &body {
            let relation = goal.as_expr().and_then(clause_call_parts).map(|(f, ..)| f);
            if relation.is_some_and(|f| crate::kb::op_info::lookup_operation_info(kb, f).is_none()) {
                all_vars(kb, goal, &mut new.seen);
            }
        }
    }
    for goal in &body {
        new.goal(kb, goal, BodyPos::Goal(GoalCommit::Top));
    }
    for (var, op, param) in new.found {
        if found.iter().any(|f| f.span == Some(var.span)) {
            continue;
        }
        let who = occurrence_var_name(kb, site, &var);
        let who = kb.local_name_of(who).to_string();
        found.push(ClauseDisagreement {
            span: Some(var.span),
            context: TypeErrorContext::OperationArgument { op_name: op, param },
            misfit: Misfit::Said {
                expected: "a value: an operation computes its result from the values of its arguments".into(),
                actual: format!(
                    "`?{who}`, which no goal before this one has and which the rule head does not name; \
                     write first a goal that has it at a typed column of a rule",
                ),
            },
        });
    }
    let mut read_at: Vec<*const NodeOccurrence> = Vec::new();
    // The head's variables with no type that a refusal has named: it says to write the type.
    let mut named_untyped: HashSet<u32> = HashSet::new();
    for (at, from) in &judged {
        // A construction at two positions of the clause's typing is read at each.
        if read_at.contains(&Rc::as_ptr(&at.var)) {
            continue;
        }
        let var = occurrence_var_name(kb, site, &at.var);
        let span = Some(at.var.span);
        if at.how == Stands::HeadJoin {
            if let Some(refused) = refusal(kb, site, st, rigids, at.d, at.ty.as_ref(), *from, var, span, at.context.clone()) {
                read_at.push(Rc::as_ptr(&at.var));
                found.push(refused);
            }
            continue;
        }
        let given = st.var_types.get(&at.d).cloned().map(|t| walk_type_deep_value(kb, &st.subst, &t));
        let ty = at.ty.clone().filter(|t| !type_names_a_variable(kb, t)).or(given);
        if ty.as_ref().is_some_and(|t| takes_every_value(kb, t)) {
            continue;
        }
        // A dot on a variable that nothing gives a type is refused as a dot that cannot be read.
        if at.how == Stands::Receiver && ty.is_none() {
            continue;
        }
        read_at.push(Rc::as_ptr(&at.var));
        // A type with no test is refused for that: no goal narrows a value to it.
        if ty.as_ref().is_some_and(|t| has_no_test(kb, t)) {
            found.extend(refusal(kb, site, st, rigids, at.d, at.ty.as_ref(), *from, var, span, at.context.clone()));
            continue;
        }
        if matches!(from, Unproved::OwnHead) && !named_untyped.insert(at.d) {
            continue;
        }
        let who = kb.local_name_of(var).to_string();
        // What the clause says of the type: its name, or `None` where it is one unknown type. A type
        // parameter of the clause has a name, `A` of `Wrap[A].el(?x)`.
        let shown = ty
            .map(|t| super::rule_constraints::type_in_a_message(kb, &st.subst, rigids, &t))
            .filter(|t| !holds_an_unknown(kb, t))
            .map(|t| type_display_name_value(kb, &t));
        let of_goal = |kb: &KnowledgeBase, relation: Symbol| {
            format!("`{}`, whose column has no written type", kb.local_name_of(relation))
        };
        let (from, say) = match (from, &shown) {
            (Unproved::Goal(relation), _) if left_out.contains(&at.d) => (
                of_goal(kb, *relation),
                format!("the type written for `?{who}` leaves a type argument out; write it"),
            ),
            (Unproved::Goal(relation), None) => (of_goal(kb, *relation), "write its type there".to_owned()),
            (Unproved::Goal(relation), Some(shown)) => (of_goal(kb, *relation), narrow_and_pass(&who, shown)),
            (Unproved::OwnHead, _) => (
                "the rule's own head, whose column has no written type".to_owned(),
                "write its type there".to_owned(),
            ),
            (Unproved::AtTerm(at), shown) => {
                (at_term_said(kb, *at), narrow_and_pass(&who, shown.as_deref().unwrap_or("?")))
            }
            (Unproved::LeftOut { entity, field, .. }, shown) => {
                (left_out_said(kb, *entity, *field), narrow_and_pass(&who, shown.as_deref().unwrap_or("?")))
            }
        };
        found.push(ClauseDisagreement {
            span,
            context: at.context.clone(),
            misfit: Misfit::Said {
                expected: shown.map_or_else(|| UNPROVED.to_owned(), |t| format!("{UNPROVED}, a `{t}`")),
                actual: format!("the value of `?{who}`, which comes from {from}; {say}"),
            },
        });
    }
    if found.is_empty() {
        found.extend(undeclared_check(kb, site, st, rigids, &body));
    }
    found
}

/// Does `ty`, a type as a message writes it, hold a variable? The clause's type parameters are names in it.
fn holds_an_unknown<V: TermView>(kb: &KnowledgeBase, ty: &V) -> bool {
    match ty.head(kb) {
        ViewHead::Var(_) => true,
        ViewHead::Functor { pos_arity, .. } => view_any_child(kb, ty, pos_arity, |c| holds_an_unknown(kb, c)),
        _ => false,
    }
}

/// The variables by which the head of clause `rid`, a rule of a sort's `fill`, gives a value: the one
/// that stands for the whole value, and each in a pattern, with the field it stands in and the type
/// of the field.
fn given_by_fill_rule(kb: &KnowledgeBase, rid: RuleId) -> Vec<(u32, Option<(Symbol, Symbol, Value)>)> {
    fn vars(kb: &KnowledgeBase, t: TermId, at: Option<(Symbol, Symbol, Value)>, out: &mut Vec<(u32, Option<(Symbol, Symbol, Value)>)>) {
        match kb.get_term(t) {
            Term::Var(Var::DeBruijn(d)) => out.push((*d, at)),
            Term::Fn { functor, pos_args, named_args, .. } => {
                let fields = kb.entity_field_types(*functor).unwrap_or_default();
                let named = |k: Symbol| fields.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(k));
                let args = pos_args.iter().enumerate().map(|(i, a)| (fields.get(i), *a));
                for (field, a) in args.chain(named_args.iter().map(|(k, a)| (named(*k), *a))) {
                    if let Some((name, ty)) = field {
                        vars(kb, a, Some((*functor, *name, ty.clone())), out);
                    }
                }
            }
            _ => {}
        }
    }
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return Vec::new() };
    let Term::Fn { pos_args, .. } = kb.get_term(*id) else { return Vec::new() };
    let mut out = Vec::new();
    if let Some(value) = pos_args.first() {
        vars(kb, *value, None, &mut out);
    }
    out
}

/// A `fill` RULE GIVES VALUES OF ITS SORT, so one that takes its value from a goal with no type,
/// `rule fill(?x) :- src(?x)` of `Hue`, is refused (user, 2027-01-01). No goal can narrow the value:
/// the `check` of the sort is made of this rule.
fn no_proof_for_fill(kb: &mut KnowledgeBase, rid: RuleId, var: &Rc<NodeOccurrence>, relation: Symbol) -> ClauseDisagreement {
    let sort = sort_of_fill_rule(kb, rid).expect("a rule of a sort's `fill`");
    let of_sort = Value::term(own_application(kb, sort));
    let shown = type_display_name_value(kb, &of_sort);
    let own = kb.rule_head_value(rid).head(kb).functor_sym().expect("a rule of a relation");
    let who = var.var_key(kb).map(|d| clause_var_name(kb, rid, d)).expect("a variable of the rule");
    let (who, relation) = (kb.local_name_of(who).to_string(), kb.local_name_of(relation).to_string());
    ClauseDisagreement {
        span: Some(var.span),
        context: column_context(kb, own, 0),
        misfit: Misfit::Said {
            expected: format!("{UNPROVED}, a `{shown}`"),
            actual: format!(
                "the value of `?{who}`, which comes from `{relation}`, whose column has no written type; write \
                 its type there, or write a constructor of `{shown}` in the head",
            ),
        },
    }
}

/// Proposal 077.1 §4 — a goal `SortDomain[A].check(?x, [], ?)` of a rule at its sort's parameter `A`, where
/// neither the rule nor its sort writes the requirement `SortDomain[A]`: a goal that calls the rule
/// reads the rule's head and its requirements, and nothing there says that it tests. A rule of a
/// block tests with the condition of its provision, and is refused where it writes none (§8.7).
fn undeclared_check(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
    body: &[Rc<NodeOccurrence>],
) -> Option<ClauseDisagreement> {
    type Goals = Vec<(Rc<NodeOccurrence>, Value)>;
    fn goals(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut Goals) {
        let Some(expr) = occ.as_expr() else { return };
        if let Expr::Apply { functor, recv_type: Some(recv), .. } = expr {
            if is_domain_check(kb, *functor) {
                out.extend(recv.named_field(kb, "T").map(|at| (Rc::clone(occ), at.to_value())));
            }
        }
        for_each_child(expr, |c| goals(kb, c, out));
    }
    let ClauseSite::Rule { rid, .. } = site else { return None };
    if kb.is_clause_of_a_block(rid) {
        return None;
    }
    let mut written = Vec::new();
    for goal in body {
        goals(kb, goal, &mut written);
    }
    for (goal, at) in written {
        // A goal that leaves a type argument out is at the type of its value (proposal 077.1 §5).
        let value = match goal.as_expr() {
            Some(Expr::Apply { pos_args, .. }) => pos_args.first().cloned(),
            _ => None,
        };
        let at = match value {
            Some(value) if leaves_a_slot_open(kb, &at) => {
                let own = argument_type(kb, st, &value);
                let own = walk_type_deep_value(kb, &st.subst, &own);
                let own = unrigidify_clause_types(kb, rigids, &own);
                at_its_values_type(kb, &at, &own).unwrap_or(at)
            }
            _ => at,
        };
        for param in tested_parameters(kb, rid, &at) {
            if holds_sort_domain_at(kb, site, st, param) {
                continue;
            }
            let named = written_name(kb, site, st, param);
            let of_the_head = rigids.iter().any(|(_, p)| *p == param) || citation_fixes(kb, rid, Var::Global(param));
            if named.is_none() && !of_the_head {
                // No argument of the rule's head: nothing gives it, which `fill_left_out_arguments` says.
                continue;
            }
            let Some(name) = named else {
                return Some(ClauseDisagreement {
                    span: Some(goal.span),
                    context: TypeErrorContext::rule(site.name(kb), RuleField::Body),
                    misfit: Misfit::Said {
                        expected: "the type argument named in the rule's head, as in `?l: List[E]`, and the \
                                   requirement `SortDomain[E]`"
                            .to_string(),
                        actual: "a `check` goal at that type, and a head that gives the argument no name".to_string(),
                    },
                });
            };
            let goal_at = match at.head(kb) {
                ViewHead::Var(_) => format!("the goal `SortDomain[{name}].check(…)`"),
                _ => format!("a `check` goal at a type built of `{name}`"),
            };
            return Some(ClauseDisagreement {
                span: Some(goal.span),
                context: TypeErrorContext::rule(site.name(kb), RuleField::Body),
                misfit: Misfit::Said {
                    expected: format!(
                        "the requirement `SortDomain[{name}]`, which a rule that tests a value at its type \
                         parameter writes in its body"
                    ),
                    actual: format!("{goal_at}, and no such requirement"),
                },
            });
        }
    }
    None
}

/// The type parameters whose `SortDomain` a `check` at `at` reads, in a goal of clause `rid`: the
/// parameter of its sort that `at` is, or each one that the provider of a type built of parameters
/// asks a `SortDomain` of. A goal at a parameter of the rule itself is refused where nothing reads it.
fn tested_parameters(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> Vec<VarId> {
    use crate::kb::fill_derive::DomainMember;
    let held = |kb: &KnowledgeBase, v: Var| match v {
        Var::Global(v) | Var::Rigid(v) => Some(v),
        // The frame's slot, where a typed variable of the head put the parameter there.
        Var::DeBruijn(k) => {
            let globals = kb.rule_globals(rid);
            globals.len().checked_sub(1 + k as usize).map(|i| globals[i])
        }
    };
    if let ViewHead::Var(v) = at.head(kb) {
        return held(kb, v).filter(|v| is_own_sort_parameter(kb, rid, *v)).into_iter().collect();
    }
    let (Some(syms), Ok(at)) = (ProjectionSyms::resolve(kb), crate::kb::node_occurrence::value_to_term(kb, at)) else {
        return Vec::new();
    };
    let mut tested = Vec::new();
    domain_dictionary_at(
        kb,
        &syms,
        DomainMember::Check,
        at,
        &mut |kb, v, want| {
            if want == DomainMember::Check {
                tested.extend(held(kb, v));
            }
            Some(kb.alloc(Term::Var(v)))
        },
        &mut |kb, ty, want| {
            let spec = want.spec(kb)?;
            ground_part_dictionary(kb, &syms, spec, ty)
        },
    );
    tested
}

/// The type that the signature of the operation `functor` writes for the column `slot` of a clause
/// under it: a clause of an operation with no body is its definition (kernel-language §5.3), so
/// `operation same(a: Set[Int64], b: Set[Int64]) -> Bool` types both columns of `rule same(?a, ?b)
/// :- eq(?a, ?b)`. The column after the parameters is the result's.
pub(super) fn signature_type(kb: &KnowledgeBase, functor: Option<Symbol>, slot: SlotKey) -> Option<Value> {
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

pub(super) fn type_names_a_variable(kb: &KnowledgeBase, ty: &Value) -> bool {
    !super::rule_goal_routes::instance_names_no_variable(kb, ty)
}

fn context_var(context: &TypeErrorContext) -> Symbol {
    match context {
        TypeErrorContext::RuleBound { var, .. } => *var,
        _ => unreachable!("a clause's own typed column is a bound of its head"),
    }
}

/// What `occ`, a goal or an expression of the body, says of the variables in it.
fn read_goal(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, pos: BodyPos, read: &mut Reading) {
    use crate::kb::resolve::BuiltinTag;
    if pos == BodyPos::Untyped {
        return;
    }
    let Some(expr) = occ.as_expr() else { return };
    if type_written_as_term(kb, expr) || is_quoted_call(kb, expr) {
        return;
    }
    if let Expr::DotApply { receiver, name, .. } = expr {
        let context = TypeErrorContext::OperationArgument { op_name: *name, param: *name };
        let from = read.typed.len();
        read_typed_argument(kb, receiver, None, Some(context), read);
        read.typed[from..].iter_mut().for_each(|at| at.how = Stands::Receiver);
    }
    if let Some((functor, pos_args, named_args)) = clause_call_parts(expr) {
        let builtin = kb.builtin_of(functor);
        if let (Some(BuiltinTag::Unify | BuiltinTag::StructEq), [a, b]) = (builtin, pos_args) {
            read.joined.push((Rc::clone(a), Rc::clone(b)));
            in_fields(kb, a, &mut Vec::new(), &mut read.in_field);
            in_fields(kb, b, &mut Vec::new(), &mut read.in_field);
            for (side, other) in [(a, b), (b, a)] {
                let Some(d) = side.var_key(kb) else { continue };
                results_in(kb, other, false, &mut |op, ty, inside| {
                    let var = Rc::clone(side);
                    read.in_field.push(InField { var, d, fields: vec![(op, op, ty)], inside });
                });
            }
            read_fields(kb, a, read);
            read_fields(kb, b, read);
            for (side, other) in [(a, b), (b, a)] {
                read_terms_in_fields(kb, side, read);
                let called = other.as_expr().and_then(clause_call_parts).map(|(f, ..)| f);
                if let Some(op) = called.and_then(|f| crate::kb::op_info::lookup_operation_info(kb, f)) {
                    read_term(kb, side, &op.return_type, TermAt::Result(called.expect("a call")), read);
                    read.results.push((Rc::clone(side), Rc::clone(other), false));
                }
            }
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
            if matches!(pos, BodyPos::Goal(_) | BodyPos::GoalTuple(_)) {
                if let (Some(result), true) = (pos_args.get(op.params.len()), builtin.is_none()) {
                    let context = TypeErrorContext::OperationArgument { op_name: functor, param: functor };
                    read_typed_argument(kb, result, Some(&op.return_type), Some(context), read);
                    read_term(kb, result, &op.return_type, TermAt::Result(functor), read);
                    if let Some(d) = result.var_key(kb) {
                        let fields = vec![(functor, functor, op.return_type.clone())];
                        read.in_field.push(InField { var: Rc::clone(result), d, fields, inside: false });
                    }
                }
            }
        } else if builtin.is_none() && kb.entity_field_types(functor).is_none() {
            // `a & b` and `a | b` are the two goals, read below, and no relation that gives a value.
            if !kb.is_goal_connective(functor, pos_args.len()) && !kb.is_goal_conjunction(functor, pos_args.len()) {
                read_relation_goal(kb, functor, pos_args, named_args, read);
            }
        } else if builtin.is_none() && matches!(pos, BodyPos::Goal(_) | BodyPos::GoalTuple(_)) {
            in_fields(kb, occ, &mut Vec::new(), &mut read.in_field);
            read_terms_in_fields(kb, occ, read);
            for_each_part(kb, occ, &mut |field, declared, part| {
                let (entity, field) = field.expect("an entity's field");
                read_typed_argument(kb, part, declared, Some(TypeErrorContext::EntityField { entity, field }), read);
            });
        }
        if let (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), [binder, coll, ..]) = (builtin, pos_args) {
            read.joined.push((Rc::clone(binder), Rc::clone(coll)));
            read.binders.extend(binder.var_key(kb));
            read.drawn.push((Rc::clone(binder), Rc::clone(coll)));
            let called = coll.as_expr().and_then(clause_call_parts).map(|(f, ..)| f);
            if let Some(op) = called.and_then(|f| crate::kb::op_info::lookup_operation_info(kb, f)) {
                read.results.push((Rc::clone(binder), Rc::clone(coll), true));
                if let Some(of_element) = super::written_values::element_type(kb, &op.return_type) {
                    read_term(kb, binder, &of_element, TermAt::Result(called.expect("a call")), read);
                }
            }
        }
        if builtin == Some(BuiltinTag::Not) {
            let mut inside = Reading::default();
            read_children(kb, expr, pos, &mut inside);
            read.negated.push((Rc::clone(occ), inside));
            return;
        }
        // `a | b`, and the choice point that it is a rule over.
        let choice = kb.is_goal_connective(functor, pos_args.len()) && !kb.is_goal_conjunction(functor, pos_args.len());
        if choice || builtin == Some(BuiltinTag::PushChoice) {
            let mut children = Vec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            let positions = child_body_positions(kb, expr, pos, children.len());
            let branch = |(c, p): (&Rc<NodeOccurrence>, BodyPos)| {
                let mut branch = Reading::default();
                read_goal(kb, c, p, &mut branch);
                branch
            };
            read.branches.push(children.iter().zip(positions).map(branch).collect());
            return;
        }
    }
    read_children(kb, expr, pos, read);
}

fn read_children(kb: &KnowledgeBase, expr: &Expr, pos: BodyPos, read: &mut Reading) {
    let mut children = Vec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    let positions = child_body_positions(kb, expr, pos, children.len());
    for (c, p) in children.iter().zip(positions) {
        read_goal(kb, c, p, read);
    }
}

/// What the refusal of a value with no proof says is expected, first; and that of an argument with
/// no value.
const UNPROVED: &str = "a value whose type is proven";
const NO_VALUE: &str = "a value: an operation computes";

/// Does `side`, a side of `a | b`, put its variable `d` anywhere but at columns with no written type?
/// A clause has one type for a variable, and another side may be what gives it.
pub(super) fn side_gives_a_type(kb: &KnowledgeBase, side: &Rc<NodeOccurrence>, d: u32) -> bool {
    fn occurrences(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, d: u32) -> usize {
        let mut n = usize::from(occ.var_key(kb) == Some(d));
        if let Some(expr) = occ.as_expr() {
            for_each_child(expr, |c| n += occurrences(kb, c, d));
        }
        n
    }
    let mut read = Reading::default();
    read_goal(kb, side, BodyPos::Goal(GoalCommit::Top), &mut read);
    let untyped = read.sources().unproved.iter().filter(|(v, _)| *v == d).count();
    untyped < occurrences(kb, side, d)
}

/// Proposal 060 §3 — the goals of `body`, clause `rid`'s, that may give a typed variable of its
/// head a value with no proof, each with those variables: a goal that has one at a column with no
/// written type, and a `<=>` that joins one with a value that has no proof. A goal under a negation
/// gives nothing. `heads`: the typed variables of the head. With no clause, the goals of a
/// constraint, whose variables with a written type are as those of a head (kernel-language §6.2).
pub(super) fn goals_giving_unproved(
    kb: &mut KnowledgeBase,
    rid: Option<RuleId>,
    written: &[(u32, Value)],
    body: &[Rc<NodeOccurrence>],
    heads: &HashSet<u32>,
    var_types: &HashMap<u32, Value>,
) -> Vec<(Rc<NodeOccurrence>, Vec<u32>)> {
    let mut all = Reading::default();
    for goal in body {
        read_goal(kb, goal, BodyPos::Goal(GoalCommit::Top), &mut all);
    }
    let type_of = |_: &mut KnowledgeBase, d: u32| {
        written.iter().find(|(b, _)| *b == d).map(|(_, ty)| ty).or_else(|| var_types.get(&d)).cloned()
    };
    settle_open_fields(kb, &mut all, &type_of);
    let functor = rid.and_then(|rid| kb.rule_head_value(rid).head(kb).functor_sym());
    if let Some(rid) = rid {
        let at_term = terms_of_head(kb, rid);
        note_terms(kb, at_term, TermAt::Head, &mut all);
        head_patterns(kb, rid, functor, &mut all.unproved, &mut HashSet::new());
        for (slot, _, d) in rule_head_var_slots(kb, rid) {
            let typed = heads.contains(&d)
                || signature_type(kb, functor, slot).is_some()
                || functor.is_some_and(|f| declared_column(kb, f, slot).is_some());
            if !typed {
                all.unproved.push((d, Unproved::OwnHead));
            }
        }
    }
    // A part that a made `check` tests is proven for it: the `fill` goal that the test stands for gave
    // the part its value.
    if rid.is_some_and(|rid| is_rule_of_a_made_check(kb, rid)) {
        let tested = caller_fills::tested_by(kb, body, &mut Vec::new());
        all.unproved.retain(|(d, _)| heads.contains(d) || !tested.contains(d));
    }
    let unproved = close_over_joins(kb, &all.sources(), heads);
    let made = made_by_joins(kb, &all.sources(), heads);
    let of_domain = rid.is_some_and(|rid| is_fill_rule(kb, rid) || is_rule_of_a_made_check(kb, rid));
    let own = functor.filter(|_| of_domain).and_then(|f| kb.domain_code_written_in(f)).map(|(sort, _)| sort);
    let mut out = Vec::new();
    let mut sites: Vec<Rc<NodeOccurrence>> = Vec::new();
    fn leaves(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>, out: &mut Vec<Rc<NodeOccurrence>>) {
        let Some(expr) = goal.as_expr() else { return };
        let functor = clause_call_parts(expr).map(|(f, ..)| f);
        if functor.is_some_and(|f| kb.builtin_of(f) == Some(crate::kb::resolve::BuiltinTag::Not)) {
            return;
        }
        let inside = proved_goal_children(kb, expr);
        if inside.is_empty() {
            out.push(Rc::clone(goal));
        }
        inside.iter().for_each(|g| leaves(kb, g, out));
    }
    body.iter().for_each(|g| leaves(kb, g, &mut sites));
    let sources = all.sources();
    for site in sites {
        let mut read = Reading::default();
        read_goal(kb, &site, BodyPos::Goal(GoalCommit::Top), &mut read);
        settle_open_fields(kb, &mut read, &type_of);
        let of_site = Reading { joined: read.joined.clone(), holders: spread_terms(kb, &sources).1, ..Reading::default() };
        let (at_term, _) = spread_terms(kb, &of_site);
        let given = read.unproved.iter().chain(&at_term);
        let mut given: Vec<u32> = given.map(|(d, _)| *d).filter(|d| heads.contains(d)).collect();
        let functor = site.as_expr().and_then(clause_call_parts).map(|(f, ..)| f);
        if functor.is_some_and(|f| kb.builtin_of(f) == Some(crate::kb::resolve::BuiltinTag::Unify)) {
            for (a, b) in &read.joined {
                let mut vars = Vec::new();
                unproved_parts(kb, a, &mut vars);
                unproved_parts(kb, b, &mut vars);
                if vars.iter().any(|d| !heads.contains(d) && unproved.iter().any(|(v, _)| v == d)) {
                    for d in vars.into_iter().filter(|d| heads.contains(d)) {
                        let ty = type_of(kb, d);
                        if !ty.is_some_and(|ty| takes_its_terms(kb, &sources, d, &ty, heads)) {
                            given.push(d);
                        }
                    }
                }
                // A construction whose `check` the load runs is tested before the variable gets it.
                each_joined(kb, a, b, &mut |d, other| {
                    let mut of = Vec::new();
                    unproved_parts(kb, other, &mut of);
                    let mut built = made.iter().any(|(v, _)| of.contains(v) && !heads.contains(v));
                    constructed_in_besides(kb, other, own, &mut |_| built = true);
                    if built && heads.contains(&d) {
                        given.push(d);
                    }
                });
            }
        }
        given.sort_unstable();
        given.dedup();
        if !given.is_empty() {
            out.push((site, given));
        }
    }
    out
}

/// `errors` without each refusal of a value with no proof, and of an argument with no value, that stands inside a goal that another
/// refusal is about: a goal that leaves its column's type open says already to write it.
pub(super) fn leave_unproved_to_refused_goals(
    kb: &KnowledgeBase,
    errors: Vec<(TypeError, Option<crate::span::SourceId>)>,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let unproved = |e: &TypeError| {
        matches!(e, TypeError::Other { expected, .. } if expected.starts_with(UNPROVED) || expected.starts_with(NO_VALUE))
    };
    let goals: Vec<_> = errors
        .iter()
        .filter(|(e, _)| !unproved(e))
        .filter_map(|(e, source)| e.span(kb).map(|at| (at, *source)))
        .collect();
    errors
        .into_iter()
        .filter(|(e, source)| {
            !unproved(e)
                || !e.span(kb).is_some_and(|at| {
                    goals.iter().any(|(goal, s)| s == source && goal.start <= at.start && at.end <= goal.end)
                })
        })
        .collect()
}

/// Is clause `rid` a rule of the `fill` of a sort's domain?
pub(super) fn is_fill_rule(kb: &KnowledgeBase, rid: RuleId) -> bool {
    sort_of_fill_rule(kb, rid).is_some()
}

/// The sort whose `fill` clause `rid` is a rule of.
pub(super) fn sort_of_fill_rule(kb: &KnowledgeBase, rid: RuleId) -> Option<Symbol> {
    let relation = kb.rule_head_value(rid).head(kb).functor_sym()?;
    let (sort, _) = kb.domain_code_written_in(relation)?;
    let syms = kb.sort_domain_member_syms()?;
    let fill = kb.rule_member(sort, kb.canonical_sort_sym(syms.fill_spec), syms.fill)?;
    (fill.relation == relation).then_some(sort)
}

/// The sort that clause `rid` is a provider's rule of, and the type that each of its columns has by
/// what the rule answers, by the column's position: a rule of a sort's own `fill` gives values of the
/// sort at its parameters, and a rule that answers one that a spec declares has the types of that
/// declaration, at the type that the provision writes for the spec's parameter.
///
/// ```text
/// sort LBox[E]  provides SortDomainFill[LBox[E]] where rule fill(lbox(?v)) :- …      -- LBox[E]
/// rule pickT(?x: T)  in sort PickT[T]
/// sort LBox[E]  provides PickT[LBox[E]] where rule pickT(lbox(?v)) :- …              -- LBox[E]
/// ```
///
/// None for a rule that the load makes, whose goals it writes itself.
pub(super) fn columns_by_provision(kb: &mut KnowledgeBase, rid: RuleId) -> Option<(Symbol, Vec<(usize, Value)>)> {
    if let Some(sort) = sort_of_written_fill_rule(kb, rid) {
        let own = Value::term(own_application(kb, sort));
        return Some((sort, vec![(0, own)]));
    }
    let relation = kb.rule_head_value(rid).head(kb).functor_sym()?;
    if kb.domain_code_written_in(relation).is_some() {
        return None;
    }
    let mut answered = kb.rule_members_of_relation(relation).map(|(key, _)| key);
    let (provider, spec, member) = answered.next()?;
    if answered.next().is_some() {
        return None;
    }
    drop(answered);
    let provider = provider.sym();
    let declared = kb.declared_columns.get(&member)?.clone();
    let mut rows = provides_rows_of_provider(kb, provider).filter(|row| kb.canonical_sort_sym(row.spec_base) == spec);
    let view = rows.next()?.spec_view;
    if rows.next().is_some() {
        return None;
    }
    drop(rows);
    let mut at = Substitution::new();
    for param in kb.type_param_syms_of(spec).to_vec() {
        if let (Some(var), Some(ty)) = (type_param_global_var(kb, param), provision_binding_value_at_param(kb, param, &view)) {
            let ty = type_params_as_vars(kb, &ty);
            at.bind_value(kb, var, ty);
        }
    }
    let columns = declared
        .into_iter()
        .map(|(i, ty)| {
            let ty = type_params_as_vars(kb, &Value::term(ty));
            (i, walk_type_deep_value(kb, &at, &ty))
        })
        .collect();
    Some((provider, columns))
}

/// A COLUMN THAT A PROVIDER'S RULE LEAVES WITHOUT A TYPE has the one that the declaration gives it:
/// a goal on the rule reads the declaration, so its value is taken as proven there.
///
/// ```text
/// sort Pick[T] rule pick(?x: T) end
/// sort Can … provides Pick[Can] where rule pick(?x) :- src(?x) end        -- `?x: Can`
/// ```
///
/// Not a `fill` rule, whose declaration has no type.
pub(super) fn write_declared_column_types(kb: &mut KnowledgeBase) {
    if kb.declared_columns.is_empty() {
        return;
    }
    for rid in kb.live_rule_ids() {
        if rule_body_is_typed_once(kb, rid) || sort_of_written_fill_rule(kb, rid).is_some() {
            continue;
        }
        let Some((_, columns)) = columns_by_provision(kb, rid) else { continue };
        for (slot, _, var) in rule_head_var_slots(kb, rid) {
            let SlotKey::Pos(i) = slot else { continue };
            let Some((_, ty)) = columns.iter().find(|(at, _)| *at == i) else { continue };
            if !kb.rule_type_bounds(rid).iter().any(|(of, _)| *of == var) {
                kb.add_rule_type_bound(rid, var, ty.clone());
            }
        }
    }
}

/// Is `written`, the type that clause `rid` writes for a column, the one that its declaration gives,
/// `declared`? Each parameter of the provider's sort is a type of its own.
fn is_the_declared_type(kb: &mut KnowledgeBase, rid: RuleId, provider: Symbol, declared: &Value, written: &Value) -> bool {
    let mut at = Substitution::new();
    for param in kb.type_param_syms_of(provider).to_vec() {
        if let Some(var) = type_param_global_var(kb, param) {
            let rigid = kb.fresh_var(var.name());
            let rigid = Value::term(kb.alloc(Term::Var(Var::Rigid(rigid))));
            at.bind_value(kb, var, rigid);
        }
    }
    let frame: Vec<VarId> = kb.rule_globals(rid).to_vec().iter().rev().map(|v| kb.fresh_var(v.name())).collect();
    let (written, _) = crate::kb::node_occurrence::open_value_type(kb, written, &frame);
    let mut sides = [declared.clone(), written].into_iter().map(|ty| {
        let ty = type_params_as_vars(kb, &ty);
        walk_type_deep_value(kb, &at, &ty)
    });
    let (declared, written) = (sides.next().expect("two sides"), sides.next().expect("two sides"));
    drop(sides);
    unify_types(kb, &mut Substitution::new(), &declared, &written)
}

/// A PROVIDER'S RULE WRITES A COLUMN'S TYPE only where the sort's own rule writes one, and then the
/// same one: a goal on the rule reads that one (`relation::rule_goal_columns`), and a value that it
/// lets through is tested by nothing.
///
/// ```text
/// sort Pick[T] rule pick(?x) end
/// sort Can … provides Pick[Can] where rule pick(?x: Can) :- true end      -- refused
/// rule seven(?x) :- src(?x), Pick[Can].pick(?x)                           -- answered 7 over src(7)
/// ```
pub(super) fn refuse_undeclared_column_types(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    for rid in kb.live_rule_ids() {
        if rule_body_is_typed_once(kb, rid) || kb.rule_type_bounds(rid).is_empty() || kb.is_clause_of_a_refused_load(rid) {
            continue;
        }
        let Some(relation) = kb.rule_head_value(rid).head(kb).functor_sym() else { continue };
        if own_domain_code(kb, rid) == Some(crate::kb::WrittenIn::Made) || is_rule_of_a_made_check(kb, rid) {
            continue;
        }
        let answered: Vec<(Symbol, Symbol)> =
            kb.rule_members_of_relation(relation).map(|((_, spec, member), _)| (spec, member)).collect();
        let by_provision = columns_by_provision(kb, rid);
        for (spec, member) in answered {
            let declared = rule_goal_columns_unopened(kb, member, ColumnsOf::Goal).unwrap_or_default();
            let written = kb.rule_type_bounds(rid).to_vec();
            for (slot, column, var) in rule_head_var_slots(kb, rid) {
                let Some((_, ty)) = written.iter().find(|(of, _)| *of == var) else { continue };
                let at = kb.rule_head_span(rid);
                if declared.iter().any(|(at, _)| *at == slot) {
                    let of = by_provision.as_ref().and_then(|(provider, columns)| {
                        let (_, ty) = columns.iter().find(|(i, _)| slot == SlotKey::Pos(*i))?;
                        Some((*provider, ty.clone()))
                    });
                    if let Some((provider, expected)) = of {
                        if !is_the_declared_type(kb, rid, provider, &expected, ty) {
                            let SlotKey::Pos(i) = slot else { unreachable!("found at a position") };
                            let context = column_context(kb, relation, i);
                            let error = TypeError::TypeMismatch {
                                span: at.map(|s| s.span),
                                context,
                                expected,
                                actual: ty.clone(),
                                site: TypeError::here(),
                                quoted: None,
                            };
                            refused.push((error, at.map(|s| s.source)));
                        }
                    }
                    continue;
                }
                refused.push((
                    TypeError::ColumnTypeNotDeclared {
                        span: at.map(|s| s.span),
                        spec,
                        member,
                        column,
                        written: ty.clone(),
                    },
                    at.map(|s| s.source),
                ));
            }
        }
    }
    refused
}

/// The variables in the patterns that clause `rid` has at the columns of [`columns_by_provision`].
pub(super) fn vars_of_provided_patterns(kb: &mut KnowledgeBase, rid: RuleId) -> HashSet<u32> {
    let Some((_, columns)) = columns_by_provision(kb, rid) else { return HashSet::new() };
    let mut vars = Vec::new();
    if let Value::Term { id, .. } = kb.rule_head_value(rid) {
        if let Term::Fn { pos_args, .. } = kb.get_term(*id) {
            for (i, _) in &columns {
                match pos_args.get(*i) {
                    Some(a) if !matches!(kb.get_term(*a), Term::Var(_)) => head_var_keys(kb, *a, &mut vars),
                    _ => {}
                }
            }
        }
    }
    vars.into_iter().collect()
}

/// The sort whose `fill` rule, one that the program writes, clause `rid` is, or is copied from as a
/// rule of the sort's `check`.
fn sort_of_written_fill_rule(kb: &KnowledgeBase, rid: RuleId) -> Option<Symbol> {
    if own_domain_code(kb, rid) == Some(crate::kb::WrittenIn::Made) {
        return None;
    }
    sort_of_fill_rule(kb, rid).or_else(|| {
        let relation = kb.rule_head_value(rid).head(kb).functor_sym()?;
        let (sort, _) = kb.domain_code_written_in(relation)?;
        is_rule_of_a_made_check(kb, rid).then_some(sort)
    })
}

/// The variable that stands for the whole value in the head of clause `rid`, a `fill` rule that the
/// program writes, with the type of the sort: `?x` of `rule fill(?x) :- …`. None where the head
/// writes a type for it, which [`refuse_undeclared_column_types`] refuses.
pub(super) fn value_of_fill_rule(kb: &mut KnowledgeBase, rid: RuleId) -> Option<(u32, Value)> {
    let sort = sort_of_written_fill_rule(kb, rid).filter(|_| is_fill_rule(kb, rid))?;
    let d = given_by_fill_rule(kb, rid).into_iter().find(|(_, field)| field.is_none())?.0;
    let untyped = !kb.rule_type_bounds(rid).iter().any(|(of, _)| *of == d);
    untyped.then(|| (d, Value::term(own_application(kb, sort))))
}

/// Is clause `rid` a rule of a `check` that the load makes from the `fill` rules that a sort writes?
/// The `fill` rule it is copied from is judged, as the program's own.
pub(super) fn is_rule_of_a_made_check(kb: &KnowledgeBase, rid: RuleId) -> bool {
    let Some(relation) = kb.rule_head_value(rid).head(kb).functor_sym() else { return false };
    kb.domain_code_written_in(relation)
        .is_some_and(|(sort, _)| kb.made_provision_at(sort, crate::kb::fill_derive::DomainMember::Check).is_some())
        && !is_fill_rule(kb, rid)
}

/// The variables in the patterns of clause `rid`'s head, and, where the head is an entity's, every
/// one: a field of a closed type holds a value of it wherever the construction was made.
fn head_patterns(
    kb: &KnowledgeBase,
    rid: RuleId,
    functor: Option<Symbol>,
    unproved: &mut Vec<(u32, Unproved)>,
    typed: &mut HashSet<u32>,
) {
    fn vars(kb: &KnowledgeBase, t: TermId, open: bool, out: &mut Vec<(u32, bool)>) {
        match kb.get_term(t) {
            Term::Var(Var::DeBruijn(d)) => out.push((*d, open)),
            Term::Fn { functor, pos_args, named_args, .. } => {
                let fields = kb.entity_field_types(*functor).unwrap_or_default();
                for (i, a) in pos_args.iter().enumerate() {
                    let ty = fields.get(i).map(|(_, t)| t);
                    vars(kb, *a, open && ty.is_none_or(|t| type_names_a_variable(kb, t)), out);
                }
                for (k, a) in named_args {
                    let ty = fields.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k)).map(|(_, t)| t);
                    vars(kb, *a, open && ty.is_none_or(|t| type_names_a_variable(kb, t)), out);
                }
            }
            _ => {}
        }
    }
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return };
    let Term::Fn { pos_args, named_args, .. } = kb.get_term(*id) else { return };
    let declared = functor
        .is_some_and(|f| kb.entity_field_types(f).is_some() || crate::kb::op_info::lookup_operation_info(kb, f).is_some());
    let entity = functor.is_some_and(|f| kb.entity_field_types(f).is_some());
    for (i, a) in pos_args.iter().chain(named_args.iter().map(|(_, a)| a)).enumerate() {
        let declared = declared || functor.is_some_and(|f| declared_column(kb, f, SlotKey::Pos(i)).is_some());
        let bare = matches!(kb.get_term(*a), Term::Var(_));
        if bare && !entity {
            continue;
        }
        let mut found = Vec::new();
        vars(kb, *a, !declared, &mut found);
        for (d, open) in found {
            if open {
                unproved.push((d, Unproved::OwnHead));
            } else {
                typed.insert(d);
            }
        }
    }
}

/// Notes the constructions that the heads of the run's rules and facts write at a typed position
/// ([`super::written_values`]).
pub(super) fn note_head_values(kb: &mut KnowledgeBase) {
    if !kb.a_sort_writes_its_fill() {
        return;
    }
    for rid in kb.live_rule_ids() {
        if rule_body_is_typed_once(kb, rid) || kb.is_clause_of_a_refused_load(rid) {
            continue;
        }
        let Some(at) = kb.rule_head_span(rid) else { continue };
        let mut read = Reading::default();
        head_constructions(kb, rid, &mut read);
        for (value, ty, context) in std::mem::take(&mut read.at_own_fill) {
            note_narrower_in_head(kb, (value, ty, context), at);
        }
        // No test at the type narrows such a pattern (`caller_fills::with_narrows`).
        for (i, pattern, ty) in provided_patterns(kb, rid) {
            let at = crate::kb::node_occurrence::value_to_term(kb, &ty).expect("a column's type is a term");
            let at = dealias_type(kb, at);
            if type_vars_of(kb, &ty).is_empty() && !type_provides(kb, at, crate::kb::fill_derive::DomainMember::Check) {
                let relation = kb.head_functor(kb.rule_head(rid)).expect("a pattern stands in a relation's head");
                let context = column_context(kb, relation, i);
                constructed_in(kb, &pattern, &mut |of| read.written.push((Rc::clone(of), context.clone())));
            }
        }
        for (value, context) in read.written {
            let sort = constructs_at_written_fill(kb, &value).expect("read as one");
            let ty = Value::term(own_application(kb, sort));
            kb.written_values.push(WrittenValue { value, ty, sort, context, at, var: None, no_goals: false });
        }
    }
}

/// Notes each construction in a value that a head writes at a type which names a sort listed by its
/// `fill` rules ([`parts_at`]): `circle(r: 5)` in `fact ks(holder(s: circle(r: 5)))`, for `entity
/// holder(s: Shape)`. Such a sort has no constructors, so the value is of one that refines it.
fn note_narrower_in_head(kb: &mut KnowledgeBase, value: AtType, at: crate::span::SourceSpan) {
    let mut stack = vec![value];
    while let Some(here) = stack.pop() {
        if let Some(parts) = parts_at(kb, &here) {
            stack.extend(parts);
            continue;
        }
        let (value, ty, context) = here;
        let Some(sort) = value.as_expr().and_then(clause_call_parts).and_then(|(f, ..)| kb.sort_of_constructor(f)) else {
            continue;
        };
        let (have, want) = (kb.make_sort_ref(sort), crate::kb::node_occurrence::value_to_term(kb, &ty));
        let Ok(want) = want else { continue };
        if let Some(Narrower::Value(sort)) = narrower_at(kb, have, want) {
            kb.written_values.push(WrittenValue { value, ty, sort, context, at, var: None, no_goals: false });
        }
    }
}

/// The patterns with a variable that the head of clause `rid`, a provider's rule, has at a column
/// that the spec's declaration types, where a construction in it is of a sort that writes its `fill`
/// rules, each with the column's position and its type: `rule mk(pair(red, ?b)) :- …` for `rule
/// mk(?x: T)`. What the rule gives a caller's new variable there is a value of the type, as what
/// `?p <=> pair(red, ?b)` gives a typed variable `?p` is.
pub(super) fn provided_patterns(kb: &mut KnowledgeBase, rid: RuleId) -> Vec<(usize, Rc<NodeOccurrence>, Value)> {
    if !kb.a_sort_writes_its_fill() || sort_of_written_fill_rule(kb, rid).is_some() {
        return Vec::new();
    }
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return Vec::new() };
    let head = materialize_from_handle(kb, *id);
    let Some((_, pos_args, _)) = head.as_expr().and_then(clause_call_parts) else { return Vec::new() };
    let mut with_variable: Vec<(usize, Rc<NodeOccurrence>)> = Vec::new();
    for (i, arg) in pos_args.iter().enumerate() {
        let (mut vars, mut of_written_fill) = (HashSet::new(), false);
        all_vars(kb, arg, &mut vars);
        constructed_in(kb, arg, &mut |_| of_written_fill = true);
        if of_written_fill && !vars.is_empty() {
            with_variable.push((i, Rc::clone(arg)));
        }
    }
    if with_variable.is_empty() {
        return Vec::new();
    }
    let Some((_, columns)) = columns_by_provision(kb, rid) else { return Vec::new() };
    with_variable
        .into_iter()
        .filter_map(|(i, arg)| columns.iter().find(|(c, _)| *c == i).map(|(_, ty)| (i, arg, ty.clone())))
        .collect()
}

/// The column of `relation` at `i`, as a refusal names it: one that a provider's rule answers by the
/// rule that the spec declares.
fn column_context(kb: &mut KnowledgeBase, relation: Symbol, i: usize) -> TypeErrorContext {
    let declared = kb.rule_members_of_relation(relation).map(|((_, _, member), _)| member).next();
    TypeErrorContext::RuleColumn { relation: declared.unwrap_or(relation), column: kb.intern(&format!("_{}", i + 1)) }
}

/// The constructions that the head of clause `rid` writes at a typed position: at a field of an
/// entity, and, where it has no variable, at a column that a declaration types. One with a variable
/// at such a column is a pattern, which a goal's value meets.
fn head_constructions(kb: &mut KnowledgeBase, rid: RuleId, read: &mut Reading) {
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return };
    let head = materialize_from_handle(kb, *id);
    let Some((functor, pos_args, _)) = head.as_expr().and_then(clause_call_parts) else { return };
    if kb.entity_field_types(functor).is_some() {
        read_fields(kb, &head, read);
        // The fields of the head itself are compared with their types by `check_entity_facts`; and a
        // variable in one is a pattern's.
        let own = |v: &Rc<NodeOccurrence>| {
            let (_, pos_args, named_args) = head.as_expr().and_then(clause_call_parts).expect("read above");
            pos_args.iter().chain(named_args.iter().map(|(_, a)| a)).any(|a| Rc::ptr_eq(a, v))
        };
        read.at_own_fill.retain(|(v, ..)| {
            let mut vars = HashSet::new();
            all_vars(kb, v, &mut vars);
            vars.is_empty() && !own(v)
        });
        return;
    }
    if kb.domain_code_written_in(functor).is_some() {
        return;
    }
    let result = crate::kb::op_info::lookup_operation_info(kb, functor).map(|op| op.return_type);
    for (i, arg) in pos_args.iter().enumerate() {
        let slot = SlotKey::Pos(i);
        let typed = declared_column(kb, functor, slot).is_some()
            || result.is_some() && signature_type(kb, Some(functor), slot).is_some();
        let mut vars = HashSet::new();
        all_vars(kb, arg, &mut vars);
        if typed && vars.is_empty() {
            let context = column_context(kb, functor, i);
            let ty = declared_column(kb, functor, slot).map(|(ty, _)| ty).filter(|ty| !type_names_a_variable(kb, ty));
            read_typed_argument(kb, arg, ty.as_ref(), Some(context), read);
        } else if !typed {
            read_whole_fields(kb, arg, read);
        }
    }
}

/// The constructions with no variable that stand at a typed field in `occ`, which a head writes at a
/// column with no type: `hb` in `fact p(bx(v: hb))`, for `entity bx(v: Hue)`. One with a variable is
/// a part of a pattern.
fn read_whole_fields(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, read: &mut Reading) {
    for_each_part(kb, occ, &mut |field, declared, part| {
        let mut vars = HashSet::new();
        all_vars(kb, part, &mut vars);
        match (field, declared) {
            (Some((entity, field)), Some(ty)) if vars.is_empty() => {
                read_typed_argument(kb, part, Some(ty), Some(TypeErrorContext::EntityField { entity, field }), read);
            }
            _ => read_whole_fields(kb, part, read),
        }
    });
}

/// Is `expr` a call held as data, `quoted(term: …)` (proposal 068 §1.3)? Nothing in it is computed.
pub(super) fn is_quoted_call(kb: &KnowledgeBase, expr: &Expr) -> bool {
    clause_call_parts(expr).is_some_and(|(f, ..)| kb.is_quote_functor(f))
}

/// Does a position of the type `ty` take every value: `Term`, and an occurrence, which is quoted.
fn takes_every_value(kb: &KnowledgeBase, ty: &Value) -> bool {
    is_reflect_term_type(kb, ty)
        || sort_functor_of_view(kb, ty).is_some_and(|s| kb.qualified_name_of(s) == "anthill.reflect.NodeOccurrence")
}

/// Proposal 060 §3 — the arguments of an operation that are new: in no rule head, and in no goal
/// before the call.
struct NewVariables<'a> {
    head: &'a HashSet<u32>,
    seen: HashSet<u32>,
    /// Each with the operation and the parameter that it is passed at.
    found: Vec<(Rc<NodeOccurrence>, Symbol, Symbol)>,
}

impl NewVariables<'_> {
    fn goal(&mut self, kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, pos: BodyPos) {
        use crate::kb::resolve::BuiltinTag;
        let Some(expr) = occ.as_expr() else { return };
        let mut children = Vec::new();
        for_each_child(expr, |c| children.push(Rc::clone(c)));
        let positions = child_body_positions(kb, expr, pos, children.len());
        let connective = positions.iter().any(|p| matches!(p, BodyPos::Goal(_) | BodyPos::GoalTuple(_)));
        if connective {
            let conjunction = clause_call_parts(expr).is_none_or(|(f, args, _)| {
                kb.is_goal_conjunction(f, args.len()) || matches!(pos, BodyPos::GoalTuple(_))
                    || matches!(kb.builtin_of(f), Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn | BuiltinTag::ForallImpl))
            });
            let before = self.seen.clone();
            for (c, p) in children.iter().zip(positions) {
                let outer = self.seen.clone();
                if !conjunction {
                    self.seen = before.clone();
                }
                match p {
                    BodyPos::Goal(_) | BodyPos::GoalTuple(_) => self.goal(kb, c, p),
                    _ => {
                        self.value(kb, c);
                        all_vars(kb, c, &mut self.seen);
                    }
                }
                if !conjunction {
                    self.seen.extend(outer);
                }
            }
            return;
        }
        self.value(kb, occ);
        all_vars(kb, occ, &mut self.seen);
    }

    /// The calls in `occ`.
    fn value(&mut self, kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) {
        use crate::kb::resolve::BuiltinTag;
        let Some(expr) = occ.as_expr() else { return };
        if type_written_as_term(kb, expr) || is_quoted_call(kb, expr) || matches!(expr, Expr::Lambda { .. }) {
            return;
        }
        if let Some((functor, pos_args, named_args)) = clause_call_parts(expr) {
            let joins = matches!(
                kb.builtin_of(functor),
                Some(BuiltinTag::Unify | BuiltinTag::StructEq | BuiltinTag::StructNeq)
            );
            let op = crate::kb::op_info::lookup_operation_info(kb, functor).filter(|_| !joins);
            for (i, (param, ty)) in op.iter().flat_map(|op| op.params.iter().enumerate()) {
                let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*param));
                let Some(arg) = pos_args.get(i).or(named.map(|(_, a)| a)) else { continue };
                if takes_every_value(kb, ty) {
                    continue;
                }
                let mut vars = Vec::new();
                value_vars(kb, arg, &mut vars);
                for var in vars {
                    let d = var.var_key(kb).expect("a variable");
                    if !self.head.contains(&d) && !self.seen.contains(&d) {
                        self.found.push((var, functor, *param));
                    }
                }
            }
        }
        for_each_child(expr, |c| self.value(kb, c));
    }
}

/// The variables of a value: through constructions, not into a call.
fn value_vars(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut Vec<Rc<NodeOccurrence>>) {
    if occ.var_key(kb).is_some() {
        out.push(Rc::clone(occ));
        return;
    }
    for_each_part(kb, occ, &mut |_, _, part| value_vars(kb, part, out));
}

pub(super) fn all_vars(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut HashSet<u32>) {
    out.extend(occ.var_key(kb));
    if let Some(expr) = occ.as_expr() {
        for_each_child(expr, |c| all_vars(kb, c, out));
    }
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
    let clauses: Vec<(RuleId, Vec<(SlotKey, Symbol, u32)>, Vec<(u32, Value)>)> = kb
        .rules_by_functor_iter(relation)
        .map(|rid| (rid, rule_head_var_slots(kb, rid), kb.rule_type_bounds(rid).to_vec()))
        .collect();
    // The rules of a sort's own `fill` give values of the sort, each judged where it is written: a
    // goal on them in another of them, `fill(?p)`, is as `SortDomainFill[Nat].fill(?p)`.
    if clauses.first().is_some_and(|(rid, ..)| is_fill_rule(kb, *rid)) {
        return;
    }
    // A rule that a spec declares: its clauses are its providers'.
    if clauses.is_empty() {
        for (i, arg) in pos_args.iter().enumerate() {
            if let Some((ty, column)) = declared_column(kb, relation, SlotKey::Pos(i)) {
                let context = TypeErrorContext::RuleColumn { relation, column };
                read_typed_argument(kb, arg, Some(&ty), Some(context), read);
                read_term(kb, arg, &ty, TermAt::Column(relation), read);
            }
        }
        return;
    }
    let columns = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| (SlotKey::Pos(i), a))
        .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), a)));
    for (slot, arg) in columns {
        if let Some((ty, column)) = declared_column(kb, relation, slot) {
            let context = TypeErrorContext::RuleColumn { relation, column };
            read_typed_argument(kb, arg, Some(&ty), Some(context), read);
            read_term(kb, arg, &ty, TermAt::Column(relation), read);
            continue;
        }
        let mut every_clause = true;
        for (rid, slots, bounds) in &clauses {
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
                    read_term(kb, arg, ty, TermAt::Column(relation), read);
                }
                None => {
                    let pattern = head_column(kb, *rid, slot);
                    let column = match slot {
                        SlotKey::Pos(_) => label.unwrap_or(relation),
                        SlotKey::Named(name) => name,
                    };
                    every_clause &=
                        pattern.is_some_and(|p| read_against_pattern(kb, (relation, column), arg, p, bounds, read));
                }
            }
        }
        // `narrow` and `narrowAndFill` test what stands there, and give it no other value.
        let tested = slot == SlotKey::Pos(0) && is_narrow(kb, relation);
        if !every_clause && !tested {
            read_fields(kb, arg, read);
            let mut vars = Vec::new();
            unproved_parts(kb, arg, &mut vars);
            read.unproved.extend(vars.into_iter().map(|d| (d, Unproved::Goal(relation))));
        }
    }
}

/// Is `ty` the type `Term`, or is one of its type arguments or components, at any depth? A function is
/// no value that holds one.
fn holds_term(kb: &KnowledgeBase, ty: &Value) -> bool {
    is_reflect_term_type(kb, ty)
        || match extract_type(kb, ty) {
            TypeExtractor::Parameterized { bindings, .. } => bindings.iter().any(|(_, t)| holds_term(kb, t)),
            TypeExtractor::NamedTuple(fields) => fields.iter().any(|(_, t)| holds_term(kb, t)),
            _ => false,
        }
}

/// Does a value at `have` stand at `want` with each part that `have` has at `Term` at `Term` there too?
fn keeps_terms(kb: &KnowledgeBase, have: &Value, want: &Value) -> bool {
    if is_reflect_term_type(kb, want) || !holds_term(kb, have) {
        return true;
    }
    let same = |a: Symbol, b: Symbol| short_name_of(kb.local_name_of(a)) == short_name_of(kb.local_name_of(b));
    let all = |have: Vec<(Symbol, Value)>, want: Vec<(Symbol, Value)>| {
        have.iter().all(|(k, h)| match want.iter().find(|(n, _)| same(*k, *n)) {
            Some((_, w)) => keeps_terms(kb, h, w),
            None => !holds_term(kb, h),
        })
    };
    match (extract_type(kb, have), extract_type(kb, want)) {
        (
            TypeExtractor::Parameterized { base: h, bindings: have },
            TypeExtractor::Parameterized { base: w, bindings: want },
        ) => kb.canonical_sort_sym(h) == kb.canonical_sort_sym(w) && all(have.to_vec(), want.to_vec()),
        (TypeExtractor::NamedTuple(have), TypeExtractor::NamedTuple(want)) => all(have.to_vec(), want.to_vec()),
        _ => false,
    }
}

/// `occ` stands where `at` writes the type `ty`: noted where a variable in it may get any value.
fn read_term(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, ty: &Value, at: TermAt, read: &mut Reading) {
    let mut vars = HashSet::new();
    all_vars(kb, occ, &mut vars);
    let bare = occ.var_key(kb).is_some();
    if !vars.is_empty() && (!bare || holds_term(kb, ty)) {
        read.at_terms.push((Rc::clone(occ), ty.clone(), at));
    }
}

/// [`read_term`] at each field of the constructions in `occ` whose type names no parameter.
fn read_terms_in_fields(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, read: &mut Reading) {
    for_each_part(kb, occ, &mut |field, declared, part| match (field, declared) {
        (Some((entity, field)), Some(ty)) => read_term(kb, part, ty, TermAt::Field(entity, field), read),
        _ => read_terms_in_fields(kb, part, read),
    });
}

/// The variables of `occ`, at the type `ty` where one is known, that stand at a type which is `Term` or
/// holds it, each with that type: itself, or a part of a construction, as `?x` of `some(?x)` at
/// `Option[Term]`. At `Term` itself a construction says nothing of its parts, but for a field of a
/// closed type.
///
/// ```text
/// entity held(o: Option[Term])
/// rule q(1) :- held(o: some(?x)), colour(?x)      -- `?x` may be any value
/// ```
fn vars_at_term(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>, ty: Option<&Value>, out: &mut Vec<(u32, Rc<NodeOccurrence>, Value)>) {
    let any = ty.is_some_and(|ty| is_reflect_term_type(kb, ty));
    if let Some(d) = occ.var_key(kb) {
        out.extend(ty.filter(|ty| holds_term(kb, ty)).map(|ty| (d, Rc::clone(occ), ty.clone())));
        return;
    }
    let mut parts: Vec<(Rc<NodeOccurrence>, Option<Value>)> = Vec::new();
    for_each_part(kb, occ, &mut |_, declared, part| {
        let inherited = any.then(|| ty.expect("known to be `Term`"));
        // A generic part at a known type is read below.
        if declared.is_some() || any || ty.is_none() {
            parts.push((Rc::clone(part), declared.or(inherited).cloned()));
        }
    });
    if let Some(ty) = ty.filter(|_| !any) {
        let typed = super::written_values::typed_parts(kb, occ, ty).unwrap_or_default();
        parts.extend(typed.into_iter().map(|(part, ty)| (part, Some(ty))));
    }
    for (part, ty) in parts {
        vars_at_term(kb, &part, ty.as_ref(), out);
    }
}

/// Each variable that `read` has at `Term` has a value with no proof at another type.
fn settle_terms(kb: &mut KnowledgeBase, read: &mut Reading) {
    for (occ, ty, at) in std::mem::take(&mut read.at_terms) {
        let mut vars = Vec::new();
        vars_at_term(kb, &occ, Some(&ty), &mut vars);
        for (d, var, ty) in vars {
            if is_reflect_term_type(kb, &ty) {
                read.given_at.push(Rc::as_ptr(&var));
            }
            note_terms(kb, vec![(d, ty)], at, read);
        }
    }
}

/// Notes `vars`, each at a type that is `Term` or holds it.
fn note_terms(kb: &KnowledgeBase, vars: Vec<(u32, Value)>, at: TermAt, read: &mut Reading) {
    for (d, ty) in vars {
        match is_reflect_term_type(kb, &ty) {
            true => read.unproved.push((d, Unproved::AtTerm(at))),
            false => read.holders.push((d, ty, at)),
        }
    }
}

/// What the joins of `read` take out of a value at a type that holds `Term`: the variables that may get
/// any value by it, and every variable at such a type.
///
/// ```text
/// entity held(o: Option[Term], l: List[Term])
/// rule q(1) :- held(o: ?o), ?o <=> some(?x), colour(?x)          -- `?x` may be any value
/// rule q(1) :- held(l: ?l), (forall ?x in ?l: colour(?x))        -- and here
/// ```
fn spread_terms(kb: &mut KnowledgeBase, read: &Reading) -> (Vec<(u32, Unproved)>, Vec<(u32, Value, TermAt)>) {
    let mut holders = read.holders.clone();
    // The holder that each was taken out of. A variable taken out of a value that it holds itself,
    // `?x <=> nest(?x)`, has no value, and its type may grow without an end.
    let mut out_of: Vec<Option<usize>> = vec![None; holders.len()];
    let mut unproved = Vec::new();
    let mut next = 0;
    while let Some((d, ty, at)) = holders.get(next).cloned() {
        next += 1;
        let mut found = Vec::new();
        for (a, b) in &read.joined {
            if is_drawn(read, a, b) {
                if b.var_key(kb) == Some(d) {
                    let of_element = super::written_values::element_type(kb, &ty);
                    vars_at_term(kb, a, of_element.as_ref(), &mut found);
                }
                continue;
            }
            let mut others = Vec::new();
            each_joined(kb, a, b, &mut |v, other| others.extend((v == d).then(|| Rc::clone(other))));
            for other in others {
                vars_at_term(kb, &other, Some(&ty), &mut found);
            }
        }
        for (v, _, ty) in found {
            let in_itself = std::iter::successors(Some(next - 1), |&i| out_of[i]).any(|i| holders[i].0 == v);
            if is_reflect_term_type(kb, &ty) {
                unproved.push((v, Unproved::AtTerm(at)));
            } else if !in_itself
                && !holders.iter().any(|(h, t, _)| *h == v && views_structurally_equal(kb, t, &ty)) {
                holders.push((v, ty, at));
                out_of.push(Some(next - 1));
            }
        }
    }
    (unproved, holders)
}

fn is_drawn(read: &Reading, a: &Rc<NodeOccurrence>, b: &Rc<NodeOccurrence>) -> bool {
    read.drawn.iter().any(|(binder, coll)| Rc::ptr_eq(binder, a) && Rc::ptr_eq(coll, b))
}

/// Is each part of the value of `d` that has no proof at `Term` in `want`, the type it stands at? `Term`
/// takes every value, so such a part needs none there.
///
/// ```text
/// rule q(1) :- tv(?t), ?l <=> [?t], terms(?l)     -- over `terms(?l: List[Term])`
/// ```
fn takes_its_terms(kb: &mut KnowledgeBase, read: &Reading, d: u32, want: &Value, proven: &HashSet<u32>) -> bool {
    takes_terms_asked(kb, read, d, want, proven, &mut Vec::new())
}

/// [`takes_its_terms`]; `asked`, the variables whose answer waits for this one's: a variable joined to
/// one of them gets nothing by that join that is not read there.
fn takes_terms_asked(
    kb: &mut KnowledgeBase,
    read: &Reading,
    d: u32,
    want: &Value,
    proven: &HashSet<u32>,
    asked: &mut Vec<u32>,
) -> bool {
    asked.push(d);
    let takes = takes_terms_now(kb, read, d, want, proven, asked);
    asked.pop();
    takes
}

fn takes_terms_now(
    kb: &mut KnowledgeBase,
    read: &Reading,
    d: u32,
    want: &Value,
    proven: &HashSet<u32>,
    asked: &mut Vec<u32>,
) -> bool {
    if is_reflect_term_type(kb, want) {
        return true;
    }
    if !holds_term(kb, want) {
        return false;
    }
    let (at_term, holders) = spread_terms(kb, read);
    if read.unproved.iter().chain(&at_term).any(|(v, _)| *v == d)
        || holders.iter().any(|(v, ty, _)| *v == d && !keeps_terms(kb, ty, want))
    {
        return false;
    }
    // Those that have no proof by something else than `d` itself.
    let mut passed = proven.clone();
    passed.insert(d);
    let unproved = close_over_joins(kb, read, &passed);
    let has_none = |v: u32| unproved.iter().any(|(u, _)| *u == v);
    for (a, b) in &read.joined {
        for (side, other) in [(a, b), (b, a)] {
            let (mut own, mut others) = (Vec::new(), Vec::new());
            unproved_parts(kb, side, &mut own);
            unproved_parts(kb, other, &mut others);
            if !own.contains(&d) || !others.iter().any(|v| has_none(*v)) {
                continue;
            }
            let drawn = is_drawn(read, a, b);
            // The variable of a quantifier has its value from the collection, and the collection's elements
            // are what the variable stands for.
            let from_it = drawn && Rc::ptr_eq(side, a);
            if side.var_key(kb).is_none() || from_it {
                return false;
            }
            let at = if drawn { super::written_values::element_type(kb, want) } else { Some(want.clone()) };
            let Some(at) = at else { return false };
            let mut parts = Vec::new();
            vars_with_types(kb, other, &at, &mut parts);
            for (v, ty) in parts.into_iter().filter(|(v, _)| has_none(*v)) {
                if asked.contains(&v) {
                    continue;
                }
                if !ty.is_some_and(|ty| takes_terms_asked(kb, read, v, &ty, &passed, asked)) {
                    return false;
                }
            }
        }
    }
    true
}

/// The variables in `occ`, a value at the type `want`, each with the type it stands at where that is
/// known.
fn vars_with_types(kb: &mut KnowledgeBase, occ: &Rc<NodeOccurrence>, want: &Value, out: &mut Vec<(u32, Option<Value>)>) {
    if let Some(d) = occ.var_key(kb) {
        out.push((d, Some(want.clone())));
        return;
    }
    match super::written_values::typed_parts(kb, occ, want) {
        Some(parts) => parts.iter().for_each(|(part, ty)| vars_with_types(kb, part, ty, out)),
        None => {
            let mut vars = Vec::new();
            unproved_parts(kb, occ, &mut vars);
            out.extend(vars.into_iter().map(|d| (d, None)));
        }
    }
}

/// Is `relation` the library's `narrow` or `narrowAndFill` (proposal 060 §3)?
fn is_narrow(kb: &KnowledgeBase, relation: Symbol) -> bool {
    ["narrow", "narrowAndFill"].iter().any(|name| {
        let rule = kb.try_resolve_symbol(&format!("{}.{name}", super::SORT_DOMAIN_SPEC));
        rule.is_some_and(|rule| kb.canonical_sym(rule) == kb.canonical_sym(relation))
    })
}

/// What the head of clause `rid` writes at the column `slot`.
fn head_column(kb: &KnowledgeBase, rid: RuleId, slot: SlotKey) -> Option<TermId> {
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return None };
    let Term::Fn { pos_args, named_args, .. } = kb.get_term(*id) else { return None };
    match slot {
        SlotKey::Pos(i) => pos_args.get(i).copied(),
        SlotKey::Named(name) => named_args.iter().find(|(k, _)| *k == name).map(|(_, a)| *a),
    }
}

/// `arg`, a construction in a goal, against `pattern`, one that a rule head writes at that column:
/// a part of `arg` that stands where the pattern has a typed variable is at that variable's type.
/// Over `rule fwd(some(?x: Float), ?r: Float)` the goal `fwd(some(?a), ?r)` has `?a` at `Float`.
/// Whether every variable of `arg` stands so.
fn read_against_pattern(
    kb: &KnowledgeBase,
    (relation, column): (Symbol, Symbol),
    arg: &Rc<NodeOccurrence>,
    pattern: TermId,
    bounds: &[(u32, Value)],
    read: &mut Reading,
) -> bool {
    let of_entity = |f: Symbol| kb.entity_field_types(f).map(|fields| (f, fields));
    let Some((built, _)) = arg.as_expr().and_then(clause_call_parts).and_then(|(f, ..)| of_entity(f)) else {
        return false;
    };
    let (functor, pos_args, named_args): (Symbol, &[TermId], &[(Symbol, TermId)]) = match kb.get_term(pattern) {
        Term::Fn { functor, pos_args, named_args } => (*functor, pos_args, named_args),
        // A constructor with no fields, `none`.
        Term::Ref(functor) => (*functor, &[], &[]),
        _ => return false,
    };
    let Some((written, fields)) = of_entity(functor) else { return false };
    // Two constructors: the goal is not this rule's.
    if kb.canonical_sym(built) != kb.canonical_sym(written) {
        return true;
    }
    let at_field = |name: Symbol| {
        let same = |k: Symbol| kb.local_name_of(k) == kb.local_name_of(name);
        let named = named_args.iter().find(|(k, _)| same(*k)).map(|(_, a)| *a);
        named.or_else(|| pos_args.get(fields.iter().position(|(k, _)| same(*k))?).copied())
    };
    let mut parts: Vec<(Option<TermId>, Rc<NodeOccurrence>)> = Vec::new();
    for_each_part(kb, arg, &mut |field, _, part| {
        parts.push((field.and_then(|(_, name)| at_field(name)), Rc::clone(part)));
    });
    let mut all = true;
    for (at, part) in parts {
        let mut vars = HashSet::new();
        all_vars(kb, &part, &mut vars);
        let typed = at.and_then(|at| match kb.get_term(at) {
            Term::Var(Var::DeBruijn(d)) => bounds.iter().find(|(b, _)| b == d).map(|(_, ty)| ty),
            _ => None,
        });
        match (typed, at) {
            (Some(ty), _) => {
                let context = TypeErrorContext::RuleColumn { relation, column };
                read_typed_argument(kb, &part, Some(ty), Some(context), read);
                read_term(kb, &part, ty, TermAt::Column(relation), read);
            }
            _ if vars.is_empty() => {}
            (None, Some(at)) => all &= read_against_pattern(kb, (relation, column), &part, at, bounds, read),
            (None, None) => all = false,
        }
    }
    all
}

/// The type that a sort's declaration of a rule writes for the column `slot` of `relation`, with the
/// column's name: `relation` is that rule, or the rules of a provider that answer it.
pub(super) fn declared_column(kb: &KnowledgeBase, relation: Symbol, slot: SlotKey) -> Option<(Value, Symbol)> {
    let SlotKey::Pos(i) = slot else { return None };
    let check = || kb.sort_domain_member_syms().filter(|_| kb.is_check_relation(relation)).map(|syms| syms.check);
    let members = kb.rule_members_of_relation(relation).map(|((_, _, member), _)| member);
    let columns = std::iter::once(relation)
        .chain(members)
        .chain(check())
        .find_map(|rule| kb.declared_columns.get(&rule))?;
    let (_, ty) = columns.iter().find(|(at, _)| *at == i)?;
    Some((Value::term(*ty), kb.symbols.positional_label_symbol(i).unwrap_or(relation)))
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
    if let (Some(ty), Some(context)) = (ty, &context) {
        if names_a_sort_listed_by_its_fill(kb, ty) || kb.a_sort_writes_its_fill() && type_is_callable(kb, ty) {
            read.at_own_fill.push((Rc::clone(arg), ty.clone(), context.clone()));
        }
        read.at_types.extend(arg.var_key(kb).map(|d| (d, ty.clone())));
    }
    let mut written = Vec::new();
    constructed_in(kb, arg, &mut |of| written.push(Rc::clone(of)));
    for value in written {
        if read.written.iter().any(|(w, _)| Rc::ptr_eq(w, &value)) {
            continue;
        }
        let ctor = built_constructor(kb, &value).expect("a construction");
        read.written.push((value, context.clone().unwrap_or(TypeErrorContext::Construction { ctor })));
    }
    if let Some(d) = arg.var_key(kb) {
        let Some(context) = context else { return };
        read.typed.push(AtTyped { var: Rc::clone(arg), d, context, ty: ty.cloned(), how: Stands::Passed });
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

/// The outermost constructions that `occ` is, or is built of, whose `check` the load runs.
fn constructed_in(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, f: &mut dyn FnMut(&Rc<NodeOccurrence>)) {
    constructed_in_besides(kb, occ, None, f)
}

/// [`constructed_in`], but for the values of the sort `own`: in a rule of its `fill`, a value of the
/// sort is what the rule says it is, and its `check` is made from that rule.
fn constructed_in_besides(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    own: Option<Symbol>,
    f: &mut dyn FnMut(&Rc<NodeOccurrence>),
) {
    let of_own = || own.is_some() && built_constructor(kb, occ).and_then(|c| kb.sort_of_constructor(c)) == own;
    if constructs_at_written_fill(kb, occ).is_some() && !of_own() {
        return f(occ);
    }
    for_each_part(kb, occ, &mut |_, _, part| constructed_in_besides(kb, part, own, f));
}

/// The variables of the two sides of a `<=>`, each with what it is joined with: the other side, or
/// the part of it at the same place.
fn each_joined(
    kb: &KnowledgeBase,
    a: &Rc<NodeOccurrence>,
    b: &Rc<NodeOccurrence>,
    f: &mut dyn FnMut(u32, &Rc<NodeOccurrence>),
) {
    let (of_a, of_b) = (a.var_key(kb), b.var_key(kb));
    if let Some(d) = of_a {
        f(d, b);
    }
    if let Some(d) = of_b {
        f(d, a);
    }
    if of_a.is_some() || of_b.is_some() || built_constructor(kb, a) != built_constructor(kb, b) {
        return;
    }
    let mut parts = [Vec::new(), Vec::new()];
    for (side, out) in [a, b].into_iter().zip(&mut parts) {
        for_each_part(kb, side, &mut |field, _, part| out.push((field, Rc::clone(part))));
    }
    let [of_a, of_b] = parts;
    if of_a.len() == of_b.len() {
        of_a.iter().zip(&of_b).filter(|(x, y)| x.0 == y.0).for_each(|(x, y)| each_joined(kb, &x.1, &y.1, f));
    }
}

/// The variables that the joins of `read` make a construction whose `check` the load runs, or a
/// value built of one, each with these constructions. `proven`, the typed variables of the head,
/// hand none on: the value is tested before one gets it.
fn made_by_joins(kb: &KnowledgeBase, read: &Reading, proven: &HashSet<u32>) -> Vec<(u32, Rc<NodeOccurrence>)> {
    let mut made: Vec<(u32, Rc<NodeOccurrence>)> = Vec::new();
    loop {
        let before = made.len();
        for (a, b) in &read.joined {
            each_joined(kb, a, b, &mut |d, other| {
                let mut given = Vec::new();
                constructed_in(kb, other, &mut |of| given.push(Rc::clone(of)));
                let mut vars = Vec::new();
                unproved_parts(kb, other, &mut vars);
                given.extend(made.iter().filter(|(v, _)| vars.contains(v) && !proven.contains(v)).map(|(_, of)| Rc::clone(of)));
                for of in given {
                    if !made.iter().any(|(v, w)| *v == d && Rc::ptr_eq(w, &of)) {
                        made.push((d, of));
                    }
                }
            });
        }
        if made.len() == before {
            return made;
        }
    }
}

/// The refusal of the variable at the position `at`, which a side of `a | b` gives a value of
/// another type: `?m <=> "x"` in one, `?m` at a list after the `|`; or `?m` at a `String` in a side
/// of one `|`, and at a list in a side of the next. The typing keeps the sides of a `|` apart, so it
/// reads no such pair, and nothing tests the value where the goal runs.
fn given_another_type(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    read: &Reading,
    at: &AtTyped,
) -> Option<ClauseDisagreement> {
    let ty = at.ty.clone().filter(|ty| !type_names_a_variable(kb, ty))?;
    if read.around.is_empty() && read.beside.is_empty() {
        return None;
    }
    let mut same = vec![at.d];
    let mut given: Vec<Rc<NodeOccurrence>> = Vec::new();
    let mut next = 0;
    while let Some(&d) = same.get(next) {
        next += 1;
        for (a, b) in &read.joined {
            each_joined(kb, a, b, &mut |v, other| match other.var_key(kb) {
                _ if v != d => {}
                Some(w) if !same.contains(&w) => same.push(w),
                Some(_) => {}
                None => given.push(Rc::clone(other)),
            });
        }
    }
    let another = given.into_iter().find(|value| {
        let mut alone = ClauseConstraints::new();
        !constrain_occurrence_at(kb, &mut alone, value, &ty) || !alone.found.is_empty()
    });
    let actual = match another {
        Some(value) => proven_argument_type(kb, st, &value),
        None => {
            let beside = read.beside.iter().filter(|other| same.contains(&other.d)).filter_map(|other| other.ty.clone());
            let closed: Vec<Value> = beside.filter(|ty| !type_names_a_variable(kb, ty)).collect();
            closed.into_iter().find(|other| {
                let mut alone = ClauseConstraints::new();
                !(constrain_var_at(kb, &mut alone, at.d, other) && constrain_var_at(kb, &mut alone, at.d, &ty))
            })?
        }
    };
    Some(ClauseDisagreement {
        span: Some(at.var.span),
        context: at.context.clone(),
        misfit: Misfit::types(kb, &Substitution::new(), &ty, &actual),
    })
}

/// Does `ty` name a sort that has no constructors and whose `fill` rules the program writes? Such a
/// sort lists its values, and a value of a sort that refines it may be none of them.
pub(super) fn names_a_sort_listed_by_its_fill(kb: &KnowledgeBase, ty: &Value) -> bool {
    let Value::Term { id, .. } = ty else { return false };
    term_any_subterm(kb, *id, &|_, term| match term {
        Term::Ref(s) | Term::Fn { functor: s, .. } => {
            let sort = kb.canonical_sort_sym(*s);
            writes_its_fill(kb, sort) && !kb.sort_has_constructors(sort)
        }
        _ => false,
    })
}

/// The sort in `want` that writes its own `fill` rules, where `have` names another one in its place:
/// `Shape` for a `List[Circle]` at `List[Shape]`, over `enum Circle requires Shape`.
pub(super) fn listed_wider(kb: &KnowledgeBase, have: TermId, want: TermId) -> Option<Symbol> {
    let parts = |t: TermId| match kb.get_term(t) {
        Term::Ref(s) => Some((*s, Vec::new(), Vec::new())),
        Term::Fn { functor, pos_args, named_args } => Some((*functor, pos_args.to_vec(), named_args.to_vec())),
        _ => None,
    };
    let ((h, h_pos, h_named), (w, w_pos, w_named)) = (parts(have)?, parts(want)?);
    let wider = kb.canonical_sort_sym(w);
    if kb.canonical_sort_sym(h) != wider {
        return (writes_its_fill(kb, wider) && !kb.sort_has_constructors(wider)).then_some(wider);
    }
    let in_named = w_named.iter().find_map(|(k, w)| {
        let (_, h) = h_named.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k))?;
        listed_wider(kb, *h, *w)
    });
    in_named.or_else(|| h_pos.iter().zip(&w_pos).find_map(|(h, w)| listed_wider(kb, *h, *w)))
}

/// The values `at` part by part ([`parts_at`]). A variable that `<=>` joins with a construction stays,
/// and the construction stands at its type: `[?s, ?c]` for `?l <=> [?s, ?c], areShapes(?l)`.
fn parts_at_own_fill(kb: &mut KnowledgeBase, read: &Reading, mut at: Vec<AtType>) -> Vec<AtType> {
    let mut judged = Vec::new();
    let mut next = 0;
    while let Some(here) = at.get(next).cloned() {
        next += 1;
        if let Some(d) = here.0.var_key(kb).filter(|d| !read.binders.contains(d)) {
            for (a, b) in &read.joined {
                let other = [(a, b), (b, a)].into_iter().find(|(side, _)| side.var_key(kb) == Some(d)).map(|(_, o)| o);
                let other = other.filter(|o| is_construction(kb, o) && !at.iter().any(|(seen, ..)| Rc::ptr_eq(seen, o)));
                let joined = other.map(|o| (Rc::clone(o), here.1.clone(), here.2.clone()));
                at.extend(joined);
            }
        }
        match parts_at(kb, &here) {
            Some(parts) => at.extend(parts),
            None => judged.push(here),
        }
    }
    judged
}

/// Each variable with each type that the program gives a value of it: the one it writes at a position
/// of the variable or for the variable itself, the element of the collection that a quantifier reads,
/// and that of a call which `<=>` joins it with. Two variables that `<=>` joins have the same ones.
fn types_of_vars(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    read: &Reading,
    own: &[(u32, Value)],
) -> Vec<(u32, Value)> {
    let mut types = read.at_types.clone();
    types.extend(own.iter().cloned());
    let of_binders = read.binders.iter().filter_map(|d| st.var_types.get(d).map(|ty| (*d, ty.clone())));
    types.extend(of_binders);
    // A quantifier's variable is joined with its collection, and is an element of it.
    let pairs: Vec<_> =
        read.joined.iter().filter(|(a, _)| !a.var_key(kb).is_some_and(|d| read.binders.contains(&d))).collect();
    for (a, b) in &pairs {
        for (side, other) in [(a, b), (b, a)] {
            if let (Some(d), None, false) = (side.var_key(kb), other.var_key(kb), is_construction(kb, other)) {
                types.push((d, proven_argument_type(kb, st, other)));
            }
        }
    }
    let joined: Vec<(u32, u32)> =
        pairs.iter().filter_map(|(a, b)| a.var_key(kb).zip(b.var_key(kb))).collect();
    for _ in 0..joined.len() {
        for (a, b) in &joined {
            for (from, to) in [(a, b), (b, a)] {
                let given: Vec<Value> = types.iter().filter(|(d, _)| d == from).map(|(_, ty)| ty.clone()).collect();
                for ty in given {
                    if !types.iter().any(|(d, t)| d == to && views_structurally_equal(kb, t, &ty)) {
                        types.push((*to, ty));
                    }
                }
            }
        }
    }
    types
}

/// Proposal 060 §3, §8 — A VALUE OF A SORT THAT REFINES THE SORT OF ITS POSITION, where that one
/// writes its own `fill` rules. Over `sort Shape`, whose `fill` lists `circle(r: 1)`, and `enum Circle
/// requires Shape`, the load knows `?c` a `Circle`, and not whether it is a `Shape`. It runs the
/// `check` of the position's type on a value that the clause writes, and refuses any other.
fn narrower_values(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    at_own_fill: Vec<(Rc<NodeOccurrence>, Value, TypeErrorContext)>,
    written: &[(u32, Value)],
    found: &mut Vec<ClauseDisagreement>,
) {
    for (arg, ty, context) in at_own_fill {
        let haves: Vec<Value> = match arg.var_key(kb) {
            Some(d) => written.iter().filter(|(v, _)| *v == d).map(|(_, ty)| ty.clone()).collect(),
            // The body of a lambda has its own typing. What the clause's says of its parameter stays at
            // the node: a clause is typed twice, and only the first meets the lambda with its column.
            None => {
                let own = arg.inferred_type().map(|ty| walk_type_deep_value(kb, &st.subst, &ty));
                if let Some(ty) = own.as_ref().filter(|ty| type_vars_of(kb, ty).is_empty()) {
                    arg.set_inferred_type(ty.clone());
                }
                own.into_iter().chain([proven_argument_type(kb, st, &arg)]).collect()
            }
        };
        let Ok(want) = crate::kb::node_occurrence::value_to_term(kb, &ty) else { continue };
        let want = dealias_type(kb, want);
        let narrower = haves.into_iter().find_map(|have| {
            let have = walk_type_deep_value(kb, &st.subst, &have);
            let have = crate::kb::node_occurrence::value_to_term(kb, &have).ok()?;
            let have = dealias_type(kb, have);
            narrower_at(kb, have, want).map(|narrower| (have, narrower))
        });
        let Some((have, narrower)) = narrower else { continue };
        let (wider, function) = match narrower {
            Narrower::Value(wider) => (wider, false),
            Narrower::Function(wider) => (wider, true),
        };
        let span = kb.source_text(arg.span).map(|_| arg.span).or(st.at);
        if function || !is_construction(kb, &arg) {
            let who = match arg.var_key(kb) {
                Some(_) => format!("`?{}`", kb.local_name_of(occurrence_var_name(kb, site, &arg))),
                None => "a value".to_owned(),
            };
            let printer = crate::persistence::print::TermPrinter::new(kb);
            let (have, want) = (printer.print_term(have), printer.print_term(want));
            let wider = kb.local_name_of(wider);
            found.push(ClauseDisagreement {
                span,
                context,
                misfit: Misfit::Said {
                    expected: format!("{UNPROVED}, a `{want}`"),
                    actual: match function {
                        true => format!("{who}, {}", narrower_function(&format!("`{have}`"), &want, wider)),
                        false => format!(
                            "{who}, a `{have}`, and the `fill` rules of `{wider}` may leave it out; narrow it with \
                             `SortDomain[{want}].narrowAndFill(…, ?y)`, and pass `?y`",
                        ),
                    },
                },
            });
            continue;
        }
        let Some(at) = span else { continue };
        kb.written_values.push(WrittenValue {
            value: arg,
            ty: Value::term(want),
            sort: wider,
            context,
            at,
            var: None,
            no_goals: false,
        });
    }
}

/// Notes the constructions that the clause at `site` writes at a typed position, or that a variable
/// at one has by its joins, for the load to run their `check` ([`super::written_values`]).
fn note_written(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    written: Vec<(Rc<NodeOccurrence>, TypeErrorContext, Option<Rc<NodeOccurrence>>)>,
) {
    for (value, context, var) in written {
        let ctor = built_constructor(kb, &value).expect("a construction");
        let first = value.as_expr().and_then(clause_call_parts).and_then(|(_, pos_args, named_args)| {
            pos_args.iter().chain(named_args.iter().map(|(_, a)| a)).next().map(|a| a.span)
        });
        let own = st.instances.iter().find(|c| c.ctor == ctor && first.is_some() && c.at == first).map(|c| c.own.clone());
        let ty = match own {
            Some(own) => walk_type_deep_value(kb, &st.subst, &own),
            None => {
                let sort = kb.sort_of_constructor(ctor).expect("a constructor's sort");
                Value::term(own_application(kb, sort))
            }
        };
        let Some(at) = var.as_ref().map(|v| v.span).or(kb.source_text(value.span).map(|_| value.span)).or(st.at) else {
            continue;
        };
        let var = var.map(|v| occurrence_var_name(kb, site, &v));
        let sort = constructs_at_written_fill(kb, &value).expect("noted as one");
        kb.written_values.push(WrittenValue { value, ty, sort, context, at, var, no_goals: false });
    }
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

/// The variables of the construction `occ`, each with the fields it stands in; `around`: those that
/// `occ` itself stands in.
fn in_fields(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    around: &mut Vec<(Symbol, Symbol, Value)>,
    out: &mut Vec<InField>,
) {
    let Some((functor, pos_args, named_args)) = occ.as_expr().and_then(clause_call_parts) else {
        return for_each_part(kb, occ, &mut |_, _, part| in_fields(kb, part, around, out));
    };
    if !is_construction_functor(kb, functor) {
        return;
    }
    let fields: Vec<(Symbol, Value)> = kb.entity_field_types(functor).unwrap_or_default().to_vec();
    for (i, (field, ty)) in fields.into_iter().enumerate() {
        let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(field));
        let Some(part) = pos_args.get(i).or(named.map(|(_, a)| a)) else { continue };
        around.push((functor, field, ty));
        match part.var_key(kb) {
            Some(d) => out.push(InField { var: Rc::clone(part), d, fields: around.clone(), inside: false }),
            None => in_fields(kb, part, around, out),
        }
        around.pop();
    }
}

impl InField {
    /// The field whose type leaves open what the variable is: its own, or one around it where each
    /// field between the two is at its sort's parameter, or is of the sort itself — `?p` of `held(b: ?p)` and `?n` of
    /// `held(b: box(?n))`, over `entity held(b: Box)`.
    fn left_out(&self, kb: &mut KnowledgeBase) -> Option<(Symbol, Symbol)> {
        let mut at = None;
        for (entity, field, ty) in &self.fields {
            let own = kb.sort_of_constructor(*entity).or_else(|| super::apply::impl_parent_of_op(kb, *entity));
            at = match super::sort_alias::field_leaves_an_argument_out(kb, own, ty) {
                true => Some((*entity, *field)),
                false => at.filter(|_| {
                    type_names_a_variable(kb, ty) || super::sort_alias::leaves_an_argument_out(kb, ty)
                }),
            };
        }
        at
    }
}

/// Each variable of `read` that stands in a field whose type leaves a type argument out, and that
/// the clause has at a more exact type, `type_of`, has a value with no proof: `ints(?p: Box[Int64])
/// :- held(b: ?p)` over `entity held(b: Box)`. At a type that says no more than the field the value
/// is what the field says.
fn settle_open_fields(kb: &mut KnowledgeBase, read: &mut Reading, type_of: &dyn Fn(&mut KnowledgeBase, u32) -> Option<Value>) {
    settle_results(kb, read, type_of);
    settle_terms(kb, read);
    settle_elements(kb, read, type_of);
    for of in std::mem::take(&mut read.in_field) {
        let Some((entity, field)) = of.left_out(kb) else { continue };
        let Some(ty) = type_of(kb, of.d) else { continue };
        let (own, at, declared) = of.fields.last().expect("the variable's own field");
        if (of.inside && !type_names_a_variable(kb, &ty)) || (!of.inside && says_more(kb, &ty, declared)) {
            read.unproved.push((of.d, Unproved::LeftOut { entity, field, own: (*own, *at) }));
            read.given_at.push(Rc::as_ptr(&of.var));
        }
    }
    for branch in read.branches.iter_mut().flatten() {
        settle_open_fields(kb, branch, type_of);
    }
    for (_, inside) in &mut read.negated {
        settle_open_fields(kb, inside, type_of);
    }
}

/// The results of calls at a type that the arguments give, where that type holds `Term`.
///
/// ```text
/// operation same[A](l: List[A]) -> List[A] = l
/// rule q(1) :- inList(l: ?y), same(?y) <=> [?z], colour(?z)                  -- `?z` may be any value
/// ```
fn settle_results(kb: &mut KnowledgeBase, read: &mut Reading, type_of: &dyn Fn(&mut KnowledgeBase, u32) -> Option<Value>) {
    for (gets, call, element) in std::mem::take(&mut read.results) {
        let Some((op, ty)) = result_type_at_arguments(kb, &call, type_of) else { continue };
        let ty = if element { super::written_values::element_type(kb, &ty) } else { Some(ty) };
        if let Some(ty) = ty {
            read_term(kb, &gets, &ty, TermAt::Result(op), read);
        }
    }
}

/// The elements of a collection whose type the clause's typing alone gives, where the type holds `Term`.
///
/// ```text
/// rule q(1) :- inList(l: ?y), ?m <=> same(?y), (forall ?z in ?m: colour(?z))
/// ```
fn settle_elements(kb: &mut KnowledgeBase, read: &mut Reading, type_of: &dyn Fn(&mut KnowledgeBase, u32) -> Option<Value>) {
    if read.drawn.is_empty() {
        return;
    }
    let (_, holders) = spread_terms(kb, read);
    for (binder, coll) in read.drawn.clone() {
        let Some(d) = coll.var_key(kb).filter(|d| !holders.iter().any(|(h, ..)| h == d)) else { continue };
        let Some(ty) = type_of(kb, d).filter(|ty| holds_term(kb, ty)) else { continue };
        if let Some(ty) = super::written_values::element_type(kb, &ty) {
            read_term(kb, &binder, &ty, TermAt::Element, read);
        }
    }
    settle_terms(kb, read);
}

/// The operation that `call` calls and its result type at the types of the arguments, where its declared
/// one names a type parameter.
fn result_type_at_arguments(
    kb: &mut KnowledgeBase,
    call: &Rc<NodeOccurrence>,
    type_of: &dyn Fn(&mut KnowledgeBase, u32) -> Option<Value>,
) -> Option<(Symbol, Value)> {
    let (functor, pos_args, named_args) = clause_call_parts(call.as_expr()?)?;
    let op = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let mut inst = ParamInstantiation::new();
    let (result, names_one) = instantiate_declared_type(kb, &op.return_type, &mut inst);
    if !names_one {
        return None;
    }
    let mut subst = Substitution::new();
    for (i, (param, ty)) in op.params.iter().enumerate() {
        let named = || named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*param)).map(|(_, a)| a);
        let Some(arg) = pos_args.get(i).or_else(named) else { continue };
        let given = match arg.var_key(kb) {
            Some(d) => type_of(kb, d),
            None => result_type_at_arguments(kb, arg, type_of).map(|(_, ty)| ty),
        };
        let Some(given) = given.filter(|ty| holds_term(kb, ty)) else { continue };
        let (declared, _) = instantiate_declared_type(kb, ty, &mut inst);
        // An argument that does not fit is refused by the clause's typing.
        unify_types(kb, &mut subst, &declared, &given);
    }
    Some((functor, walk_type_deep_value(kb, &subst, &result)))
}

/// The calls of operations that `occ` is, or that stand in a construction that `occ` is, at a field
/// of its sort's parameter: each with its result type, and whether it is a part.
fn results_in(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, inside: bool, f: &mut dyn FnMut(Symbol, Value, bool)) {
    let called = occ.as_expr().and_then(clause_call_parts).map(|(functor, ..)| functor);
    if let Some(op) = called.and_then(|functor| crate::kb::op_info::lookup_operation_info(kb, functor)) {
        return f(called.expect("a call"), op.return_type.clone(), inside);
    }
    for_each_part(kb, occ, &mut |_, declared, part| {
        if declared.is_none() {
            results_in(kb, part, true, f);
        }
    });
}

/// Does `arg`, written at the type `ty`, hold the result of an operation whose type leaves out a
/// type argument that `ty` gives: `isInts(mkBox(1))` over `operation mkBox(n: Int64) -> Box`?
pub(super) fn holds_a_result_left_open(kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>, ty: &Value) -> bool {
    let mut results = Vec::new();
    results_in(kb, arg, false, &mut |op, declared, inside| results.push((op, declared, inside)));
    results.into_iter().any(|(op, declared, inside)| {
        let own = super::apply::impl_parent_of_op(kb, op);
        super::sort_alias::field_leaves_an_argument_out(kb, own, &declared)
            && ((inside && !type_names_a_variable(kb, ty)) || (!inside && says_more(kb, ty, &declared)))
    })
}

/// The type that `entity` declares for its `field`, or for its result where both are an operation.
fn field_type(kb: &KnowledgeBase, (entity, field): (Symbol, Symbol)) -> Value {
    if entity == field {
        return crate::kb::op_info::lookup_operation_info(kb, entity).expect("an operation").return_type.clone();
    }
    let fields = kb.entity_field_types(entity).expect("an entity");
    fields.iter().find(|(f, _)| *f == field).expect("its field").1.clone()
}

fn at_term_said(kb: &KnowledgeBase, at: TermAt) -> String {
    let name = |s: Symbol| kb.local_name_of(s);
    let at = match at {
        TermAt::Column(relation) => format!("`{}`, whose column", name(relation)),
        TermAt::Field(entity, field) => format!("the field `{}.{}`, which", name(entity), name(field)),
        TermAt::Result(op) => format!("the result of `{}`, which", name(op)),
        TermAt::Head => "the rule's own head, which".to_owned(),
        TermAt::Element => "the collection of the quantifier, whose element".to_owned(),
    };
    format!("{at} is at `Term` there, and `Term` takes every value")
}

/// The variables that stand in the head of clause `rid` at `Term`, or at a type that holds it, each with
/// that type: it may have any value there, but for one that the head has at another type too.
fn terms_of_head(kb: &mut KnowledgeBase, rid: RuleId) -> Vec<(u32, Value)> {
    let bounds = kb.rule_type_bounds(rid).to_vec();
    let mut out: Vec<(u32, Value)> = bounds.iter().filter(|(_, ty)| holds_term(kb, ty)).cloned().collect();
    let Value::Term { id, .. } = kb.rule_head_value(rid) else { return out };
    let mut found = Vec::new();
    let head = materialize_from_handle(kb, *id);
    if let Some((functor, pos_args, _)) = head.as_expr().and_then(clause_call_parts) {
        if kb.entity_field_types(functor).is_some() {
            vars_at_term(kb, &head, None, &mut found);
        } else {
            for (i, arg) in pos_args.iter().enumerate() {
                let slot = SlotKey::Pos(i);
                let written = signature_type(kb, Some(functor), slot);
                let written = written.or_else(|| declared_column(kb, functor, slot).map(|(ty, _)| ty));
                vars_at_term(kb, arg, written.as_ref(), &mut found);
            }
        }
    }
    let in_patterns = found.into_iter().map(|(d, _, ty)| (d, ty));
    out.extend(in_patterns.filter(|(d, _)| !bounds.iter().any(|(of, _)| of == d)));
    out
}

fn left_out_said(kb: &KnowledgeBase, entity: Symbol, field: Symbol) -> String {
    match entity == field {
        true => format!("`{}`, whose result type leaves a type argument out", kb.local_name_of(entity)),
        false => format!(
            "`{}.{}`, whose type leaves a type argument out",
            kb.local_name_of(entity),
            kb.local_name_of(field)
        ),
    }
}

/// Does `ty`, as it is written, leave a type argument out?
fn leaves_an_argument_out(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    let whole = expand_sorts_where_it_stands(kb, ty, SlotVar::Flexible);
    type_names_a_variable(kb, &whole)
}

/// Does `ty` give a type argument that `declared`, a field's type, leaves open, its sort's
/// parameters among them?
fn says_more(kb: &mut KnowledgeBase, ty: &Value, declared: &Value) -> bool {
    let (declared, _) = instantiate_declared_type(kb, declared, &mut ParamInstantiation::new());
    let declared = expand_sorts_where_it_stands(kb, &declared, SlotVar::Flexible);
    let open = type_vars_of(kb, &declared);
    let mut subst = Substitution::new();
    if !unify_types(kb, &mut subst, &declared, ty) {
        return false;
    }
    open.into_iter().any(|v| {
        let at = walk_type_deep_value(kb, &subst, &Value::Var(v));
        !matches!(at.head(kb), ViewHead::Var(Var::Global(_)))
    })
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
    /// `inside` with the values it gives to the variables that stand in the negation alone.
    fn only_inside(kb: &KnowledgeBase, inside: &mut Reading, only_here: &dyn Fn(u32) -> bool) {
        inside.unproved.retain(|(d, _)| only_here(*d));
        inside.holders.retain(|(d, ..)| only_here(*d));
        inside.joined.retain(|(a, b)| {
            let mut vars = Vec::new();
            unproved_parts(kb, a, &mut vars);
            unproved_parts(kb, b, &mut vars);
            vars.into_iter().all(only_here)
        });
        inside.branches.iter_mut().flatten().for_each(|b| only_inside(kb, b, only_here));
    }
    for branch in read.branches.iter_mut().flatten() {
        take_in_negations(kb, body, head, branch);
    }
    for (negation, mut inside) in std::mem::take(&mut read.negated) {
        take_in_negations(kb, body, head, &mut inside);
        let only_here = |d: u32| {
            !head.contains(&d)
                && occurrences(kb, &negation, d) == body.iter().map(|g| occurrences(kb, g, d)).sum::<usize>()
        };
        only_inside(kb, &mut inside, &only_here);
        read.branches.append(&mut inside.branches);
        read.take_in(inside);
    }
}

/// The variables with no proof, closed over the joins of `read`: what stands on one side of
/// `<=>` with no proof gives none to the other side. `proven`, the typed variables of the head,
/// pass nothing on.
fn close_over_joins(kb: &mut KnowledgeBase, read: &Reading, proven: &HashSet<u32>) -> Vec<(u32, Unproved)> {
    let (at_term, _) = spread_terms(kb, read);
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
    for &(d, from) in read.unproved.iter().chain(&at_term) {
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
        Unproved::LeftOut { entity, field, .. } => format!(
            "the value of `?{who}`, which the load has not typechecked: it comes from {}",
            left_out_said(kb, entity, field),
        ),
        Unproved::AtTerm(at) => format!(
            "the value of `?{who}`, which the load has not typechecked: it comes from {}",
            at_term_said(kb, at),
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
    // A rule of `SortDomain[T]` itself is called at one: `rule narrow(?x, ?y: T, …) :-
    // SortDomain[T].check(?x, [], ?open), ?y <=> ?x` (proposal 060 §3).
    let own = kb.rule_domain(rid);
    if kb.canonical_sort_sym(own) == spec {
        return true;
    }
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
