//! Proposal 060 §4 (WI-20261221-KRBX3 S2) — WHICH RULES OF A RELATION A GOAL CALLS, chosen when the
//! program is loaded.
//!
//! A relation may have rules that write different types at one column: `rule p(?x: Int64, …)`
//! beside `rule p(?x: String, …)`. A rule speaks only of values of the type it writes, so a goal
//! gets its answers from the rules whose column takes its argument. For each of them there are
//! three answers ([`Fit`]): the rule applies, it does not, or it is not known here — and then the
//! goal is refused ([`choose_rules_of_goals`]), for the program must say more.
//!
//! WHERE EVERY RULE WRITES ONE TYPE at a column there is nothing to choose, and nothing is asked:
//! an argument that does not fit such a column is refused by the clause's typing already. A
//! relation whose head is an entity has the types its fields declare, and a rule of facts alone
//! writes none (§5).
//!
//! THE CHOICE IS WRITTEN IN THE GOAL. Each clause of such a relation is filed in the discrimination
//! tree with the types its head writes, `HeadTypes(Int64, String)` ([`rule_head_types`]), and a
//! goal carries the types of the clauses the load chose ([`chosen_keys`]) as a goal over facts
//! carries its type ([`FactGoalKey`]). So the search opens those clauses and no other. A goal that
//! no typing read, asked by the host program, carries none and reaches every clause.
//!
//! THE TYPES COMPARED are those the heads WRITE ([`ColumnWritten`]), not those today's typing
//! finds for a column that writes none: such a column has no type (§2). The argument's type is
//! the one the clause's typing gives it, once the clause is typed.

use super::*;

/// What one rule of a relation writes at a column.
enum ColumnWritten {
    /// A type, closed over the rule's frame.
    Type(Value),
    /// No type: a variable written alone, or a pattern.
    Nothing,
}

/// Does a rule's column take an argument of a type?
enum Fit {
    /// Every value of the argument's type is one of the column's.
    Applies(Substitution),
    /// No value of the argument's type is one of the column's.
    Not,
    /// Not known where the goal is typed.
    Unknown(WhyUnchosen),
}

/// Why a goal does not say which rules it calls: what the message names of the argument.
#[derive(Clone, Debug)]
pub enum WhyUnchosen {
    /// The argument is a variable that no goal before this one has, and no rule head.
    NewVariable,
    /// Nothing gives the argument a type, or part of its type is open.
    NoType,
    /// Some values of the argument's type are of the column's type, and some may not be.
    Wider { argument: Value, column: Value },
    /// The argument is at a type parameter of the rule that has the goal.
    TypeParameter { argument: Value, column: Value },
}

/// The column of rule `rid` at `slot`, as its head writes it. `None` where the head has no such
/// column.
fn column_written(kb: &KnowledgeBase, rid: RuleId, slot: SlotKey) -> Option<ColumnWritten> {
    let head = kb.rule_head_value(rid);
    let arg = match slot {
        SlotKey::Pos(i) => head.pos_arg(kb, i),
        SlotKey::Named(k) => {
            let label = kb.local_name_of(k).to_owned();
            let keys = head.named_keys(kb);
            let key = keys.into_iter().find(|n| kb.local_name_of(*n) == label)?;
            head.named_arg(kb, key)
        }
    }?;
    let ViewHead::Var(Var::DeBruijn(d)) = arg.head(kb) else {
        return Some(ColumnWritten::Nothing);
    };
    let bound = kb.rule_type_bounds(rid).iter().find(|(b, _)| *b == d);
    Some(bound.map_or(ColumnWritten::Nothing, |(_, ty)| ColumnWritten::Type(ty.clone())))
}

/// Does the program write a type for column `slot` of `relation` — in the head of one of its rules, or
/// in the declaration of the relation? Another column has no type (060 §2), whatever its values are.
pub(super) fn column_is_written(kb: &KnowledgeBase, relation: Symbol, slot: SlotKey) -> bool {
    column_is_declared(kb, relation, slot) || !written_column_types(kb, relation, slot).is_empty()
}

/// [`column_is_written`], where `rules` are the rules of the relation.
pub(super) fn column_is_written_by(kb: &KnowledgeBase, rules: &[RuleId], slot: SlotKey) -> bool {
    rules.iter().any(|&rid| {
        matches!(column_written(kb, rid, slot), Some(ColumnWritten::Type(_)))
            || kb.rule_head_value(rid).head(kb).functor_sym().is_some_and(|f| column_is_declared(kb, f, slot))
    })
}

fn column_is_declared(kb: &KnowledgeBase, relation: Symbol, slot: SlotKey) -> bool {
    unproved_values::signature_type(kb, Some(relation), slot).is_some()
        || unproved_values::declared_column(kb, relation, slot).is_some()
}

/// The types that the rules of `relation` write at column `slot`.
pub(crate) fn written_column_types(kb: &KnowledgeBase, relation: Symbol, slot: SlotKey) -> Vec<Value> {
    kb.rules_by_functor_iter(relation)
        .filter_map(|rid| match column_written(kb, rid, slot) {
            Some(ColumnWritten::Type(ty)) => Some(ty),
            _ => None,
        })
        .collect()
}

/// The first column of `relation` at which its rules write different types, with what each rule writes
/// there.
pub(super) fn column_of_different_types(
    kb: &KnowledgeBase,
    relation: Symbol,
) -> Option<(SlotKey, Vec<Option<Value>>)> {
    let rules: Vec<RuleId> = kb.rules_by_functor_iter(relation).collect();
    relation_slots(kb, *rules.first()?).into_iter().find_map(|slot| {
        let written: Vec<ColumnWritten> = rules.iter().filter_map(|&rid| column_written(kb, rid, slot)).collect();
        let differ = written.iter().any(|w| !written_alike(kb, &written[0], w, &mut Vec::new()));
        let types = written.into_iter().map(|w| match w {
            ColumnWritten::Type(ty) => Some(ty),
            ColumnWritten::Nothing => None,
        });
        differ.then(|| (slot, types.collect()))
    })
}

/// Do two rules write one type at a column — both none, or two types that are one but for the
/// names of their variables? `renamed` is what the two rules' other columns renamed.
fn written_alike(
    kb: &KnowledgeBase,
    a: &ColumnWritten,
    b: &ColumnWritten,
    renamed: &mut Vec<(Var, Var)>,
) -> bool {
    match (a, b) {
        (ColumnWritten::Nothing, ColumnWritten::Nothing) => true,
        (ColumnWritten::Type(a), ColumnWritten::Type(b)) => views_alike_up_to_renaming(kb, a, b, renamed),
        _ => false,
    }
}

/// A sort with no constructors that other sorts provide or refine: a value of another sort may be
/// one of its values, so two of them may share a value.
fn sort_others_provide(kb: &KnowledgeBase, ty: &Value) -> bool {
    sort_functor_of_view(kb, ty)
        .is_some_and(|s| !kb.sort_has_constructors(s) && provides_rows_of_spec(kb, s).next().is_some())
}

/// Has `subst` given one of `vars` a type that says something?
fn fixes_one_of(kb: &mut KnowledgeBase, subst: &Substitution, vars: &[VarId]) -> bool {
    vars.iter().any(|v| walked_var(kb, subst, *v).is_none())
}

/// `narrow` is `wide`, or each of its values is one of `wide`'s, once the variables that `at` leaves
/// open in either are fixed as the answer fixes them. The two are UNIFIED first: a comparison does
/// not give a variable that stands alone a type.
fn one_type_or_narrower(
    kb: &mut KnowledgeBase,
    at: &Substitution,
    narrow: &Value,
    wide: &Value,
) -> Option<Substitution> {
    let mut fixed = at.clone();
    if unify_types(kb, &mut fixed, narrow, wide) {
        return Some(fixed);
    }
    let mut fixed = at.clone();
    if types_compatible(kb, &mut fixed, narrow, wide) {
        return Some(fixed);
    }
    // Two function types that differ in their effects alone, one with a variable: `idf`'s `(?T) ->
    // ?T` at `(Int64) -> Int64 @ {Error}`. Their parameters and results fix the variable, and the
    // comparison is of what they are then.
    let (Some((param, result, _)), Some((wide_param, wide_result, _))) =
        (arrow_parts(kb, narrow), arrow_parts(kb, wide))
    else {
        return None;
    };
    let mut fixed = at.clone();
    let parts = param.into_iter().zip(wide_param).chain([(result, wide_result)]);
    for (narrow, wide) in parts {
        let mut trial = fixed.clone();
        if unify_types(kb, &mut trial, &narrow, &wide) {
            fixed = trial;
        }
    }
    let narrow = walk_type_deep_value(kb, &fixed, narrow);
    let wide = walk_type_deep_value(kb, &fixed, wide);
    types_compatible(kb, &mut fixed, &narrow, &wide).then_some(fixed)
}

/// Does a column at `column` take an argument at `argument`? `at` is what the rule's other columns
/// fixed of its type parameters; `every` the variables of the clause that stand for every type
/// ([`every_instance_vars`]): the element type of `[]`.
fn fits(
    kb: &mut KnowledgeBase,
    at: &Substitution,
    every: &[VarId],
    rigids: &[(VarId, VarId)],
    argument: &Value,
    column: &Value,
) -> Fit {
    // A column of syntax quotes the argument written there, and every value converts to a `Term`.
    if is_occurrence_type(kb, column) || says_nothing_of_a_value(kb, column) {
        return Fit::Applies(at.clone());
    }
    let mut open: Vec<VarId> = Vec::new();
    crate::kb::node_occurrence::collect_value_type(kb, argument, &mut open, &mut HashSet::new());
    open.retain(|v| !every.iter().any(|e| e.raw() == v.raw()) && !rigids.iter().any(|(r, _)| r.raw() == v.raw()));
    if let Some(fixed) = one_type_or_narrower(kb, at, argument, column) {
        return if fixes_one_of(kb, &fixed, &open) {
            Fit::Unknown(WhyUnchosen::NoType)
        } else {
            Fit::Applies(fixed)
        };
    }
    let wider = one_type_or_narrower(kb, at, column, argument).is_some()
        || (sort_others_provide(kb, argument) && sort_others_provide(kb, column));
    if wider {
        return Fit::Unknown(WhyUnchosen::Wider {
            argument: argument.clone(),
            column: column.clone(),
        });
    }
    // At a type parameter of the clause, which its callers fix.
    let varying = unrigidify_clause_types(kb, rigids, argument);
    if !rigids.is_empty() && one_type_or_narrower(kb, at, &varying, column).is_some() {
        return Fit::Unknown(WhyUnchosen::TypeParameter {
            argument: argument.clone(),
            column: column.clone(),
        });
    }
    Fit::Not
}

/// The variables that a goal of the clause may have a value of when `goal` is reached: those of its
/// head, and of every goal written before it. A side of `|` is not written before the other.
fn variables_before(kb: &mut KnowledgeBase, site: ClauseSite<'_>, goal: &Rc<NodeOccurrence>) -> HashSet<u32> {
    fn all_of(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut HashSet<u32>) {
        if let Some(d) = occ.var_key(kb) {
            out.insert(d);
        }
        if let Some(expr) = occ.as_expr() {
            for_each_child(expr, |c| all_of(kb, c, out));
        }
    }
    // A routed goal with type arguments is built again at each reading of the body
    // ([`body_without_goal_markers`]), over the same arguments. A goal with none is never asked.
    fn is_goal(occ: &Rc<NodeOccurrence>, goal: &Rc<NodeOccurrence>) -> bool {
        if Rc::ptr_eq(occ, goal) {
            return true;
        }
        let (Some(a), Some(b)) = (occ.as_expr().and_then(expr_call_parts), goal.as_expr().and_then(expr_call_parts))
        else {
            return false;
        };
        let args = |pos: &[Rc<NodeOccurrence>], named: &[(Symbol, Rc<NodeOccurrence>)]| {
            pos.iter().chain(named.iter().map(|(_, n)| n)).map(Rc::as_ptr).collect::<Vec<_>>()
        };
        let (of_a, of_b) = (args(a.1, a.2), args(b.1, b.2));
        a.0 == b.0 && !of_a.is_empty() && of_a == of_b
    }
    // `true` once `goal` is found, with `seen` what stands before it.
    fn walk(
        kb: &KnowledgeBase,
        occ: &Rc<NodeOccurrence>,
        goal: &Rc<NodeOccurrence>,
        seen: &mut HashSet<u32>,
    ) -> bool {
        if is_goal(occ, goal) {
            return true;
        }
        if let Some(expr) = occ.as_expr() {
            let each_branch = matches!(goal_scopes(kb, expr), GoalScopes::EachBranch);
            let around = each_branch.then(|| seen.clone());
            let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            for c in &children {
                if walk(kb, c, goal, seen) {
                    return true;
                }
                if let Some(around) = &around {
                    seen.clone_from(around);
                }
            }
        }
        all_of(kb, occ, seen);
        false
    }
    let mut seen: HashSet<u32> = HashSet::new();
    if let ClauseSite::Rule { head, .. } = site {
        let mut in_head = Vec::new();
        head_var_keys(kb, head, &mut in_head);
        seen.extend(in_head);
    }
    let found = site.body(kb).iter().any(|g| walk(kb, g, goal, &mut seen));
    debug_assert!(found, "a goal a clause cites is an occurrence of its body");
    seen
}

/// A column of a goal whose relation has rules that do not all write one type somewhere.
struct ChoosingColumn {
    slot: SlotKey,
    argument: Rc<NodeOccurrence>,
    /// What each rule writes, in the relation's order.
    written: Vec<ColumnWritten>,
    /// The rules do not write one type HERE. A column at which they do chooses nothing; it is read
    /// for the type parameters it fixes at the others.
    differs: bool,
}

/// The functor that holds the keys of a goal whose chosen rules write different types: `Figure`'s
/// rule and `Square`'s, for a `Square`.
const HEAD_TYPES_ANY_OF: &str = "__head_types_any_of";

/// The keys the goal key `key` asks at: `key`, or each one [`HEAD_TYPES_ANY_OF`] holds.
pub(crate) fn goal_type_keys(kb: &KnowledgeBase, key: TermId) -> SmallVec<[TermId; 2]> {
    match kb.get_term(key) {
        Term::Fn { functor, pos_args, .. } if Some(*functor) == kb.lookup_symbol(HEAD_TYPES_ANY_OF) => {
            pos_args.iter().copied().collect()
        }
        _ => SmallVec::from_elem(key, 1),
    }
}

/// The columns of a clause's relation in the order its stored head has them: the positional ones,
/// then the named ones as every matcher reads them.
pub(super) fn relation_slots(kb: &KnowledgeBase, rid: RuleId) -> Vec<SlotKey> {
    let head = kb.rule_head_value(rid);
    let ViewHead::Functor { functor, pos_arity, .. } = head.head(kb) else {
        return Vec::new();
    };
    let mut named = head.named_keys(kb);
    kb.sort_named_keys_for_matching(functor, &mut named);
    (0..pos_arity).map(SlotKey::Pos).chain(named.into_iter().map(SlotKey::Named)).collect()
}

/// The types that the heads of a relation's clauses write.
pub(super) struct HeadTypes {
    /// Each clause with its `HeadTypes(…)`.
    pub(super) of_clauses: Vec<(RuleId, Option<TermId>)>,
    /// Do the clauses not write one type at some column? A goal chooses among them then.
    pub(super) differ: bool,
}

/// The types each clause of `functor` writes in its head; `None` where none of them writes one, for
/// an entity's constructor, for clauses that do not have the same columns, which the load refuses,
/// and for the connective of an equation: `f(?x) <=> ?x` defines `f`, and no goal calls the
/// equations of a program as the rules of one relation `<=>`.
pub(super) fn rule_head_types(kb: &mut KnowledgeBase, functor: Symbol, rules: &[RuleId]) -> Option<HeadTypes> {
    if kb.is_entity_constructor(functor)
        || kb.is_equality_connective_functor(functor)
        || !rules.iter().any(|&rid| !kb.rule_type_bounds(rid).is_empty())
    {
        return None;
    }
    let slots = relation_slots(kb, rules[0]);
    if rules.iter().any(|&rid| relation_slots(kb, rid) != slots) {
        return None;
    }
    let columns = written_columns(kb, rules, &slots);
    let name = kb.intern("t");
    let mut of_clauses = Vec::with_capacity(rules.len());
    for (r, &rid) in rules.iter().enumerate() {
        let frame = kb.fresh_rule_frame(rid, name);
        let mut types: Vec<Value> = Vec::with_capacity(slots.len());
        for (_, written, _) in &columns {
            types.push(match &written[r] {
                ColumnWritten::Type(ty) => crate::kb::node_occurrence::open_value_type(kb, ty, &frame).0,
                ColumnWritten::Nothing => Value::Var(Var::Global(kb.fresh_var(name))),
            });
        }
        of_clauses.push((rid, Some(stored_head_types(kb, &types, &frame))));
    }
    Some(HeadTypes {
        of_clauses,
        differ: columns.iter().any(|(_, _, differs)| *differs),
    })
}

/// The key of a goal that is asked at each of `parts` ([`HEAD_TYPES_ANY_OF`]).
fn any_of_term(kb: &mut KnowledgeBase, parts: &[TermId]) -> TermId {
    let functor = kb.intern(HEAD_TYPES_ANY_OF);
    kb.alloc(Term::Fn {
        functor,
        pos_args: SmallVec::from_slice(parts),
        named_args: SmallVec::new(),
    })
}

/// What each of `rules` writes at each of `slots`, and whether they do not write one type there. A
/// slot that one of the clauses does not have is left out.
fn written_columns(
    kb: &KnowledgeBase,
    rules: &[RuleId],
    slots: &[SlotKey],
) -> Vec<(SlotKey, Vec<ColumnWritten>, bool)> {
    let mut columns = Vec::with_capacity(slots.len());
    let mut renamed: Vec<Vec<(Var, Var)>> = rules.iter().map(|_| Vec::new()).collect();
    for &slot in slots {
        let written: Option<Vec<ColumnWritten>> = rules.iter().map(|&rid| column_written(kb, rid, slot)).collect();
        let Some(written) = written else { continue };
        let mut differs = false;
        for (w, renamed) in written.iter().zip(&mut renamed) {
            differs |= !written_alike(kb, &written[0], w, renamed);
        }
        columns.push((slot, written, differs));
    }
    columns
}

/// Every variable of `ty` as the goal's wildcard: a part the goal does not fix, or one that only a
/// caller of the clause does, at which the choice did not depend on it.
fn open_parts_any(kb: &mut KnowledgeBase, ty: TermId) -> TermId {
    match kb.get_term(ty).clone() {
        Term::Var(_) => fact_key_any(kb),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } => {
            let pos_args = pos_args.iter().map(|a| open_parts_any(kb, *a)).collect();
            let named_args = named_args.iter().map(|(k, a)| (*k, open_parts_any(kb, *a))).collect();
            kb.alloc(Term::Fn {
                functor,
                pos_args,
                named_args,
            })
        }
        _ => ty,
    }
}

/// Refuse each goal of `cited` that does not say which rules of its relation it calls
/// ([module doc](self)), once the clause or the query that has it is typed in `st`, and answer the
/// key of each that does. `frame` and
/// `rigids` read what a goal's type arguments write as the clause's own typing does
/// ([`in_the_clause_terms`]).
pub(super) fn choose_rules_of_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    cited: &[CitedGoal],
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    disagreements: &mut Vec<ClauseDisagreement>,
) -> Vec<FactGoalKey> {
    let mut chosen: Vec<FactGoalKey> = Vec::new();
    for CitedGoal { functor, goal, .. } in cited {
        if kb.is_entity_constructor(*functor) {
            continue;
        }
        let rules: Vec<RuleId> = kb.rules_by_functor_iter(*functor).collect();
        if rules.len() < 2 {
            continue;
        }
        let Some((_, pos_args, named_args)) = goal.as_expr().and_then(expr_call_parts) else {
            unreachable!("a goal a clause cites is an application");
        };
        let argument = |slot: SlotKey, kb: &KnowledgeBase| match slot {
            SlotKey::Pos(i) => pos_args.get(i),
            SlotKey::Named(k) => {
                let label = kb.local_name_of(k);
                named_args.iter().find(|(n, _)| kb.local_name_of(*n) == label).map(|(_, a)| a)
            }
        };
        let slots = relation_slots(kb, rules[0]);
        let columns: Vec<ChoosingColumn> = written_columns(kb, &rules, &slots)
            .into_iter()
            .filter_map(|(slot, written, differs)| {
                Some(ChoosingColumn {
                    slot,
                    argument: Rc::clone(argument(slot, kb)?),
                    written,
                    differs,
                })
            })
            .collect();
        if !columns.iter().any(|c| c.differs) {
            continue;
        }
        let extent = occurrence_extent(goal);
        let refused_already = disagreements
            .iter()
            .chain(st.found.iter())
            .any(|d| d.span.zip(extent).is_some_and(|(s, e)| span_within(s, e)));
        if refused_already {
            continue;
        }
        let choice = choose_rules(kb, site, st, *functor, goal, &rules, &columns, frame, rigids);
        let (slot, why, written) = match choice {
            Choice::Unreadable => continue,
            Choice::Rules(left) => {
                let key = chosen_key(kb, &rules, &slots, &columns, &left);
                chosen.push(FactGoalKey {
                    goal: Rc::clone(goal),
                    key,
                });
                continue;
            }
            Choice::Unknown { slot, why, written } => (slot, why, written),
        };
        let column = match slot {
            SlotKey::Pos(i) => kb.intern(&crate::intern::positional_label(i)),
            SlotKey::Named(k) => k,
        };
        disagreements.push(ClauseDisagreement {
            span: Some(goal.span),
            context: TypeErrorContext::RuleColumn {
                relation: *functor,
                column,
            },
            misfit: Misfit::Unchosen { why, written },
        });
    }
    chosen
}

/// The goals of `cited` among `misfits`, each asked at no rule. Such a goal has an argument that is
/// no value of its column's type, which its clause does not refuse where it stands in a scope: a
/// rule whose head writes a type at each column does not apply to it (060 §4, case 2), so
/// `not(colI("a"))` holds over `rule colI(?x: Int64) :- true`. A goal that `chosen` has a key for
/// calls the rules found there; one on a relation with a rule that writes no type is matched with
/// that rule.
pub(super) fn no_rule_of_goals(
    kb: &mut KnowledgeBase,
    cited: &[CitedGoal],
    misfits: &[Rc<NodeOccurrence>],
    chosen: &[FactGoalKey],
) -> Vec<FactGoalKey> {
    let mut none = Vec::new();
    for CitedGoal { functor, goal, .. } in cited {
        let has_key = chosen.iter().any(|k| Rc::ptr_eq(&k.goal, goal));
        if has_key || !misfits.iter().any(|m| Rc::ptr_eq(m, goal)) {
            continue;
        }
        let rules: Vec<RuleId> = kb.rules_by_functor_iter(*functor).collect();
        if !rules.is_empty() && rules.iter().all(|&rid| !kb.rule_type_bounds(rid).is_empty()) {
            let key = any_of_term(kb, &[]);
            none.push(FactGoalKey { goal: Rc::clone(goal), key });
        }
    }
    none
}

/// Which rules of its relation a goal calls.
enum Choice {
    /// These, by their place among the relation's, each with the types the goal puts its columns
    /// at, in the order of the goal's columns.
    Rules(Vec<(usize, Vec<Value>)>),
    /// The goal does not say: the column, why, and the types the rules that are left write there.
    Unknown {
        slot: SlotKey,
        why: WhyUnchosen,
        written: Vec<Option<Value>>,
    },
    /// The goal's type arguments do not read, which its routing refuses.
    Unreadable,
}

/// The key a goal that calls the rules `left` is asked at: for each of them the types of its columns
/// at this goal (`HeadTypes(…)`), written once where two rules agree. Where no rule applies it is
/// asked at none.
fn chosen_key(
    kb: &mut KnowledgeBase,
    rules: &[RuleId],
    slots: &[SlotKey],
    columns: &[ChoosingColumn],
    left: &[(usize, Vec<Value>)],
) -> TermId {
    let mut keys: Vec<TermId> = Vec::new();
    for (r, types) in left {
        let mut parts: Vec<TermId> = Vec::with_capacity(slots.len());
        for slot in slots {
            let at = columns.iter().position(|c| c.slot == *slot);
            parts.push(match at {
                Some(c) => {
                    let term = crate::kb::node_occurrence::value_to_term(kb, &types[c])
                        .expect("a goal's column type has a term");
                    let term = open_parts_any(kb, term);
                    key_type_unnamed(kb, term, KeySide::Goal)
                }
                None => fact_key_any(kb),
            });
        }
        let key = kb.head_types_term(&parts);
        assert!(
            key_reaches(kb, key, kb.head_types(rules[*r])),
            "a goal's key reaches each rule the load chose for it",
        );
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    for (r, rid) in rules.iter().enumerate() {
        debug_assert!(
            left.iter().any(|(l, _)| *l == r)
                || !keys.iter().any(|&key| key_reaches(kb, key, kb.head_types(*rid))),
            "a goal's key reaches no rule the load left out",
        );
    }
    match keys[..] {
        [key] => key,
        _ => any_of_term(kb, &keys),
    }
}

/// Does the goal's key `goal` reach a head filed under `filed`, as the tree matches the two
/// (`discrim::SubstTree::key_ends`)?
fn key_reaches(kb: &KnowledgeBase, goal: TermId, filed: TermId) -> bool {
    let (g, f) = (TermIdView(goal), TermIdView(filed));
    let any = |head: &ViewHead| {
        matches!(head, ViewHead::Var(Var::Global(_) | Var::DeBruijn(_)))
            || head.functor_sym().is_some_and(|s| Some(s) == kb.lookup_symbol(FACT_KEY_ANY))
    };
    if any(&g.head(kb)) || any(&f.head(kb)) {
        return true;
    }
    let (Term::Fn { functor: a, .. }, Term::Fn { functor: b, .. }) = (kb.get_term(goal), kb.get_term(filed)) else {
        return views_structurally_equal(kb, &g, &f);
    };
    let (keys_a, keys_b) = (g.named_keys(kb), f.named_keys(kb));
    let part = |item: Option<ViewItem<'_>>| item.and_then(|i| i.as_term_id()).expect("a type key's argument is a term");
    let arity = |v: &TermIdView| match v.head(kb) {
        ViewHead::Functor { pos_arity, .. } => pos_arity,
        _ => 0,
    };
    a == b
        && arity(&g) == arity(&f)
        && keys_a.len() == keys_b.len()
        && (0..arity(&g)).all(|i| key_reaches(kb, part(g.pos_arg(kb, i)), part(f.pos_arg(kb, i))))
        && keys_a
            .iter()
            .all(|k| keys_b.contains(k) && key_reaches(kb, part(g.named_arg(kb, *k)), part(f.named_arg(kb, *k))))
}

/// The columns each rule writes, opened for one goal: one list a rule, in `columns`' order.
type OpenedColumns = Vec<Vec<ColumnWritten>>;

/// Open what each rule writes at `columns` for one goal, and read what the goal's own type
/// arguments fix of it: `tag[T = Int64](?x)`, `Box[T = Int64].twin(?x, ?y)`. A sort's parameter
/// that a goal on a relation of the clause's own sort leaves unwritten is the clause's own.
/// `None` where the goal's type arguments do not read, which its routing refuses.
#[allow(clippy::too_many_arguments)]
fn opened_at_goal(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    functor: Symbol,
    goal: &Rc<NodeOccurrence>,
    rules: &[RuleId],
    columns: &[ChoosingColumn],
    clause_frame: &[VarId],
    rigids: &[(VarId, VarId)],
) -> Option<(OpenedColumns, Substitution)> {
    let name = kb.intern("t");
    let rigidify = rigid_parameters(kb, rigids);
    let in_clause = |kb: &mut KnowledgeBase, ty: &Value| {
        let opened = crate::kb::node_occurrence::open_value_type(kb, ty, clause_frame).0;
        walk_type_deep_value(kb, &rigidify, &opened)
    };
    // The parameters of the sort the relation is declared in, each with its type at this goal.
    let mut of_sort: Vec<(VarId, Value)> = Vec::new();
    if let Some(owner) = impl_parent_sort_of_op(kb, functor) {
        let written = call_recv_type_of(goal).cloned().and_then(|rt| {
            let (base, written) = sort_application_parts(kb, &rt)?;
            same_sort_canonical(kb, base, owner).then_some(written)
        });
        let entries = receiver_bracket_entries(kb, &TypingEnv::empty(), owner, &written.unwrap_or_default());
        for (param, var_term) in sort_type_params_as_pairs(kb, owner).iter().copied().collect::<Vec<_>>() {
            let Term::Var(Var::Global(canonical)) = kb.get_term(var_term) else {
                unreachable!("a published type parameter's canonical variable is a Var::Global term");
            };
            let canonical = *canonical;
            if let Some(entry) = entries.iter().find(|e| e.param == param) {
                of_sort.push((canonical, in_clause(kb, &entry.value)));
            } else if !at_the_clause_instance(kb, site, functor, vec![canonical]).is_empty() {
                of_sort.push((canonical, in_clause(kb, &Value::term(var_term))));
            }
        }
    }
    let mut fixed = Substitution::new();
    let mut opened: OpenedColumns = Vec::with_capacity(rules.len());
    let mut params: Vec<(Symbol, Value)> = Vec::new();
    for (r, &rid) in rules.iter().enumerate() {
        let frame = kb.fresh_rule_frame(rid, name);
        for (canonical, value) in &of_sort {
            if let Some(d) = frame_slot_of(kb.rule_globals(rid), *canonical) {
                fixed.bind_value(kb, frame[d as usize], value.clone());
            }
        }
        for (param, d) in kb.rule_type_params(rid) {
            params.push((*param, Value::Var(Var::Global(frame[*d as usize]))));
        }
        let mut of_rule = Vec::with_capacity(columns.len());
        for c in columns {
            of_rule.push(match &c.written[r] {
                ColumnWritten::Type(ty) => {
                    ColumnWritten::Type(crate::kb::node_occurrence::open_value_type(kb, ty, &frame).0)
                }
                ColumnWritten::Nothing => ColumnWritten::Nothing,
            });
        }
        opened.push(of_rule);
    }
    if call_type_args_of(goal).is_some() && !params.is_empty() {
        // One the relation's rules do not admit is refused where the goal is routed, which reads
        // it over the parameters of every rule, one that declares none too ([`goal_edge_citation`]).
        let (_, declared) = relation_columns_and_params(kb, functor, None, true).ok()?;
        seed_rule_citation_bracket(kb, &mut Substitution::new(), &TypingEnv::empty(), goal, functor, &declared, None)
            .ok()?;
        let mut bracket = Substitution::new();
        seed_rule_citation_bracket(kb, &mut bracket, &TypingEnv::empty(), goal, functor, &params, None).ok()?;
        for (_, param) in &params {
            let written = walk_type_deep_value(kb, &bracket, param);
            let Some(copy) = resolved_var(kb, param) else {
                unreachable!("a rule's type parameter is opened to a variable");
            };
            if walked_var(kb, &bracket, copy).is_none() {
                let value = in_clause(kb, &written);
                fixed.bind_value(kb, copy, value);
            }
        }
    }
    Some((opened, fixed))
}

/// Which of `rules` `goal` calls, or the first of `columns` at which it does not say ([`Choice`]).
#[allow(clippy::too_many_arguments)]
fn choose_rules(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    functor: Symbol,
    goal: &Rc<NodeOccurrence>,
    rules: &[RuleId],
    columns: &[ChoosingColumn],
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
) -> Choice {
    let Some((opened, written_at_goal)) =
        opened_at_goal(kb, site, functor, goal, rules, columns, frame, rigids)
    else {
        return Choice::Unreadable;
    };
    let mut every = every_instance_vars(kb, site, st);
    let before = variables_before(kb, site, goal);
    let name = kb.intern("t");
    // Each argument's type, or why it has none before the goal.
    let mut arguments: Vec<Result<Value, WhyUnchosen>> = Vec::with_capacity(columns.len());
    for ChoosingColumn { argument: arg, .. } in columns {
        let ty = match named_function_value(kb, arg) {
            // An operation's name, at its signature: a value at every type its parameters take.
            Some(op) => {
                let ty = operation_reference_type(kb, op, arg, None);
                if let Some(ty) = &ty {
                    crate::kb::node_occurrence::collect_value_type(kb, ty, &mut every, &mut HashSet::new());
                }
                ty
            }
            // As [`argument_type`] reads it; a value written here may hold a part that is a value at
            // every type, `[]`, which the copy alone knows.
            None => {
                let mut trial = st.trial();
                let fresh = kb.fresh_var(name);
                let fresh = Value::term(kb.alloc(Term::Var(Var::Global(fresh))));
                constrain_occurrence_at(kb, &mut trial, arg, &fresh);
                if arg.var_key(kb).is_none() {
                    // A call's result, a dot's and a lambda's: what does not fit there is refused
                    // where the clause is typed.
                    drop(settle_copied_positions(kb, site, &mut trial, rigids));
                    let written: Vec<VarId> =
                        trial.every_instance.iter().filter(|v| !st.every_instance.contains(v)).copied().collect();
                    every.extend(written.into_iter().filter_map(|v| walked_var(kb, &trial.subst, v)));
                }
                Some(walk_type_deep_value(kb, &trial.subst, &fresh)).filter(|ty| resolved_var(kb, ty).is_none())
            }
        };
        arguments.push(match arg.var_key(kb) {
            Some(d) if !before.contains(&d) => Err(WhyUnchosen::NewVariable),
            _ => ty.ok_or(WhyUnchosen::NoType),
        });
    }
    // The rules that are left, each with its type parameters as this goal fixes them.
    let mut left: Vec<(usize, Substitution)> = Vec::new();
    let mut unknown: Option<(usize, WhyUnchosen)> = None;
    for (r, of_rule) in opened.iter().enumerate() {
        let mut at = written_at_goal.clone();
        let mut here: Option<(usize, WhyUnchosen)> = None;
        let mut applies = true;
        for (c, column) in columns.iter().enumerate() {
            let (Ok(argument), ColumnWritten::Type(ty)) = (&arguments[c], &of_rule[c]) else {
                continue;
            };
            let ty = walk_type_deep_value(kb, &at, ty);
            match fits(kb, &at, &every, rigids, argument, &ty) {
                Fit::Applies(fixed) => at = fixed,
                _ if !column.differs => {}
                Fit::Not => {
                    applies = false;
                    break;
                }
                Fit::Unknown(why) => here = here.or(Some((c, why))),
            }
        }
        if applies {
            left.push((r, at));
            unknown = unknown.or(here);
        }
    }
    // What the rules that are left write at a column, at the types this goal fixes.
    let types_at = |kb: &mut KnowledgeBase, c: usize| -> Vec<ColumnWritten> {
        left.iter()
            .map(|(r, at)| match &opened[*r][c] {
                ColumnWritten::Type(ty) => ColumnWritten::Type(walk_type_deep_value(kb, at, ty)),
                ColumnWritten::Nothing => ColumnWritten::Nothing,
            })
            .collect()
    };
    let shown = |types: Vec<ColumnWritten>| -> Vec<Option<Value>> {
        types
            .into_iter()
            .map(|w| match w {
                ColumnWritten::Type(ty) => Some(ty),
                ColumnWritten::Nothing => None,
            })
            .collect()
    };
    if let Some((c, why)) = unknown {
        let types = types_at(kb, c);
        return Choice::Unknown {
            slot: columns[c].slot,
            why,
            written: shown(types),
        };
    }
    // An argument with no type excludes no rule, and takes the one type the rules left write.
    for (c, argument) in arguments.iter().enumerate() {
        let Err(why) = argument else { continue };
        if !columns[c].differs {
            continue;
        }
        let types = types_at(kb, c);
        if types.iter().any(|ty| !written_alike(kb, &types[0], ty, &mut Vec::new())) {
            return Choice::Unknown {
                slot: columns[c].slot,
                why: why.clone(),
                written: shown(types),
            };
        }
    }
    // A rule that writes no type at a column is called at the argument's own, where it has one.
    let mut chosen = Vec::with_capacity(left.len());
    for (r, at) in &left {
        let mut types = Vec::with_capacity(columns.len());
        for (written, argument) in opened[*r].iter().zip(&arguments) {
            types.push(match (written, argument) {
                (ColumnWritten::Type(ty), _) => walk_type_deep_value(kb, at, ty),
                (ColumnWritten::Nothing, Ok(argument)) => argument.clone(),
                (ColumnWritten::Nothing, Err(_)) => Value::Var(Var::Global(kb.fresh_var(name))),
            });
        }
        chosen.push((*r, types));
    }
    Choice::Rules(chosen)
}
