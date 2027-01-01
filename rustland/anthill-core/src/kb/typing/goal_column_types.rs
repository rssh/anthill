//! Proposal 077 S3.5b (060.1 §9 item 5) — THE TYPES A GOAL PUTS ITS RELATION'S COLUMNS AT, AS ITS
//! CLAUSE'S TYPING FIXES THEM.
//!
//! A goal's citation passes each typed column's `SortDomain` parameter read of its callee the
//! dictionary at the type the goal puts the column's variable at (077 S3.3). That type is the
//! typing's: once a clause or a query is typed, each goal it commits to has each argument at the
//! type the clause fixes, met with its column. The types are written on the goal
//! ([`stamp_goal_column_types`]) as the goal's application with each argument its type, and the
//! routing pass reads them: it meets each callee clause's bounds with them (`stamped_param_at`,
//! rule_goal_routes).
//!
//! The types are in the terms the clause's typing writes on its variables' leaves: a type
//! parameter of the clause is the variable it is there, which the routing tells by those leaves
//! ([`caller_slot_at`]). One mark stands in for what a variable of the typing does not say:
//! `__any_type` ([`FACT_KEY_ANY`]) where the goal is at every instance of a slot (060.1 §8.20).
//! `[]` is at `List[T = __any_type]`, as is `?l` of `?l <=> []`.
//!
//! A goal on a relation of the clause's own sort is NOT written at the clause's own parameter,
//! though its fact key is ([`at_the_clause_instance`], S3.4). Its copy of the parameter is the
//! variable its arguments' leaves hold, and the routing finds the clause's read by that variable.
//! MEASURED: written at the clause's `T`, `again(?y) :- dom(?y)` in `sort Wrap[T]` passed `dom`
//! nothing, as `again` holds no read at its own `T`; the column `?y` it does hold a read for is at
//! the goal's copy.

use super::*;

/// One goal's column types: the goal's application with each argument the type the clause's
/// typing gives it there ([`settle_goal_column_types`]).
#[derive(Clone)]
pub(super) struct GoalColumnTypes {
    pub(super) goal: Rc<NodeOccurrence>,
    pub(super) columns: TermId,
    /// 077 S3.5d — has the clause's typing refused the goal ([`mark_refused_goals`])?
    pub(super) refused: bool,
}

/// 077 S3.5b — the types each goal of `cited` puts its relation's columns at, once the clause or
/// query is typed: at a column the clause types, the column's type as the typing leaves it (the
/// goal's argument was met with it); at a column of some type, which meets nothing, the
/// argument's own type; at a column where no rule writes one, the mark of any type. The mark of the module doc is written in, and the rigids a head's bound
/// read a parameter at are the parameter again ([`unrigidify_clause_types`]).
pub(super) fn settle_goal_column_types(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    cited: &[CitedGoal],
    rigids: &[(VarId, VarId)],
) -> Vec<GoalColumnTypes> {
    if cited.is_empty() {
        return Vec::new();
    }
    let any = fact_key_any(kb);
    let mut every_instance = Substitution::new();
    for v in every_instance_vars(kb, site, st) {
        every_instance.bind_term(kb, v, any);
    }
    let mut out = Vec::with_capacity(cited.len());
    for goal in cited {
        let Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) = goal.goal.as_expr()
        else {
            unreachable!("a goal a clause cites is an application");
        };
        let functor = *functor;
        let column_type = |kb: &mut KnowledgeBase, slot: SlotKey, arg: &Rc<NodeOccurrence>| -> TermId {
            let ty = match goal.columns.iter().find(|(s, _)| *s == slot) {
                Some((_, ColumnType::Of(ty))) => walk_type_deep_value(kb, &st.subst, ty),
                None if takes_any_term(kb, functor, slot) => return any,
                Some((_, ColumnType::Some)) | None => argument_type(kb, st, arg),
            };
            let ty = unrigidify_clause_types(kb, rigids, &ty);
            let ty = walk_type_deep_value(kb, &every_instance, &ty);
            crate::kb::node_occurrence::value_to_term(kb, &ty).expect("a column's type is a type, which has a term")
        };
        let pos: SmallVec<[TermId; 4]> = pos_args
            .iter()
            .enumerate()
            .map(|(i, a)| column_type(kb, SlotKey::Pos(i), a))
            .collect();
        let named: SmallVec<[(Symbol, TermId); 2]> = named_args
            .iter()
            .map(|(k, a)| (*k, column_type(kb, SlotKey::Named(*k), a)))
            .collect();
        let columns = kb.alloc(Term::Fn {
            functor,
            pos_args: pos,
            named_args: named,
        });
        out.push(GoalColumnTypes {
            goal: Rc::clone(&goal.goal),
            columns,
            refused: false,
        });
    }
    out
}

/// Does no rule of `functor` write a type at column `slot`, in a pattern neither? No rule reads the
/// type of an argument there, so a goal says nothing of it: the argument's own would be a variable
/// stored for each query whose variable stands there.
/// MEASURED without this: 2 terms more in the store for each query (`wi_n20ez_…`, `wi_9wvt7_review7_…`).
fn takes_any_term(kb: &KnowledgeBase, functor: Symbol, slot: SlotKey) -> bool {
    kb.rules_by_functor_iter(functor).all(|rid| {
        let bounds = kb.rule_type_bounds(rid);
        bounds.is_empty()
            || rule_head_var_slots(kb, rid)
                .iter()
                .any(|(at, _, d)| *at == slot && bounds.iter().all(|(of, _)| of != d))
    })
}

/// 077 S3.5b — write each goal's column types ([`settle_goal_column_types`]) on it, and clear them
/// from every other goal of `body` they were written on before: a goal the clause no longer
/// commits to keeps none.
pub(super) fn stamp_goal_column_types(body: &[Rc<NodeOccurrence>], types: &[GoalColumnTypes]) {
    let mut stack: Vec<Rc<NodeOccurrence>> = body.to_vec();
    while let Some(occ) = stack.pop() {
        let columns = types
            .iter()
            .find(|t| Rc::ptr_eq(&t.goal, &occ))
            .map(|t| crate::kb::node_occurrence::GoalColumnStamp {
                columns: t.columns,
                refused: t.refused,
                unheld: false,
            });
        if columns.is_some() || occ.column_types().is_some() {
            occ.set_column_types(columns);
        }
        if let Some(expr) = occ.as_expr() {
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        }
    }
}

/// 077 S3.5d — mark each goal of `types` the clause's typing refused: one a refusal of
/// `disagreements` or `found` is written within, as 060.1 §9 item 2's refusal tells a goal
/// refused already ([`refuse_unfixed_relation_goals`]). The routing refuses no such goal again
/// for the `SortDomain` its caller holds no read of (`rule_goal_routes::domain_param_route`): one
/// fault, one refusal.
pub(super) fn mark_refused_goals(
    types: &mut [GoalColumnTypes],
    disagreements: &[ClauseDisagreement],
    found: &[ClauseDisagreement],
) {
    for written in types {
        let Some(extent) = occurrence_extent(&written.goal) else {
            continue;
        };
        written.refused = disagreements
            .iter()
            .chain(found.iter())
            .any(|d| d.span.is_some_and(|s| span_within(s, extent)));
    }
}
