//! Proposal 077 S2b (WI-20261127-V69PS) — A CONDITIONAL `SortDomain` BLOCK'S MEMBER GOALS, READ
//! THROUGH ITS OWN DICTIONARY.
//!
//! ```text
//! sort Box[T]
//!   entity nobox
//!   entity box(v: T)
//!   provides SortDomain[T = Box[T = T]] :- SortDomain[T = T] where
//!     rule fill(nobox) :- true
//!     rule fill(box(v: ?v)) :- SortDomain[T = T].fill(?v)
//!   end
//! end
//! ```
//!
//! The goal `SortDomain[T = T].fill(?v)` fills `?v` from the domain of `T` — the provision's
//! condition, whose dictionary is a slot of the one the block's `fill` is handed. A derived
//! `fill` clause reads that slot one way, and this pass writes the block's clause the same way
//! (`kb::fill_derive`, `emit_fill_clauses`): the clause reads its own `SortDomain` dictionary
//! once, witnessed by the value its head matched, and a goal at condition `k` becomes
//! `apply_domain(__domain_sub(?self, sub_offset + k), ?v)`. So the resolver runs a block's `fill`
//! as it runs a written domain's: it hands the dictionary to the clause's `SortDomain` read
//! (`resolve::fill_goal`), and `apply_domain` evaluates the slot.
//!
//! AFTER `type_rule_bodies`, as the typed-head pass is: the typer reads the goal the author
//! wrote, and the goals written here do not feed the inference. BEFORE the goal routing, whose
//! bracket check refuses a spec's rule goal no clause answers (`refuse_unread_brackets`): a goal
//! this pass lowers is no longer one, and a goal it leaves — a bracket at a concrete type, or at
//! a parameter the provision takes no condition at — is refused there, by name.

use super::*;

/// The pass that stamps the goals [`lower_block_condition_goals`] writes.
const BLOCK_CONDITION_PASS: &str = "anthill.kb.passes.block_condition_goals";

/// The symbols a lowered clause is spelled with — `None` in a KB that never loaded them, where
/// no block has conditions to read (`load::derive_sort_domains` refuses one first).
struct BlockSyms {
    fill_member: Symbol,
    spec: Symbol,
    apply: Symbol,
    find_dictionary: Symbol,
    sub: Symbol,
    out_label: Symbol,
}

impl BlockSyms {
    fn resolve(kb: &mut KnowledgeBase) -> Option<Self> {
        let fill_member = kb.try_resolve_symbol(&format!("{FILLABLE_SPEC}.fill"))?;
        let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
        Some(Self {
            fill_member: kb.canonical_sym(fill_member),
            spec: kb.canonical_sort_sym(spec),
            apply: kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?,
            find_dictionary: find_dictionary_symbol(kb)?,
            sub: kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_SUB)?,
            out_label: kb.intern(REQUIREMENT_OUT_LABEL),
        })
    }
}

/// Lower every member goal at a condition in the clauses of each conditional `SortDomain`
/// block's `fill` — a written domain with conditions, which only a block has
/// (`fill_derive::WrittenDomain`). Idempotent: a lowered goal is no member goal, so a second run
/// finds nothing; a sealed load's clauses were lowered in that load.
pub(super) fn lower_block_condition_goals(kb: &mut KnowledgeBase) {
    let mut blocks: Vec<(Symbol, crate::kb::fill_derive::SortDomainEntry)> = kb
        .sort_domains
        .iter()
        .filter(|(_, e)| e.kind == crate::kb::fill_derive::SortDomainKind::Written && !e.conditions.is_empty())
        .map(|(s, e)| (s.sym(), e.clone()))
        .collect();
    if blocks.is_empty() {
        return;
    }
    // In the sorts' interning order, so the frames grow alike on every run.
    blocks.sort_by_key(|(s, _)| s.to_bits());
    let Some(syms) = BlockSyms::resolve(kb) else {
        return;
    };
    let pass = kb.register_pass(BLOCK_CONDITION_PASS);
    for (_, entry) in blocks {
        for rid in kb.rules_by_functor(entry.fill) {
            if kb.is_fact(rid) || rule_body_is_typed_once(kb, rid) {
                continue;
            }
            lower_clause(kb, rid, &entry, &syms, pass);
        }
    }
}

/// The condition `k` a body goal fills at — `SortDomain[T = P].fill(x)`, `P` the parameter of
/// `entry`'s condition `k` — or `None` for any other goal.
fn condition_goal(
    kb: &KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    syms: &BlockSyms,
    entry: &crate::kb::fill_derive::SortDomainEntry,
) -> Option<usize> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type: Some(recv),
    }) = node.as_expr()
    else {
        return None;
    };
    if kb.canonical_sym(*functor) != syms.fill_member
        || pos_args.len() != 1
        || !named_args.is_empty()
        || !type_args.is_empty()
    {
        return None;
    }
    let head = recv.head(kb).functor_sym()?;
    if kb.canonical_sort_sym(head) != syms.spec {
        return None;
    }
    let ViewHead::Var(v) = recv.named_field(kb, "T")?.head(kb) else {
        return None;
    };
    let j = entry
        .params
        .iter()
        .position(|p| matches!(kb.get_term(p.var), Term::Var(pv) if *pv == v))?;
    entry.conditions.iter().position(|&c| c == j)
}

/// Lower the member goals of one clause of a block's `fill`, and give it its read.
fn lower_clause(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    entry: &crate::kb::fill_derive::SortDomainEntry,
    syms: &BlockSyms,
    pass: crate::kb::occurrence::PassId,
) {
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let at: Vec<Option<usize>> = body.iter().map(|n| condition_goal(kb, n, syms, entry)).collect();
    let Some(first) = at.iter().position(Option::is_some) else {
        return;
    };
    let anchor = Rc::clone(&body[first]);
    let owner = anchor.owner;
    let span = anchor.span;
    // The witness: the value the head matched, which a read handed no dictionary builds one from.
    let head = kb.rule_head_value(rid).clone();
    let witness = head
        .pos_arg(kb, 0)
        .map(|item| item.to_value())
        .and_then(|v| crate::kb::node_occurrence::value_to_term(kb, &v).ok())
        .expect("a block's `fill` clause has one argument, a value with a term");
    let witness = crate::kb::node_occurrence::materialize_at(kb, witness, span);
    // The clause's own dictionary: a new clause variable, appended to the frame as the
    // typed-head pass appends its own (`implicit_domain_goals`).
    let self_index = kb.rule_globals(rid).len() as u32;
    let self_name = kb.intern("self");
    let self_var = kb.fresh_var(self_name);
    let bounds = kb.rule_type_bounds(rid).to_vec();
    kb.extend_rule_frame_with_bounds(rid, &[self_var], bounds);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let synthesized = |e: Expr, anchor: &Rc<NodeOccurrence>| {
        NodeOccurrence::synthesized_expr(e, Rc::clone(anchor), pass, owner)
    };
    let read = synthesized(
        Expr::Apply {
            recv_type: None,
            functor: syms.find_dictionary,
            pos_args: vec![node(Expr::Ref(syms.spec)), node(Expr::Ref(syms.spec)), witness],
            named_args: vec![(syms.out_label, node(Expr::Var(Var::DeBruijn(self_index))))],
            type_args: Vec::new(),
        },
        &anchor,
    );
    let mut lowered: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(body.len() + 1);
    lowered.push(read);
    for (goal, k) in body.into_iter().zip(at) {
        let Some(k) = k else {
            lowered.push(goal);
            continue;
        };
        let Some(Expr::Apply { pos_args, .. }) = goal.as_expr() else {
            unreachable!("a condition goal is an application");
        };
        let value = Rc::clone(&pos_args[0]);
        let slot = synthesized(
            Expr::Apply {
                recv_type: None,
                functor: syms.sub,
                pos_args: vec![
                    node(Expr::Var(Var::DeBruijn(self_index))),
                    node(Expr::Const(Literal::Int((entry.sub_offset + k) as i64))),
                ],
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            &goal,
        );
        lowered.push(synthesized(
            Expr::Apply {
                recv_type: None,
                functor: syms.apply,
                pos_args: vec![slot, value],
                named_args: Vec::new(),
                type_args: Vec::new(),
            },
            &goal,
        ));
    }
    kb.set_rule_body_nodes(rid, lowered);
}
