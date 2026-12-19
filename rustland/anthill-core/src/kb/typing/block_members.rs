//! Proposal 077 S2b–S2c (WI-20261127-V69PS) — A CONDITIONAL BLOCK'S MEMBER GOALS, READ THROUGH ITS
//! OWN DICTIONARY; and a spec's rule member read through a requirement's (S2c).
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
/// no block has conditions to read.
struct BlockSyms {
    /// `SortDomain.fill` and `SortDomain`, canonical: the member and spec `apply_domain` reads.
    fill_member: Option<Symbol>,
    sort_domain: Option<Symbol>,
    /// `SortDomain.check`, canonical: the member `apply_check` reads (077 S3b).
    check_member: Option<Symbol>,
    apply_domain: Symbol,
    apply_check: Symbol,
    apply_member: Symbol,
    find_dictionary: Symbol,
    sub: Symbol,
    out_label: Symbol,
}

impl BlockSyms {
    fn resolve(kb: &mut KnowledgeBase) -> Option<Self> {
        Some(Self {
            fill_member: kb
                .try_resolve_symbol(SORT_DOMAIN_FILL)
                .map(|f| kb.canonical_sym(f)),
            sort_domain: kb
                .try_resolve_symbol(SORT_DOMAIN_SPEC)
                .map(|s| kb.canonical_sort_sym(s)),
            check_member: kb
                .try_resolve_symbol(SORT_DOMAIN_CHECK)
                .map(|c| kb.canonical_sym(c)),
            apply_domain: kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?,
            apply_check: kb.try_resolve_symbol(APPLY_CHECK_GOAL)?,
            apply_member: kb.try_resolve_symbol(APPLY_MEMBER_GOAL)?,
            find_dictionary: find_dictionary_symbol(kb)?,
            sub: kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_SUB)?,
            out_label: kb.intern(REQUIREMENT_OUT_LABEL),
        })
    }
}

/// One CONDITIONAL provision block, as this pass reads it: the spec of its provision (what its
/// clauses' own dictionary is a dictionary of), the relations its rules answer the spec's
/// members with, the provision's conditions in the order written, and where they start among the
/// dictionary's subs.
struct Block {
    spec: Symbol,
    /// Each relation and the member it answers.
    relations: Vec<(Symbol, Symbol)>,
    conditions: Vec<BlockCondition>,
    sub_offset: usize,
}

/// One condition of a block's provision, as a goal's bracket is matched against it: the spec it
/// asks (canonical), and each binding it asks it at — the key, and the provider's parameter by
/// its canonical variable. `None` where a binding is no parameter of the provider, or the
/// condition is on a named slot's provider (`O: Ord[T]`): such a condition matches no goal, which
/// the routing's bracket check then refuses.
struct BlockCondition {
    spec: Option<Symbol>,
    bindings: Option<Vec<(String, Var)>>,
}

/// Proposal 077 S2c — the conditions of `spec`'s provision by `provider`, in the order written,
/// and where they start among a dictionary's subs: after the spec's own chain and the provider's
/// sort-level `requires` (the typer's layout, as `sort_domain_sub_offset` says for `SortDomain`).
/// `Err` where the typer lays the dictionary out otherwise — the provider provides `spec` in more
/// than one clause, conditional or not, read as alternatives with no condition slot. An
/// unconditional provision has no conditions, at offset 0.
pub(crate) fn block_layout(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
) -> Result<(Vec<crate::kb::ProvisionCondition>, usize), String> {
    let spec = kb.canonical_sort_sym(spec);
    let mut groups: Vec<crate::kb::ProvisionCondition> = Vec::new();
    let mut found = 0;
    for g in provision_conditions(kb, provider) {
        if kb.canonical_sort_sym(g.provided) == spec {
            found += 1;
            groups = g.conditions;
        }
    }
    let another = format!(
        "`{}` provides `{}` in another clause too, so a dictionary of it holds no condition the \
         block could read",
        kb.qualified_name_of(provider),
        kb.local_name_of(spec),
    );
    if found > 1 {
        return Err(another);
    }
    if groups.is_empty() {
        return Ok((groups, 0));
    }
    let sub_offset = direct_requires_chain_rc(kb, spec).len()
        + provider_dict_entries(kb, provider, None).entries.len();
    let layout = dict_layout(kb, spec, provider, None);
    if layout.spec_len + layout.provider_len != sub_offset + groups.len() {
        return Err(another);
    }
    Ok((groups, sub_offset))
}

/// Every conditional block: a `SortDomain` block's `fill` (a written domain with conditions,
/// which only a block has, `fill_derive::WrittenDomain`) and every other spec's block, by its
/// filed members ([`KnowledgeBase::rule_members`]). In the providers' and specs' interning order,
/// so the frames grow alike on every run. A block whose layout is refused is the drain's to
/// refuse (`load::file_block_members`, `load::sort_domain_block_conditions`), and is skipped.
fn conditional_blocks(kb: &mut KnowledgeBase, syms: &BlockSyms) -> Vec<Block> {
    let mut groups: Vec<((Symbol, Symbol), Vec<(Symbol, Symbol)>)> = Vec::new();
    let mut add = |provider: Symbol, spec: Symbol, relation: Symbol, member: Symbol| {
        match groups.iter_mut().find(|(key, _)| *key == (provider, spec)) {
            Some((_, relations)) if !relations.iter().any(|(r, _)| *r == relation) => {
                relations.push((relation, member))
            }
            Some(_) => {}
            None => groups.push(((provider, spec), vec![(relation, member)])),
        }
    };
    if let (Some(sort_domain), Some(fill)) = (syms.sort_domain, syms.fill_member) {
        for (decl, entry) in &kb.sort_domains {
            // A block's: the sort's own `fill` reads no condition (`WrittenIn::Sort`).
            if entry.kind == crate::kb::fill_derive::SortDomainKind::Written(crate::kb::WrittenIn::Block)
                && !entry.conditions.is_empty()
            {
                add(decl.sym(), sort_domain, entry.fill, fill);
                // 077 S3b — its `check`, written or derived from `fill`, and the cases a derived
                // one copies from `fill`'s clauses, read through the same dictionary: a case's
                // call of `check` is its recursion, and its condition's `check` reads a slot.
                if let Some(check) = syms.check_member {
                    add(decl.sym(), sort_domain, entry.check, check);
                    if let Some(cases) = entry.check_cases {
                        add(decl.sym(), sort_domain, cases, check);
                    }
                }
            }
        }
    }
    // A block's members: the provider's own rule, which a `provides` line takes, reads no
    // condition (`WrittenIn::Sort`).
    for (&(provider, spec, member), filed) in &kb.rule_members {
        if filed.written_in == crate::kb::WrittenIn::Block {
            add(provider.sym(), spec, filed.relation, member);
        }
    }
    groups.sort_by_key(|((provider, spec), _)| (provider.to_bits(), spec.to_bits()));
    let mut blocks = Vec::new();
    for ((provider, spec), relations) in groups {
        let Ok((conditions, sub_offset)) = block_layout(kb, provider, spec) else {
            continue;
        };
        if conditions.is_empty() {
            continue;
        }
        let conditions = conditions
            .iter()
            .map(|c| block_condition(kb, c))
            .collect();
        blocks.push(Block {
            spec,
            relations,
            conditions,
            sub_offset,
        });
    }
    blocks
}

/// A provision's condition as a goal's bracket is matched against it ([`BlockCondition`]).
fn block_condition(kb: &KnowledgeBase, condition: &crate::kb::ProvisionCondition) -> BlockCondition {
    let c = condition.spec();
    let spec = spec_base_functor(kb, c).map(|s| kb.canonical_sort_sym(s));
    let bindings = match condition {
        crate::kb::ProvisionCondition::AtSlot { .. } => None,
        crate::kb::ProvisionCondition::Spec(c) => unwrap_spec_view_value(kb, c).and_then(|(_, bindings)| {
            bindings
                .iter()
                .map(|(key, value)| {
                    let decl = match value.head(kb) {
                        ViewHead::Ident(s)
                        | ViewHead::Functor {
                            functor: s,
                            pos_arity: 0,
                            named_arity: 0,
                        } => s,
                        _ => return None,
                    };
                    let var = kb.canonical_type_param_var(decl)?;
                    match kb.get_term(var) {
                        Term::Var(v) => Some((kb.local_name_of(*key).to_string(), *v)),
                        _ => None,
                    }
                })
                .collect()
        }),
    };
    BlockCondition { spec, bindings }
}

/// Lower every goal at a condition in the clauses of each conditional block's relations
/// ([`conditional_blocks`]). Idempotent: a lowered goal is no member goal, so a second run finds
/// nothing; a sealed load's clauses were lowered in that load.
pub(super) fn lower_block_condition_goals(kb: &mut KnowledgeBase) {
    let Some(syms) = BlockSyms::resolve(kb) else {
        return;
    };
    let blocks = conditional_blocks(kb, &syms);
    if blocks.is_empty() {
        return;
    }
    let pass = kb.register_pass(BLOCK_CONDITION_PASS);
    for block in &blocks {
        for &(relation, _) in &block.relations {
            for rid in kb.rules_by_functor(relation) {
                if kb.is_fact(rid) || rule_body_is_typed_once(kb, rid) {
                    continue;
                }
                lower_clause(kb, rid, block, &syms, pass);
            }
        }
    }
}

/// What a goal of a conditional block's clause is read as, through the clause's own dictionary.
enum Lowered {
    /// `C[T = P].m(x…)`, its bracket condition `k`'s: read through slot `k` of the dictionary,
    /// `fill` at a `SortDomain` condition by `apply_domain`, `check` by `apply_check`.
    Condition { k: usize, spec: Symbol, member: Symbol, dispatch: Dispatch },
    /// A call of the block's own member relation (`pick(?l)` in `pick`'s own clause, its
    /// recursion): read through the dictionary the clause was handed, as a derived clause
    /// recurses (`fill_derive`'s `SelfDict`) — at the block's own type.
    Own { member: Symbol, dispatch: Dispatch },
}

/// Which kernel goal a lowered member goal is dispatched by: `SortDomain`'s two members have
/// their own (`apply_domain` for `fill`, `apply_check` for `check`, 077 S3b), reading a
/// `SortDomain` dictionary; any other spec's member is `apply_member`'s.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dispatch {
    Fill,
    Check,
    Member,
}

impl Dispatch {
    fn of(syms: &BlockSyms, spec: Symbol, member: Symbol, arity: usize) -> Self {
        if syms.sort_domain != Some(spec) || arity != 1 {
            return Dispatch::Member;
        }
        if syms.fill_member == Some(member) {
            Dispatch::Fill
        } else if syms.check_member == Some(member) {
            Dispatch::Check
        } else {
            Dispatch::Member
        }
    }
}

/// What `node` is read as in a clause of `block` ([`Lowered`]), or `None` for any other node.
fn lowered_goal(
    kb: &KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    block: &Block,
    syms: &BlockSyms,
) -> Option<Lowered> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = node.as_expr()
    else {
        return None;
    };
    if !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    let Some(recv) = recv_type else {
        let relation = kb.canonical_sym(*functor);
        let &(_, member) = block
            .relations
            .iter()
            .find(|(r, _)| kb.canonical_sym(*r) == relation)?;
        let dispatch = Dispatch::of(syms, block.spec, member, pos_args.len());
        return Some(Lowered::Own { member, dispatch });
    };
    let ViewHead::Functor {
        functor: head,
        named_arity,
        ..
    } = recv.head(kb)
    else {
        return None;
    };
    let head = kb.canonical_sort_sym(head);
    let owner = rule_member_spec(kb, *functor)?;
    let k = block.conditions.iter().position(|c| {
        c.spec == Some(head)
            && spec_reaches(kb, head, owner)
            && c.bindings.as_ref().is_some_and(|bindings| {
                bindings.len() == named_arity
                    && bindings.iter().all(|(key, var)| {
                        recv.named_field(kb, key)
                            .is_some_and(|arg| matches!(arg.head(kb), ViewHead::Var(v) if v == *var))
                    })
            })
    })?;
    let member = kb.canonical_sym(*functor);
    let dispatch = Dispatch::of(syms, head, member, pos_args.len());
    Some(Lowered::Condition {
        k,
        spec: head,
        member,
        dispatch,
    })
}

/// The first node under `nodes`, at any depth, a clause of `block` reads through its dictionary.
fn first_lowered(
    kb: &KnowledgeBase,
    nodes: &[Rc<NodeOccurrence>],
    block: &Block,
    syms: &BlockSyms,
) -> Option<Rc<NodeOccurrence>> {
    let mut stack: Vec<Rc<NodeOccurrence>> = nodes.iter().rev().cloned().collect();
    while let Some(node) = stack.pop() {
        if lowered_goal(kb, &node, block, syms).is_some() {
            return Some(node);
        }
        if let Some(expr) = node.as_expr() {
            let mut children = Vec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            stack.extend(children.into_iter().rev());
        }
    }
    None
}

/// What [`lower_node`] writes with.
struct LowerCx<'a> {
    block: &'a Block,
    syms: &'a BlockSyms,
    pass: crate::kb::occurrence::PassId,
    self_index: u32,
}

/// `node` with every goal under it a clause of `block` reads through its dictionary rewritten
/// so ([`Lowered`]), at any depth — a goal under `not` or a disjunction runs where the clause's
/// read has bound the dictionary.
fn lower_node(kb: &KnowledgeBase, node: &Rc<NodeOccurrence>, cx: &LowerCx) -> Rc<NodeOccurrence> {
    let Some(expr) = node.as_expr() else {
        return Rc::clone(node);
    };
    if let Some(lowered) = lowered_goal(kb, node, cx.block, cx.syms) {
        let Expr::Apply { pos_args, .. } = expr else {
            unreachable!("a lowered goal is an application");
        };
        let at = |e: Expr| NodeOccurrence::new_expr(e, node.span, node.owner);
        let synthesized = |e: Expr| NodeOccurrence::synthesized_expr(e, Rc::clone(node), cx.pass, node.owner);
        let own = || at(Expr::Var(Var::DeBruijn(cx.self_index)));
        let (dictionary, spec, member, dispatch) = match lowered {
            Lowered::Condition { k, spec, member, dispatch } => {
                let slot = synthesized(Expr::Apply {
                    recv_type: None,
                    functor: cx.syms.sub,
                    pos_args: vec![
                        own(),
                        at(Expr::Const(Literal::Int((cx.block.sub_offset + k) as i64))),
                    ],
                    named_args: Vec::new(),
                    type_args: Vec::new(),
                });
                (slot, spec, member, dispatch)
            }
            Lowered::Own { member, dispatch } => (own(), cx.block.spec, member, dispatch),
        };
        let args: Vec<Rc<NodeOccurrence>> = pos_args.iter().map(|a| lower_node(kb, a, cx)).collect();
        let (functor, operands) = match dispatch {
            Dispatch::Fill => (cx.syms.apply_domain, vec![dictionary, Rc::clone(&args[0])]),
            Dispatch::Check => (cx.syms.apply_check, vec![dictionary, Rc::clone(&args[0])]),
            Dispatch::Member => {
                let mut operands = vec![dictionary, at(Expr::Ref(spec)), at(Expr::Ref(member))];
                operands.extend(args);
                (cx.syms.apply_member, operands)
            }
        };
        return synthesized(Expr::Apply {
            recv_type: None,
            functor,
            pos_args: operands,
            named_args: Vec::new(),
            type_args: Vec::new(),
        });
    }
    let mut children = Vec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    if children.is_empty() {
        return Rc::clone(node);
    }
    let lowered: Vec<Rc<NodeOccurrence>> = children.iter().map(|c| lower_node(kb, c, cx)).collect();
    if lowered.iter().zip(&children).all(|(a, b)| Rc::ptr_eq(a, b)) {
        return Rc::clone(node);
    }
    crate::kb::simp_rewrite::reassemble(node, &lowered)
}

/// Lower the goals one clause of a block's relation reads through its dictionary, and give it
/// its read.
fn lower_clause(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    block: &Block,
    syms: &BlockSyms,
    pass: crate::kb::occurrence::PassId,
) {
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let Some(anchor) = first_lowered(kb, &body, block, syms) else {
        return;
    };
    // The witness: the value the head matched, which a read handed no dictionary builds one
    // from. A relation of no argument has none, and its goals are left to the bracket check.
    let head = kb.rule_head_value(rid).clone();
    let Some(witness) = head
        .pos_arg(kb, 0)
        .map(|item| item.to_value())
        .and_then(|v| crate::kb::node_occurrence::value_to_term(kb, &v).ok())
    else {
        return;
    };
    let owner = anchor.owner;
    let span = anchor.span;
    let witness = crate::kb::node_occurrence::materialize_at(kb, witness, span);
    // The clause's own dictionary: a new clause variable, appended to the frame as the
    // typed-head pass appends its own (`implicit_domain_goals`).
    let self_index = kb.rule_globals(rid).len() as u32;
    let self_name = kb.intern("self");
    let self_var = kb.fresh_var(self_name);
    let bounds = kb.rule_type_bounds(rid).to_vec();
    kb.extend_rule_frame_with_bounds(rid, &[self_var], bounds);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let read = NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: syms.find_dictionary,
            pos_args: vec![node(Expr::Ref(block.spec)), node(Expr::Ref(block.spec)), witness],
            named_args: vec![(syms.out_label, node(Expr::Var(Var::DeBruijn(self_index))))],
            type_args: Vec::new(),
        },
        Rc::clone(&anchor),
        pass,
        owner,
    );
    let cx = LowerCx {
        block,
        syms,
        pass,
        self_index,
    };
    let mut lowered: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(body.len() + 1);
    lowered.push(read);
    lowered.extend(body.iter().map(|n| lower_node(kb, n, &cx)));
    kb.set_rule_body_nodes(rid, lowered);
}

/// Proposal 077 S2c — the pass that stamps a woven rule-member goal (`rule_requirements`'
/// `Weave::Member`).
pub(super) const RULE_MEMBER_WEAVE_PASS: &str = "anthill.kb.passes.rule_member_weave";

/// Proposal 077 S2c (WI-20261127-V69PS) — the spec whose RULE MEMBER `rule` is: a predicate
/// DECLARED in a SPEC — a sort that may be provided (one with no constructors, kernel-language
/// §5.1) and has a type parameter to be provided at — with no clause of its own: what only a
/// provider's relation answers (`SortDomain.fill`, `Pick.pick`). `None` for any other symbol. A
/// sort with no type parameter is no spec here: a relation it declares may take its rows from a
/// later load, as a namespace's does (proposal 061, guardians' `in_org`).
pub(crate) fn rule_member_spec(kb: &KnowledgeBase, rule: Symbol) -> Option<Symbol> {
    if kb.predicate_declarations_of(rule).is_empty() || !kb.rules_by_functor(rule).is_empty() {
        return None;
    }
    let owner = impl_parent_sort_of_op(kb, rule)?;
    (sort_may_be_provided(kb, owner) && sort_is_parametric(kb, owner)).then(|| kb.canonical_sort_sym(owner))
}

/// Does a requirement of `spec` reach the members of `owner`: is `owner` the spec, or a spec it
/// provides, transitively (`SortDomain` provides `Fillable`, whose `fill` a `SortDomain`
/// dictionary answers)?
pub(crate) fn spec_reaches(kb: &KnowledgeBase, spec: Symbol, owner: Symbol) -> bool {
    let target = kb.symbols.scope_id(kb.canonical_sort_sym(owner));
    let mut seen: HashSet<crate::intern::ScopeId> = HashSet::new();
    let mut stack = vec![kb.symbols.scope_id(kb.canonical_sort_sym(spec))];
    while let Some(scope) = stack.pop() {
        if scope == target {
            return true;
        }
        if seen.insert(scope) {
            stack.extend(kb.symbols.provision_parents(scope));
        }
    }
    false
}

/// Proposal 077 S2c — the RULE MEMBER goals in `body_nodes` a requirement of `spec` covers, each
/// with its member: a positional goal of a member the spec reaches ([`spec_reaches`]),
/// `Pick.pick(?x)`, `SortDomain.fill(?x)`. A goal written with a bracket is its own selection, not
/// the requirement's: it is left to the routing's bracket check (`refuse_unread_brackets`).
pub(super) fn collect_covered_member_goals(
    kb: &KnowledgeBase,
    body_nodes: &[Rc<NodeOccurrence>],
    spec: Symbol,
) -> Vec<(Rc<NodeOccurrence>, Symbol)> {
    let mut out: Vec<(Rc<NodeOccurrence>, Symbol)> = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = body_nodes.to_vec();
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
        let Expr::Apply {
            functor,
            named_args,
            type_args,
            recv_type: None,
            ..
        } = expr
        else {
            continue;
        };
        if !named_args.is_empty() || !type_args.is_empty() {
            continue;
        }
        if rule_member_spec(kb, *functor).is_some_and(|owner| spec_reaches(kb, spec, owner)) {
            out.push((Rc::clone(&node), *functor));
        }
    }
    out
}

/// Proposal 077 S2c — how a member goal a requirement of `spec` covers is woven: `apply_member(D,
/// Spec, member, args…)`, or `apply_domain(D, x)` for `fill` under `SortDomain` — `apply_domain`
/// is that member's dispatch, reading a `SortDomain` dictionary. `fill` under any other
/// requirement — a spec that provides `SortDomain` — is refused, as `check` is: that spec's
/// dictionary is laid out otherwise, so a `fill` relation would read its conditions in the wrong
/// place. Met only beside the refusal of that spec's own `provides SortDomain`, which is written
/// on no carrier (`typing::sort_domain_off_its_carrier`; MEASURED 2026-12-19, two errors). Before
/// `Fillable` was removed (2026-12-19), `fill` was its member, and this refused `fill` under a
/// `Fillable` requirement, which nothing dispatched.
pub(super) fn member_weave(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    member: Symbol,
    pass: crate::kb::occurrence::PassId,
) -> Result<Weave, String> {
    let fill = kb
        .try_resolve_symbol(SORT_DOMAIN_FILL)
        .map(|f| kb.canonical_sym(f));
    if fill == Some(kb.canonical_sym(member)) {
        let sort_domain = kb
            .try_resolve_symbol(SORT_DOMAIN_SPEC)
            .map(|s| kb.canonical_sort_sym(s));
        if sort_domain != Some(spec) {
            return Err(format!(
                "`fill` under a `{}` requirement is not dispatched (proposal 077 §9): a `fill` \
                 relation reads a `SortDomain` dictionary — state `SortDomain[T = …]` instead",
                kb.local_name_of(spec),
            ));
        }
        return Ok(Weave::Member {
            apply: kb
                .try_resolve_symbol(APPLY_DOMAIN_GOAL)
                .expect("`apply_domain` is a bootstrap builtin"),
            spec_member: None,
            pass,
        });
    }
    // 077 S3b — `check`, `SortDomain`'s own member: `apply_check(D, x)`, its dispatch, as
    // `apply_domain` is `fill`'s, and under `SortDomain` alone for the same reason.
    let check = kb
        .try_resolve_symbol(SORT_DOMAIN_CHECK)
        .map(|c| kb.canonical_sym(c));
    if check == Some(kb.canonical_sym(member)) {
        let sort_domain = kb
            .try_resolve_symbol(SORT_DOMAIN_SPEC)
            .map(|s| kb.canonical_sort_sym(s));
        if sort_domain != Some(spec) {
            return Err(format!(
                "`check` under a `{}` requirement is not dispatched (proposal 077 §9): a `check` \
                 relation reads a `SortDomain` dictionary — state `SortDomain[T = …]` instead",
                kb.local_name_of(spec),
            ));
        }
        return Ok(Weave::Member {
            apply: kb
                .try_resolve_symbol(APPLY_CHECK_GOAL)
                .expect("`apply_check` is a bootstrap builtin"),
            spec_member: None,
            pass,
        });
    }
    Ok(Weave::Member {
        apply: kb
            .try_resolve_symbol(APPLY_MEMBER_GOAL)
            .expect("`apply_member` is a bootstrap builtin"),
        spec_member: Some((spec, member)),
        pass,
    })
}

/// Proposal 077 S2c — refuse a rule MEMBER goal no requirement covers: `Pick.pick(?x)` in a rule
/// that states no `Pick` requirement reaches no clause — only a provider's relation answers it,
/// through a dictionary (`apply_member`) — and loaded and answered nothing before. Asked after
/// the guard pass has woven the covered ones; a goal written with a bracket is the routing's to
/// refuse (`refuse_unread_brackets`).
pub(super) fn refuse_uncovered_member_goals(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid) || rule_body_is_typed_once(kb, rid) || kb.is_clause_of_a_refused_load(rid) {
            continue;
        }
        // The specs the clause's requirements are at: a goal one of them reaches is the guards'
        // pass's — woven there, or refused there with its own reason. Not in a directional
        // equation's guard: the rewriter runs it, and hands it no dictionary (the guards' pass
        // reads none into it).
        let equation = kb.is_directional_equation(rid);
        let required: Vec<Symbol> = if equation {
            Vec::new()
        } else {
            kb.rule_provider_requirements(rid)
                .iter()
                .filter_map(|r| sort_functor_of_view(kb, &Value::term(r.instance)))
                .map(|s| kb.canonical_sort_sym(s))
                .collect()
        };
        let mut stack: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        while let Some(node) = stack.pop() {
            let Some(expr) = node.as_expr() else { continue };
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
            let Expr::Apply {
                functor,
                recv_type: None,
                ..
            } = expr
            else {
                continue;
            };
            let Some(owner) = rule_member_spec(kb, *functor) else {
                continue;
            };
            if required.iter().any(|&spec| spec_reaches(kb, spec, owner)) {
                continue;
            }
            let spec = kb.local_name_of(owner).to_string();
            refused.push((
                TypeError::Other {
                    site: TypeError::here(),
                    span: Some(node.span.span),
                    context: TypeErrorContext::Rule {
                        name: *functor,
                        field: RuleField::Body,
                    },
                    expected: format!(
                        "a requirement of `{spec}` the clause states, `:- {spec}[T = …]`, its \
                         dictionary reading the goal"
                    ),
                    actual: if equation {
                        format!(
                            "`{}` is a rule member of `{spec}`, answered by a provider's relation \
                             through a dictionary, and an equation's guard is run by the \
                             rewriter, which hands it none",
                            kb.qualified_name_of(*functor),
                        )
                    } else {
                        format!(
                            "`{}` is a rule member of `{spec}`, answered by a provider's relation \
                             through a dictionary, and no requirement of the clause covers this \
                             goal (a goal at a requirement is written positionally, with no \
                             bracket)",
                            kb.qualified_name_of(*functor),
                        )
                    },
                },
                Some(node.span.source),
            ));
        }
    }
    refused
}

/// Proposal 077 S3.1 (WI-20261127-V69PS) — a spec's rule member at a CONCRETE bracket, a goal of
/// any clause: `SortDomain[T = Colour].fill(?x)`, `Pick[T = Letter].pick(?x)`. The bracket names
/// one provision — a type has one `SortDomain`, its carrier's (077 §5.1), and a spec's member is
/// answered by the provider the bracket's type selects — so its dictionary is built at load, as a
/// guard's at a concrete type is ([`fetch_at_goal`]), and the goal reads it: `apply_domain(D, x)`
/// for `fill` under `SortDomain`, `apply_member(D, Spec, member, x…)` otherwise
/// ([`member_weave`]). Refused, located at the goal: a bracket at which the provisions build no
/// dictionary, with what the fetch says; `fill` under another spec than `SortDomain`, as under a
/// requirement. Left to the routing's bracket check (`refuse_unread_brackets`): a bracket naming a
/// type variable — a block's condition reads it ([`lower_block_condition_goals`]), a `check` at
/// the clause's own sort's parameter is lowered through the citation's dictionary
/// ([`lower_parameter_check_goal`]), and the check refuses any other —, the member applied where
/// it is no goal, and a directional equation's goal, which the rewriter runs. A query's goals are
/// lowered by [`lower_concrete_member_goal`] too, after the query's walk (077 S3b step 2,
/// `rule_goal_routes::lower_query_member_goals`).
///
/// AFTER the typer has read the goal as written, which typed its arguments at the bracket; BEFORE
/// the routing, whose bracket check refused every such goal before S3.1. Idempotent: a lowered
/// goal is no member goal, and a sealed load's clauses were lowered in that load.
pub(super) fn lower_concrete_member_goals(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid)
            || rule_body_is_typed_once(kb, rid)
            || kb.is_clause_of_a_refused_load(rid)
            || kb.is_directional_equation(rid)
        {
            continue;
        }
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        // 077 S3b step 2 — the parameter reads a `check` at the sort's parameter takes, one per
        // parameter, put before the body's goals ([`lower_parameter_check_goal`]).
        let mut param_reads = ParameterReads::default();
        for site in goal_sites(kb, rid) {
            match lower_concrete_member_goal(kb, &site) {
                Some(Ok(lowered)) => wraps.push((site, lowered)),
                Some(Err(refusal)) => refused.push(refusal),
                None => {
                    if let Some(lowered) = lower_parameter_check_goal(kb, rid, &site, &mut param_reads) {
                        wraps.push((site, lowered));
                    }
                }
            }
        }
        if !param_reads.reads.is_empty() {
            kb.prepend_generated_body_goals(rid, param_reads.reads);
        }
        if wraps.is_empty() {
            continue;
        }
        let body: Vec<Rc<NodeOccurrence>> = kb
            .rule_body_nodes(rid)
            .to_vec()
            .iter()
            .map(|goal| {
                map_proved_goals(kb, goal, &|_, n| {
                    wraps.iter().find(|(site, _)| Rc::ptr_eq(site, n)).map(|(_, w)| Rc::clone(w))
                })
            })
            .collect();
        kb.set_rule_body_nodes(rid, body);
    }
    refused
}

/// The parameter reads [`lower_parameter_check_goal`] gives one clause: each parameter's
/// canonical variable with the frame slot its read's dictionary is bound to, and the reads.
#[derive(Default)]
struct ParameterReads {
    at: Vec<(crate::kb::term::VarId, u32)>,
    reads: Vec<Rc<NodeOccurrence>>,
}

/// 077 S3b step 2 (proposal 077 §9, row 2) — `SortDomain[T = T].check(?x)` in a rule of `sort
/// Wrap[T]`, `T` the clause's own sort's parameter: read through the dictionary the citation
/// passes at `T`, as a typed column at `T` reads its own. `Wrap[T = Bool].isT(true)` over `rule
/// isT(?x) :- SortDomain[T = T].check(?x)` holds.
///
/// The clause takes `T`'s canonical variable into its frame where no typed head put it there
/// ([`sort_param_slots`] reads it then), and the PARAMETER READ a typed column's bound takes
/// ([`domain_param_read`]): a citation routes it at the type its bracket, or its arguments, fix
/// `T` to (`citation_requirement_routes`). The goal becomes `apply_check(?d, ?x)`, `?d` the read's
/// `out`. Unrouted — nothing at the citation fixes `T` — the check holds of a bound value at some
/// type and waits on an unbound one, as a condition's type nothing pinned does (077 S3.5e,
/// question 8 (a)); an operation's body passes an absence there, refused where it is read.
///
/// `None` for any other goal: a bracket at another sort's parameter, or at a type with a variable,
/// is the routing's to refuse (`refuse_unread_brackets`), and so is `fill` at the parameter, whose
/// spelling is the typed column (`rule el(?x: T)`).
fn lower_parameter_check_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
    reads: &mut ParameterReads,
) -> Option<Rc<NodeOccurrence>> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type: Some(recv),
    }) = site.as_expr()
    else {
        return None;
    };
    if pos_args.len() != 1 || !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    let check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK)?;
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    if kb.canonical_sym(*functor) != kb.canonical_sym(check)
        || recv.head(kb).functor_sym().map(|s| kb.canonical_sort_sym(s)) != Some(kb.canonical_sort_sym(spec))
    {
        return None;
    }
    let ViewHead::Var(Var::Global(param_var)) = recv.named_field(kb, "T")?.to_value().head(kb) else {
        return None;
    };
    if !is_own_sort_parameter(kb, rid, param_var) {
        return None;
    }
    // A provision block's rule, and a `check` copied from one, is answered through the block's
    // dictionary, which its condition passes (`lower_block_condition_goals`): no citation passes
    // one here. Lowered, the read was routed by nothing and the check held at some type —
    // MEASURED (review of step 2): `SortDomain[T = Box[T = Int64]].check(box(v: true))` held
    // over `provides SortDomain[T = Box[T = T]] where rule fill(?x) :- ?x <=> box(v: ?v),
    // SortDomain[T = T].check(?v)`. Left to the routing, which refuses it naming the condition.
    if kb.is_clause_of_a_block(rid) {
        return None;
    }
    let d = match reads.at.iter().find(|(v, _)| *v == param_var) {
        Some(&(_, d)) => d,
        None => {
            let p = match frame_slot_of(kb.rule_globals(rid), param_var) {
                Some(p) => p,
                None => {
                    // Prepended, so its index is the frame's old length.
                    let p = kb.rule_globals(rid).len() as u32;
                    let bounds = kb.rule_type_bounds(rid).to_vec();
                    kb.extend_rule_frame_with_bounds(rid, &[param_var], bounds);
                    p
                }
            };
            let pass = typed_head_domain_pass(kb);
            // It fails only where `SortDomain` has no carrier or the kernel no dictionary,
            // both declared wherever `SortDomain` resolves.
            let (d, read) = domain_param_read(kb, rid, spec, p, site, pass, site.owner)
                .expect("`SortDomain`'s parameter read is built wherever `SortDomain` resolves");
            reads.at.push((param_var, d));
            reads.reads.push(read);
            d
        }
    };
    let apply = kb.try_resolve_symbol(APPLY_CHECK_GOAL)?;
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    Some(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: apply,
            pos_args: vec![
                NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(d)), site.span, site.owner),
                Rc::clone(&pos_args[0]),
            ],
            named_args: Vec::new(),
            type_args: Vec::new(),
        },
        Rc::clone(site),
        pass,
        site.owner,
    ))
}

/// Whether `var` is the canonical variable of a parameter of the sort clause `rid` is written in.
pub(super) fn is_own_sort_parameter(kb: &mut KnowledgeBase, rid: RuleId, var: crate::kb::term::VarId) -> bool {
    kb.type_param_syms_of(kb.rule_domain(rid))
        .to_vec()
        .into_iter()
        .any(|p| type_param_global_var(kb, p) == Some(var))
}

/// A rule-member goal whose bracket names no variable, read by [`lower_concrete_member_goals`]:
/// the bracket's spec, which reaches the member's ([`spec_reaches`]), the member, and the bracket.
/// `None` for any other node.
pub(super) fn concrete_member_goal(
    kb: &mut KnowledgeBase,
    node: &NodeOccurrence,
) -> Option<(Symbol, Symbol, Value)> {
    let Some(Expr::Apply {
        functor,
        named_args,
        type_args,
        recv_type: Some(recv),
        ..
    }) = node.as_expr()
    else {
        return None;
    };
    if !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    let owner = rule_member_spec(kb, *functor)?;
    let spec = kb.canonical_sort_sym(recv.head(kb).functor_sym()?);
    if !spec_reaches(kb, spec, owner) || !instance_is_concrete(kb, recv) {
        return None;
    }
    Some((spec, kb.canonical_sym(*functor), recv.clone()))
}

/// The goal `site` lowered ([`lower_concrete_member_goals`]), or its refusal; `None` for a goal
/// [`concrete_member_goal`] does not read.
pub(super) fn lower_concrete_member_goal(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
) -> Option<Result<Rc<NodeOccurrence>, (TypeError, Option<crate::span::SourceId>)>> {
    let (spec, member, bracket) = concrete_member_goal(kb, site)?;
    let Some(Expr::Apply { pos_args, .. }) = site.as_expr() else {
        unreachable!("a member goal is an application");
    };
    let refuse = |kb: &KnowledgeBase, why: String| {
        let spec_name = kb.local_name_of(spec).to_string();
        Err((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::Rule {
                    name: member,
                    field: RuleField::Body,
                },
                expected: format!(
                    "a `{spec_name}` the provisions build at the goal's bracket, `{}`",
                    type_display_name_value(kb, &bracket),
                ),
                actual: why,
            },
            Some(site.span.source),
        ))
    };
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    let (apply, spec_member) = match member_weave(kb, spec, member, pass) {
        Ok(Weave::Member { apply, spec_member, .. }) => (apply, spec_member),
        Ok(_) => unreachable!("a member is woven as one"),
        Err(why) => return Some(refuse(kb, why)),
    };
    // The provider is the bracket's type's: the spec's type variable, bound there.
    let carrier = sort_carrier(kb, spec)
        .type_vars
        .first()
        .and_then(|tv| bracket.named_field(kb, kb.local_name_of(*tv)).map(|t| t.to_value()));
    let Some(at) = carrier else {
        return Some(refuse(kb, "the bracket binds no type the spec is provided at".to_string()));
    };
    let dictionary = match fetch_at_goal(kb, &bracket, &at) {
        Ok(dict) => dict,
        Err(why) => return Some(refuse(kb, why)),
    };
    let leaf = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
    let mut operands = vec![leaf(Expr::Spliced(dictionary))];
    if let Some((spec, member)) = spec_member {
        operands.push(leaf(Expr::Ref(spec)));
        operands.push(leaf(Expr::Ref(member)));
    }
    operands.extend(pos_args.iter().cloned());
    Some(Ok(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: apply,
            pos_args: operands,
            named_args: Vec::new(),
            type_args: Vec::new(),
        },
        Rc::clone(site),
        pass,
        site.owner,
    )))
}
