//! Proposal 077 S2b–S2c (WI-20261127-V69PS) — A CONDITIONAL BLOCK'S MEMBER GOALS, READ THROUGH ITS
//! OWN DICTIONARY; and a spec's rule member read through a requirement's (S2c).
//!
//! ```text
//! sort Box[T]
//!   entity nobox
//!   entity box(v: T)
//!   provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = T] where
//!     rule fill(nobox) :- true
//!     rule fill(box(v: ?v)) :- SortDomainFill[T = T].fill(?v)
//!   end
//! end
//! ```
//!
//! The goal `SortDomainFill[T = T].fill(?v)` fills `?v` from the domain of `T` — the provision's
//! condition, whose dictionary is a slot of the one the block's `fill` is handed. The clause reads
//! its own `SortDomainFill` dictionary once, witnessed by the value its head matched, and a goal at
//! condition `k` becomes `apply_domain(__domain_sub(?self, sub_offset + k), ?v)`. The resolver
//! hands the dictionary to the clause's `SortDomainFill` read (`resolve`'s `routed_member_goal`), and
//! `apply_domain` evaluates the slot.
//!
//! THE BLOCK THE LOAD MAKES FOR A SORT THAT WRITES NO `SortDomainFill` IS READ HERE TOO (077 S4 step
//! 5): `kb::fill_derive`'s `emit_fill_clauses` writes each clause as the block above does, and
//! this pass and [`lower_concrete_member_goals`] read it. Until that step the load wrote the
//! second form itself, with a builder of its own.
//!
//! A goal at a type that HOLDS such a parameter — `SortDomainFill[T = MPair[E = E]].fill(?i)` under
//! the condition `SortDomainFill[T = E]` — is read the same way (077 S4 step 5, decided with the user
//! 2026-12-24: a `SortDomain` goal may be written at any type whose type variables the clause has
//! the `SortDomain` of). Its provider is put together in the clause, from the provider of each
//! part: a parameter's is the slot its condition holds, and a part with no variable is built
//! here, at load ([`provider_over_conditions`]). It is the goal the load writes for a field of
//! that type in a sort that writes no domain.
//!
//! AFTER `type_rule_bodies`, as the typed-head pass is: the typer reads the goal the author
//! wrote, and the goals written here do not feed the inference. BEFORE the goal routing, whose
//! bracket check refuses a spec's rule goal no clause answers (`refuse_unread_brackets`): a goal
//! this pass lowers is no longer one, and a goal it leaves — a bracket at a concrete type, or at
//! a type with a variable the provision takes no condition at — is refused there, by name.

use super::*;
use crate::kb::{Decl, MemberRead};
use crate::kb::fill_derive::DomainMember;

/// The pass that stamps the goals [`lower_block_condition_goals`] writes.
const BLOCK_CONDITION_PASS: &str = "anthill.kb.passes.block_condition_goals";

/// The columns of `SortDomain`'s `check(?x, ?rest, ?open)` (proposal 077.1).
pub(super) const CHECK_COLUMNS: usize = 3;

/// The symbols a lowered clause is spelled with — `None` in a KB that never loaded them, where
/// no block has conditions to read.
struct BlockSyms {
    /// `SortDomainFill.fill` and `SortDomainFill`, canonical: the member and spec `apply_domain`
    /// reads (proposal 077.1).
    fill_member: Option<Symbol>,
    fill_spec: Option<Symbol>,
    /// `SortDomain`, canonical, and its `check`, with the kernel goal that dispatches it.
    check: Option<(Symbol, Symbol)>,
    sort_domain: Option<Symbol>,
    apply_domain: Symbol,
    apply_member: Symbol,
    find_dictionary: Symbol,
    sub: Symbol,
    /// `__domain_fill`: the `SortDomainFill` evidence a `SortDomain` evidence holds.
    fill_of: Symbol,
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
            fill_spec: kb
                .try_resolve_symbol(SORT_DOMAIN_FILL_SPEC)
                .map(|s| kb.canonical_sort_sym(s)),
            check: kb
                .try_resolve_symbol(SORT_DOMAIN_CHECK)
                .map(|check| kb.canonical_sym(check))
                .zip(kb.try_resolve_symbol(APPLY_CHECK_OPEN_GOAL)),
            apply_domain: kb.try_resolve_symbol(APPLY_DOMAIN_GOAL)?,
            apply_member: kb.try_resolve_symbol(APPLY_MEMBER_GOAL)?,
            find_dictionary: find_dictionary_symbol(kb)?,
            sub: kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_SUB)?,
            fill_of: kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_FILL_OF)?,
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
    // 077 S4 step 5 — the `SortDomain` block the load makes for a sort that writes none stands on
    // no row (`domain_made_at_the_call`): its conditions are the domain's own, `SortDomain[T = P]`
    // for each parameter, where the domain's `fill` reads them.
    if domain_made_at_the_call(kb, provider, spec) {
        let member = crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
            .expect("a provision made at the call is of `SortDomainFill` or of `SortDomain`");
        let conditions = made_domain_conditions(kb, provider, member);
        let sub_offset = match conditions.is_empty() {
            true => 0,
            false => sort_domain_sub_offset(kb, provider, member),
        };
        return Ok((conditions, sub_offset));
    }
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
/// which only a block has, `fill_derive::WrittenDomain`), the one the load makes for a sort that
/// writes none (077 S4 step 5, `fill_derive`'s `emit_fill_clauses`) and every other spec's block,
/// by its filed members ([`KnowledgeBase::rule_members`]). In the providers' and specs' interning order,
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
    let check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK).map(|c| kb.canonical_sym(c));
    if let (Some(sort_domain), Some(fill_spec), Some(fill), Some(check)) =
        (syms.sort_domain, syms.fill_spec, syms.fill_member, check)
    {
        use crate::kb::fill_derive::DomainMember;
        // Every domain that rules answer, by its `fill` among the rule members (077 S4 step 6;
        // the table of domains listed them until then).
        let fill_key = kb.canonical_sym(fill);
        let domains: Vec<Symbol> = kb
            .rule_members
            .iter()
            .filter(|((_, spec, member), filed)| {
                // A block's, written or made: the sort's own `fill` reads no condition
                // (`WrittenIn::Sort`).
                *spec == fill_spec && *member == fill_key && filed.written_in.is_block()
            })
            .map(|((provider, _, _), _)| provider.sym())
            .collect();
        for sort in domains {
            // A sort that declares no type parameter has no condition.
            if kb.type_param_syms_of(sort).is_empty() {
                continue;
            }
            let rules = kb
                .domain_rules(sort)
                .expect("a sort whose `fill` is filed has rules");
            // Proposal 077.1 — TWO BLOCKS, each with a dictionary of its own spec: the
            // `SortDomainFill` block's `fill` rules, and the `SortDomain` block's `check` —
            // written, or made from `fill` — with the cases it stands in front of (077 S3b). A
            // case's call of `check` is its recursion, and its condition's `check` reads a slot.
            let conditional = |kb: &mut KnowledgeBase, member: DomainMember| {
                crate::kb::fill_derive::domain_layout(kb, sort, member)
                    .is_some_and(|layout| !layout.conditions.is_empty())
            };
            if conditional(kb, DomainMember::Fill) {
                add(sort, fill_spec, rules.fill, fill);
            }
            // A sort that provides no `SortDomain` has the first alone.
            // The `check` of a sort with type parameters reads its dictionary where it calls
            // itself, a condition or none: the goal gives the task of a part with no value, which
            // holds the part's `SortDomain` (proposal 077.1).
            if let Some(of_check) = rules.check {
                add(sort, sort_domain, of_check.check, check);
                add(sort, sort_domain, of_check.cases, check);
            }
        }
    }
    // A block's members: the provider's own rule, which a `provides` line takes, reads no
    // condition (`WrittenIn::Sort`).
    // A domain's relations are filed there too (077 S4 step 5), and were added above with the
    // member each answers: the cases of a `check` are filed under a name of their own.
    for (&(provider, spec, member), filed) in &kb.rule_members {
        let of_a_domain = Some(spec) == syms.sort_domain || Some(spec) == syms.fill_spec;
        if filed.written_in == crate::kb::WrittenIn::Block && !of_a_domain {
            add(provider.sym(), spec, filed.relation, member);
        }
    }
    groups.sort_by_key(|((provider, spec), _)| (provider.to_bits(), spec.to_bits()));
    let mut blocks = Vec::new();
    for ((provider, spec), relations) in groups {
        let Ok((conditions, sub_offset)) = block_layout(kb, provider, spec) else {
            continue;
        };
        let mut conditions: Vec<BlockCondition> = conditions.iter().map(|c| block_condition(kb, c)).collect();
        let of_a_domain = Some(spec) == syms.sort_domain || Some(spec) == syms.fill_spec;
        let sub_offset = match of_a_domain {
            true => sub_offset,
            false => {
                let (held, at) = sort_level_conditions(kb, provider, spec);
                let asks = |c: &BlockCondition| c.spec.is_some() && (c.spec == syms.sort_domain || c.spec == syms.fill_spec);
                match held.iter().any(asks) {
                    true => {
                        conditions.splice(0..0, held);
                        at
                    }
                    false => sub_offset,
                }
            }
        };
        if conditions.is_empty() && Some(spec) != syms.sort_domain {
            continue;
        }
        blocks.push(Block {
            spec,
            relations,
            conditions,
            sub_offset,
        });
    }
    blocks
}

/// 077 S4 step 5 — the goal `SortDomainFill[T = at].fill(value)`, as a rule of a `where` block writes
/// it: what the load writes for a field of a constructor where it makes a sort's domain
/// (`fill_derive`'s `emit_fill_clauses`). Read afterwards by the passes that read a written
/// block's ([`lower_block_condition_goals`], [`lower_concrete_member_goals`]). `None` in a KB
/// that does not declare `SortDomain`.
pub(crate) fn written_fill_goal(
    kb: &mut KnowledgeBase,
    at: TermId,
    value: Rc<NodeOccurrence>,
    span: crate::span::SourceSpan,
) -> Option<Rc<NodeOccurrence>> {
    // Proposal 077.1 — `fill` is `SortDomainFill`'s rule.
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_FILL_SPEC)?;
    let fill = kb.try_resolve_symbol(SORT_DOMAIN_FILL)?;
    let carrier_key = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec))?;
    let bracket = kb.alloc(Term::Fn {
        functor: spec,
        pos_args: SmallVec::new(),
        named_args: SmallVec::from_slice(&[(carrier_key, at)]),
    });
    Some(NodeOccurrence::new_expr(
        Expr::Apply {
            recv_type: Some(Value::term(bracket)),
            functor: fill,
            pos_args: vec![value],
            named_args: Vec::new(),
            type_args: Vec::new(),
        },
        span,
        None,
    ))
}

/// The goal `SortDomain[T = at].check(args…)`, as a rule of a `where` block writes it: what the
/// load writes for a block's call of its own `check`, where its sort has no type parameter
/// (`fill_derive`). `None` in a KB that does not declare `SortDomain`.
pub(crate) fn written_check_goal(
    kb: &mut KnowledgeBase,
    at: TermId,
    args: Vec<Rc<NodeOccurrence>>,
    replaced: &Rc<NodeOccurrence>,
) -> Option<Rc<NodeOccurrence>> {
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    let check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK)?;
    let carrier_key = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec))?;
    let bracket = kb.alloc(Term::Fn {
        functor: spec,
        pos_args: SmallVec::new(),
        named_args: SmallVec::from_slice(&[(carrier_key, at)]),
    });
    Some(replaced.rebuilt_expr(Expr::Apply {
        recv_type: Some(Value::term(bracket)),
        functor: check,
        pos_args: args,
        named_args: Vec::new(),
        type_args: Vec::new(),
    }))
}

/// The requirements that `provider` writes on the sort, which are conditions of each provision of it
/// (kernel-language §8.7), and where they start among the subs of its dictionary of `spec`, which is
/// no spec of a domain: after the spec's own chain, and before the provision's conditions
/// ([`sort_domain_conditions`] says so of a read).
fn sort_level_conditions(kb: &mut KnowledgeBase, provider: Symbol, spec: Symbol) -> (Vec<BlockCondition>, usize) {
    let at = direct_requires_chain_rc(kb, kb.canonical_sort_sym(spec)).len();
    let held = provider_dict_entries(kb, provider, None).entries;
    let conditions = held
        .iter()
        .map(|entry| {
            let named = entry.binder.is_some();
            let var = sole_binding(kb, &entry.spec).map(|ty| type_params_as_vars(kb, &ty));
            let bindings = match (named, var.as_ref().map(|ty| ty.head(kb))) {
                (false, Some(ViewHead::Var(v))) => {
                    let keys = unwrap_spec_view_value(kb, &entry.spec).map(|(_, bindings)| bindings).unwrap_or_default();
                    keys.first().map(|(key, _)| vec![(kb.local_name_of(*key).to_string(), v)])
                }
                _ => None,
            };
            BlockCondition { spec: Some(kb.canonical_sort_sym(entry.required_sort)), bindings }
        })
        .collect();
    (conditions, at)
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
    /// `fill` at a `SortDomainFill` condition by `apply_domain`, `check` at a `SortDomain` one by
    /// `apply_check`. `fill_of`: the goal is `SortDomainFill[T = P].fill(x)` and condition `k` is
    /// `SortDomain[T = P]`, which holds `P`'s `SortDomainFill` (`SortDomain requires
    /// SortDomainFill`, proposal 077.1) — read as `__domain_fill` of the slot.
    Condition { k: usize, spec: Symbol, member: Symbol, dispatch: Dispatch, fill_of: bool },
    /// A call of the block's own member relation (`pick(?l)` in `pick`'s own clause, its
    /// recursion): read through the dictionary the clause was handed, as a derived clause
    /// recurses (`fill_derive`'s `SelfDict`) — at the block's own type.
    Own { member: Symbol, dispatch: Dispatch },
    /// `SortDomainFill[T = X].fill(x)` or `SortDomain[T = X].check(x)`, `X` a type that holds a
    /// parameter a condition of the block is at (`MPair[E = E]` under `:- SortDomain[T = E]`):
    /// read through the provider of `X`, put together in the clause
    /// ([`provider_over_conditions`]). `dispatch` is `Fill` or `Check`.
    Over { at: TermId, dispatch: Dispatch },
}

/// Which kernel goal a lowered member goal is dispatched by: `SortDomainFill`'s `fill` and
/// `SortDomain`'s `check` have their own (`apply_domain` and `apply_check`, 077 S3b), each
/// reading a dictionary of its own spec; any other spec's member is `apply_member`'s.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dispatch {
    Fill,
    /// `rule` of `SortDomain`, its `check`, by the kernel's `goal`.
    Test { rule: Symbol, goal: Symbol },
    Member,
}

impl Dispatch {
    fn of(syms: &BlockSyms, spec: Symbol, member: Symbol, arity: usize) -> Self {
        if arity == 1 && syms.fill_spec == Some(spec) && syms.fill_member == Some(member) {
            Dispatch::Fill
        } else if let (true, Some((rule, goal))) = (
            syms.sort_domain == Some(spec) && arity == CHECK_COLUMNS,
            syms.check.filter(|(rule, _)| *rule == member),
        ) {
            Dispatch::Test { rule, goal }
        } else {
            Dispatch::Member
        }
    }

    /// The spec a `Fill` or `Check` goal's dictionary is of; `None` for a `Member`.
    fn domain_member(self) -> Option<crate::kb::fill_derive::DomainMember> {
        match self {
            Dispatch::Fill => Some(crate::kb::fill_derive::DomainMember::Fill),
            Dispatch::Test { .. } => Some(crate::kb::fill_derive::DomainMember::Check),
            Dispatch::Member => None,
        }
    }
}

/// What `node` is read as in a clause of `block` ([`Lowered`]), or `None` for any other node.
fn lowered_goal(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    block: &Block,
    syms: &BlockSyms,
    frame: &[VarId],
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
    let member = kb.canonical_sym(*functor);
    let dispatch = Dispatch::of(syms, head, member, pos_args.len());
    let condition_at = |kb: &KnowledgeBase, of: Symbol| {
        block.conditions.iter().position(|c| {
            c.spec == Some(of)
                && c.bindings.as_ref().is_some_and(|bindings| {
                    bindings.len() == named_arity
                        && bindings
                            .iter()
                            .all(|(key, var)| recv.named_field(kb, key).is_some_and(|arg| names_parameter(&arg.head(kb), *var, frame)))
                })
        })
    };
    if !spec_reaches(kb, head, owner) {
        return None;
    }
    if let Some(k) = condition_at(kb, head) {
        return Some(Lowered::Condition {
            k,
            spec: head,
            member,
            dispatch,
            fill_of: false,
        });
    }
    // Proposal 077.1 — `fill` at a parameter the block's condition asks `SortDomain` of: the
    // `SortDomainFill` that condition's dictionary holds.
    if dispatch == Dispatch::Fill {
        if let Some(k) = syms.sort_domain.and_then(|sort_domain| condition_at(kb, sort_domain)) {
            return Some(Lowered::Condition {
                k,
                spec: head,
                member,
                dispatch,
                fill_of: true,
            });
        }
    }
    // 077 S4 step 5 — `fill` or `check` at a type that holds a parameter: read where the
    // provider of that type is put together from the block's conditions, and left to the
    // routing's bracket check where a part of it has none.
    let want = dispatch.domain_member()?;
    let carrier = *sort_carrier(kb, head).type_vars.first()?;
    let at = recv.named_field(kb, kb.local_name_of(carrier))?.to_value();
    let at = crate::kb::node_occurrence::value_to_term(kb, &at).ok()?;
    if !term_mentions_var(kb, at) {
        return None;
    }
    // Built once with each parameter standing for its own provider: `Some` says the real one,
    // over the clause's dictionary, builds ([`lower_node`]).
    provider_over_conditions(kb, block, syms, frame, want, at, &mut |kb, _, v| kb.alloc(Term::Var(v)))?;
    Some(Lowered::Over { at, dispatch })
}

/// Does a bracket's argument, by its head, name the provider's parameter `var`: the parameter's
/// canonical variable itself, or the slot of the clause's `frame` that holds it — a clause whose
/// typed column names the parameter (`?x: Box[T]`) holds it at a slot of its frame
/// (`sort_param_slots`), and its bracket names the slot.
fn names_parameter(arg: &ViewHead, var: Var, frame: &[VarId]) -> bool {
    match *arg {
        ViewHead::Var(v) if v == var => true,
        ViewHead::Var(Var::DeBruijn(q)) => matches!(var, Var::Global(g) if frame_slot_of(frame, g) == Some(q)),
        _ => false,
    }
}

/// 077 S4 step 5 — the `SortDomain` provider of the type `at`, put together in a clause of `block`
/// as a citation's at a concrete type is built ([`domain_dictionary_over`]): its head's chain
/// slots, then the provider of each argument its domain reads. The provider of a PARAMETER of the
/// block's provider is what `slot` gives for the block's `SortDomain` condition at it — its index
/// among the conditions, and the variable as the type writes it; the provider of a part with no
/// variable is built here, at load ([`ground_part_dictionary`]).
///
/// `None` where the clause has no provider for a part: a variable no `SortDomain` condition of the
/// block is at — a parameter the provision takes no condition at, or a variable of the clause's
/// own (`List[T = ?t]`) — or a part no domain is built for. The goal is then the routing's to
/// refuse (`refuse_unread_brackets`).
///
/// Proposal 077.1 — the provider of `want`'s spec: `SortDomainFill`'s for a `fill` goal,
/// `SortDomain`'s for a `check` one. A parameter's part is the block's condition of the spec the
/// part is asked as; where `SortDomainFill` is asked and the block's condition at the parameter
/// is `SortDomain`, the `SortDomainFill` that condition's dictionary holds.
fn provider_over_conditions(
    kb: &mut KnowledgeBase,
    block: &Block,
    syms: &BlockSyms,
    frame: &[VarId],
    want: crate::kb::fill_derive::DomainMember,
    at: TermId,
    slot: &mut dyn FnMut(&mut KnowledgeBase, usize, Var) -> TermId,
) -> Option<TermId> {
    use crate::kb::fill_derive::DomainMember;
    let projection = ProjectionSyms::resolve(kb)?;
    let condition_at = |spec: Option<Symbol>, v: Var| {
        block.conditions.iter().position(|c| {
            c.spec.is_some()
                && c.spec == spec
                && matches!(c.bindings.as_deref(), Some([(_, var)]) if names_parameter(&ViewHead::Var(v), *var, frame))
        })
    };
    domain_dictionary_at(
        kb,
        &projection,
        want,
        at,
        &mut |kb, v, asked| {
            let own = match asked {
                DomainMember::Fill => syms.fill_spec,
                DomainMember::Check => syms.sort_domain,
            };
            if let Some(k) = condition_at(own, v) {
                return Some(slot(kb, k, v));
            }
            if asked != DomainMember::Fill {
                return None;
            }
            let k = condition_at(syms.sort_domain, v)?;
            let held = slot(kb, k, v);
            domain_evidence_as(kb, held, DomainMember::Check, DomainMember::Fill)
        },
        &mut |kb, ty, asked| {
            let spec = asked.spec(kb)?;
            ground_part_dictionary(kb, &projection, spec, ty)
        },
    )
}

/// The first node under `nodes`, at any depth, a clause of `block` reads through its dictionary.
fn first_lowered(
    kb: &mut KnowledgeBase,
    nodes: &[Rc<NodeOccurrence>],
    block: &Block,
    syms: &BlockSyms,
    frame: &[VarId],
) -> Option<Rc<NodeOccurrence>> {
    let mut stack: Vec<Rc<NodeOccurrence>> = nodes.iter().rev().cloned().collect();
    while let Some(node) = stack.pop() {
        if lowered_goal(kb, &node, block, syms, frame).is_some() {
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
    /// The clause's frame as its body was stored: what a bracket's slot is read against.
    frame: &'a [VarId],
    pass: crate::kb::occurrence::PassId,
    self_index: u32,
}

/// `node` with every goal under it a clause of `block` reads through its dictionary rewritten
/// so ([`Lowered`]), at any depth — a goal under `not` or a disjunction runs where the clause's
/// read has bound the dictionary.
fn lower_node(kb: &mut KnowledgeBase, node: &Rc<NodeOccurrence>, cx: &LowerCx) -> Rc<NodeOccurrence> {
    let Some(expr) = node.as_expr() else {
        return Rc::clone(node);
    };
    if let Some(lowered) = lowered_goal(kb, node, cx.block, cx.syms, cx.frame) {
        let Expr::Apply { pos_args, .. } = expr else {
            unreachable!("a lowered goal is an application");
        };
        let at = |e: Expr| NodeOccurrence::new_expr(e, node.span, node.owner);
        let synthesized = |e: Expr| NodeOccurrence::synthesized_expr(e, Rc::clone(node), cx.pass, node.owner);
        let own = || at(Expr::Var(Var::DeBruijn(cx.self_index)));
        let (dictionary, spec, member, dispatch) = match lowered {
            Lowered::Over { at: ty, dispatch } => {
                // Each parameter's provider is the slot of the clause's dictionary its condition
                // holds, `__domain_sub(?self, sub_offset + k)`: a term, as the provider it is a
                // part of is, opened with the clause.
                let want = dispatch.domain_member().expect("an `Over` goal is `fill` or `check`");
                let provider = provider_over_conditions(kb, cx.block, cx.syms, cx.frame, want, ty, &mut |kb, k, _| {
                    let own = kb.alloc(Term::Var(Var::DeBruijn(cx.self_index)));
                    let index = kb.alloc(Term::Const(Literal::Int((cx.block.sub_offset + k) as i64)));
                    kb.alloc(Term::Fn {
                        functor: cx.syms.sub,
                        pos_args: SmallVec::from_slice(&[own, index]),
                        named_args: SmallVec::new(),
                    })
                })
                .expect("the provider built with a stand-in for each parameter when the goal was read");
                let (spec, member) = match dispatch {
                    Dispatch::Test { rule, .. } => (cx.syms.sort_domain, Some(rule)),
                    _ => (cx.syms.fill_spec, cx.syms.fill_member),
                };
                let spec = spec.expect("an `Over` goal is of a spec of a domain");
                let member = member.expect("an `Over` goal is `fill` or `check`");
                (at(Expr::Spliced(Value::term(provider))), spec, member, dispatch)
            }
            Lowered::Condition { k, spec, member, dispatch, fill_of } => {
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
                // The `SortDomainFill` that a `SortDomain` condition's dictionary holds.
                let slot = match fill_of {
                    false => slot,
                    true => synthesized(Expr::Apply {
                        recv_type: None,
                        functor: cx.syms.fill_of,
                        pos_args: vec![slot],
                        named_args: Vec::new(),
                        type_args: Vec::new(),
                    }),
                };
                (slot, spec, member, dispatch)
            }
            Lowered::Own { member, dispatch } => (own(), cx.block.spec, member, dispatch),
        };
        let args: Vec<Rc<NodeOccurrence>> = pos_args.iter().map(|a| lower_node(kb, a, cx)).collect();
        let (functor, operands) = match dispatch {
            Dispatch::Fill => (cx.syms.apply_domain, vec![dictionary, Rc::clone(&args[0])]),
            Dispatch::Test { goal, .. } => {
                let mut operands = vec![dictionary];
                operands.extend(args);
                (goal, operands)
            }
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

/// Does clause `rid` of a `check` read its own dictionary ([`lower_clause`]):
/// `find_dictionary(SortDomain, SortDomain, …)`?
pub(crate) fn reads_its_own_dictionary(kb: &KnowledgeBase, rid: RuleId) -> bool {
    let (Some(fd), Some(spec)) = (find_dictionary_symbol(kb), kb.try_resolve_symbol(SORT_DOMAIN_SPEC)) else {
        return false;
    };
    let spec = kb.canonical_sort_sym(spec);
    kb.rule_body_nodes(rid).iter().any(|goal| {
        let Some(Expr::Apply { functor, pos_args, .. }) = goal.as_expr() else { return false };
        *functor == fd
            && pos_args.len() >= 2
            && pos_args[..2].iter().all(|a| matches!(a.as_expr(), Some(Expr::Ref(s)) if kb.canonical_sort_sym(*s) == spec))
    })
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
    let frame: Vec<VarId> = kb.rule_globals(rid).to_vec();
    let Some(anchor) = first_lowered(kb, &body, block, syms, &frame) else {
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
    // The clause's own dictionary: a new clause variable.
    let self_name = kb.intern("self");
    let self_var = kb.fresh_var(self_name);
    let self_index = kb.prepend_rule_frame_var(rid, self_var);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let read = NodeOccurrence::synthesized_call(
        syms.find_dictionary,
        vec![
            node(Expr::Ref(block.spec)),
            node(Expr::Ref(block.spec)),
            witness,
        ],
        vec![(syms.out_label, node(Expr::Var(Var::DeBruijn(self_index))))],
        Rc::clone(&anchor),
        pass,
        owner,
    );
    let cx = LowerCx {
        block,
        syms,
        frame: &frame,
        pass,
        self_index,
    };
    let mut lowered: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(body.len() + 1);
    lowered.push(read);
    lowered.extend(body.iter().map(|n| lower_node(kb, n, &cx)));
    kb.set_rule_body_nodes(rid, lowered);
}

/// Proposal 077 S3b (WI-20261127-V69PS; decided with the user 2026-12-19, "A written condition"
/// and "Refuse at load"; kernel-language §8.7) — WHAT EACH REQUIREMENT READ OF A PROVIDER'S
/// RULE MEMBER IS HANDED AT A CALL THROUGH THE SPEC ([`KnowledgeBase::member_reads`]), decided
/// here; and the reads no such call can fill, refused.
///
/// ```text
/// sort Box[T]
///   entity nobox
///   entity box(v: T)
///   rule pick(?x: Box[T]) :- ?x <=> nobox
///   provides Pick[T = Box[T = T]] :- SortDomain[T = T]
/// end
/// ```
///
/// A call through the spec — `Pick[Box[Letter]].pick(?x)`, or a goal at a requirement of `Pick`
/// — hands the member the provider's dictionary and nothing else (`apply_member`). The column
/// `?x: Box[T]` reads the `SortDomain` of `Box`'s `T`, which a call by name fills from its
/// bracket (`Box[T = Letter].pick(?x)`). Through the spec it is the provision's condition
/// `SortDomain[T = T]`: the provider's dictionary's sub at that condition's slot. Without this,
/// `q(?x) :- Pick[Box[Letter]].pick(?x)` answered `nobox` conditionally, the column's type open
/// at run time ("no citation passed it"). The same holds for the clause's implicit read of a
/// type its goals need (kernel-language §5.3, [`domain_type_read_type`]): `rule pick(?x) :-
/// Wrap[T = T].el(?y), ?x <=> box(v: ?y)` takes `T`'s with no line written, and is handed the
/// condition at `T`. A type built of the parameters whose domain is not built from theirs (a
/// whole-type test, `Marker[T = T]`) is read whole, and is handed a condition written at that
/// type, `SortDomain[T = Marker[T = T]]`. A sort-level `requires SortDomain[T = T]` of the
/// provider conditions every provision (§8.7), and is read as such a condition. Refused, at the
/// member's clause:
///
/// - a read at a type over the provider's sort's parameters, on a provision that states no
///   `SortDomain` condition at that type: the line to write is `:- SortDomain[T = T]`;
/// - a read at a type with a type variable of the member's own, not a parameter of the
///   provider's sort — a column's type written (`rule pick[U](?x: Box[T = U])`), or worked out
///   from the body (`rule pick(?x) :- ?x <=> nobox` is `Box[T = ?]`). A call through the spec
///   fixes the provider's parameters and no other type, so nothing hands that variable a domain;
///   a call by name, whose bracket fixes `Box`'s `T` alone, leaves it open too.
///
/// Every other read is handed what it was before: a block's read of the spec itself, the
/// provider's dictionary; any other read, nothing. Every member at every load, so a clause a
/// later load adds to a sort's own rule is laid out with the rest; a clause a sealed load typed,
/// or a refused load asserted, is not refused again. AFTER the routing, the last pass that adds a
/// read to a clause.
///
/// A DOMAIN'S RELATIONS ARE RULE MEMBERS TOO (077 S4 step 5, `KnowledgeBase::file_domain_members`):
/// a sort's `fill`, the waiting clause of its `check`, and the cases that clause stands in front
/// of, filed under a name of their own and said to be `check`. So a `SortDomain` block
/// whose rule calls a typed rule of its sort is handed the condition's part at that rule's
/// column, as the block of any other spec is (`docs/design/077-s4-plan.md` §10.3), and one that
/// writes no condition is refused here, naming the line to write, where it loaded and answered
/// nothing. ONE FAULT, ONE REFUSAL: a case copied from a `fill` clause
/// (`fill_derive::derive_written_check`) reads what that clause reads, and the waiting clause
/// reads nothing but what its cases read, so neither is refused — the clause the program wrote
/// is.
pub(super) fn route_member_reads(kb: &mut KnowledgeBase) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    let Some(fd) = find_dictionary_symbol(kb) else {
        return refused;
    };
    let sort_domain = kb
        .try_resolve_symbol(SORT_DOMAIN_SPEC)
        .map(|s| kb.canonical_sort_sym(s));
    // `SortDomain`'s `check`, as a member's key holds it; `SortDomainFill`'s `fill` is filed
    // under its own spec (proposal 077.1).
    let check_key = kb.sort_domain_member_syms().map(|syms| kb.canonical_sym(syms.check));
    let mut members: Vec<((Decl, Symbol, Symbol), crate::kb::RuleMember)> =
        kb.rule_members.iter().map(|(key, filed)| (*key, *filed)).collect();
    members.sort_by_key(|((provider, spec, member), _)| (provider.sym().to_bits(), spec.to_bits(), member.to_bits()));
    for (key, filed) in members {
        let (provider, spec, member) = (key.0.sym(), key.1, key.2);
        let block = filed.written_in.is_block();
        // A relation filed under `SortDomain`: the waiting clause of `check`, or its cases.
        let of_check = check_key.filter(|_| Some(spec) == sort_domain);
        // The waiting clause of a domain's `check`: refused through its cases.
        let waiting = of_check.is_some_and(|check| member == check);
        // The cases are filed under a name of their own (`KnowledgeBase::sort_domain_cases_key`),
        // and answer `check`.
        let member = of_check.unwrap_or(member);
        // The provision's `SortDomain` conditions, by the type each is at, laid out where a read
        // first asks for one.
        let mut conditions: Option<Result<DomainConditions, String>> = None;
        let mut reads: Vec<MemberRead> = Vec::new();
        let qn = kb.qualified_name_of(filed.relation).to_string();
        for rid in kb.rule_ids_by_qn(&qn) {
            let judged = !waiting
                && !rule_body_is_typed_once(kb, rid)
                && !kb.is_clause_of_a_refused_load(rid)
                && kb.written_check_copy_of(rid).is_none();
            let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
            let mut missed: Vec<(MemberSite, MemberMiss)> = Vec::new();
            for read in clause_requirement_reads(kb, fd, &body) {
                let (domain_read, want) = match domain_param_read_slot(kb, &read) {
                    Some(p) => (DomainRead::Column(p), domain_param_read_member(kb, &read)),
                    None => match domain_type_read_type(kb, &read) {
                        Some((of, at)) => (DomainRead::Goal(at), domain_read_member(kb, of)),
                        None => {
                            let of_the_spec = block && read_spec(kb, &read) == Some(spec);
                            reads.push(if of_the_spec { MemberRead::Spec } else { MemberRead::Unrouted });
                            continue;
                        }
                    },
                };
                let at = domain_read.at();
                let site = MemberSite {
                    provider,
                    spec,
                    member,
                    rid,
                    read: domain_read,
                    want,
                };
                let Some(at) = at_provider_params(kb, provider, rid, &at) else {
                    missed.push((site, MemberMiss::OwnVariable));
                    reads.push(MemberRead::Unrouted);
                    continue;
                };
                let slots = conditions.get_or_insert_with(|| sort_domain_conditions(kb, provider, spec, sort_domain));
                let miss = match slots {
                    // The condition of the read's own spec, or a `SortDomain` one, which holds the
                    // `SortDomainFill` (proposal 077.1).
                    Ok(slots) => {
                        let sub_of = |kb: &KnowledgeBase, of: DomainMember| {
                            slots
                                .iter()
                                .find(|(at_type, _, asks)| *asks == of && views_structurally_equal(kb, at_type, &at))
                                .map(|&(_, sub, _)| sub)
                        };
                        let handed = match sub_of(kb, want) {
                            Some(sub) => Some(MemberRead::Condition(sub)),
                            None => sub_of(kb, DomainMember::Check).map(MemberRead::ConditionFill),
                        };
                        match handed {
                            Some(handed) => {
                                reads.push(handed);
                                continue;
                            }
                            None => MemberMiss::NoCondition { at, why: None },
                        }
                    }
                    Err(why) => MemberMiss::NoCondition {
                        at,
                        why: Some(why.clone()),
                    },
                };
                missed.push((site, miss));
                reads.push(MemberRead::Unrouted);
            }
            if !judged {
                continue;
            }
            // A `SortDomain` condition gives the `SortDomainFill` too: one line to write, one refusal.
            let tested: Vec<Value> = missed
                .iter()
                .filter_map(|(site, miss)| match miss {
                    MemberMiss::NoCondition { at, .. } if site.want == DomainMember::Check => Some(at.clone()),
                    _ => None,
                })
                .collect();
            for (site, miss) in missed {
                let given = matches!(&miss, MemberMiss::NoCondition { at, .. }
                    if site.want == DomainMember::Fill && tested.iter().any(|t| views_structurally_equal(kb, t, at)));
                if !given {
                    refused.push(site.refusal(kb, miss));
                }
            }
        }
        kb.member_reads.insert(key, reads);
    }
    refused
}

/// The spec a requirement read reads: the head of its written instance, as
/// `requirement_read_specs` names it, canonical.
fn read_spec(kb: &KnowledgeBase, read: &Rc<NodeOccurrence>) -> Option<Symbol> {
    let Some(Expr::Apply { pos_args, .. }) = read.as_expr() else {
        return None;
    };
    let first = pos_args.first()?;
    sort_functor_of_view(kb, &Value::Node(Rc::clone(first))).map(|s| kb.canonical_sort_sym(s))
}

/// The parameter of `provider` that frame slot `p` of clause `rid` stands for, or `None` where it
/// stands for none — a type variable of the clause's own.
fn provider_param_at(kb: &KnowledgeBase, provider: Symbol, rid: RuleId, p: u32) -> Option<Symbol> {
    let globals = kb.rule_globals(rid);
    kb.type_param_syms_of(provider)
        .iter()
        .copied()
        .find(|&param| type_param_global_var(kb, param).and_then(|v| frame_slot_of(globals, v)) == Some(p))
}

/// `at`, a type in clause `rid`'s frame, with each slot at the canonical variable of the
/// parameter of `provider` it stands for, as a provision's condition names it
/// ([`sort_domain_conditions`]); `None` where a variable of it is no parameter of `provider` —
/// a type variable of the clause's own.
fn at_provider_params(kb: &mut KnowledgeBase, provider: Symbol, rid: RuleId, at: &Value) -> Option<Value> {
    let mut params = Vec::new();
    for v in type_vars_of(kb, at) {
        let Var::DeBruijn(p) = v else { return None };
        let var = type_param_global_var(kb, provider_param_at(kb, provider, rid, p)?)?;
        params.push((p, var));
    }
    // Read through the view: the implicit read's type is a stored term, a column's a variable.
    let placed = rewrite_type_leaves(kb, at, &|kb, leaf| match leaf.head(kb) {
        ViewHead::Var(Var::DeBruijn(p)) => params
            .iter()
            .find(|(q, _)| *q == p)
            .map(|(_, var)| Value::Var(Var::Global(*var))),
        _ => None,
    });
    Some(placed.unwrap_or_else(|| at.clone()))
}

/// The domain conditions of a provider's dictionary ([`sort_domain_conditions`]): the type each is
/// at, the sub it is at, and which of the two specs it asks.
type DomainConditions = Vec<(Value, usize, DomainMember)>;

/// The `SortDomain` and `SortDomainFill` requirements `provider`'s dictionary of `spec` holds: the type each is at,
/// each parameter of `provider` at its canonical variable ([`type_params_as_vars`]), and the sub
/// of the dictionary it is at. Those of the provider's sort-level `requires`, which condition
/// every provision (kernel-language §8.7), after the spec's own chain; then the provision's
/// conditions ([`block_layout`]). `Err` where the dictionary holds no condition slot, saying why,
/// and no sort-level `requires` of `SortDomain` is there to read either. For a provision of
/// `SortDomain` itself the sort-level ones are left out but a named requirement's: they are
/// among its conditions.
fn sort_domain_conditions(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
    sort_domain: Option<Symbol>,
) -> Result<DomainConditions, String> {
    if sort_domain.is_none() {
        return Ok(Vec::new());
    }
    let mut at = Vec::new();
    let spec_half = direct_requires_chain_rc(kb, kb.canonical_sort_sym(spec)).len();
    let sort_level = provider_dict_entries(kb, provider, None).entries;
    // A provider of `SortDomain` ITSELF is built from its type too, and then holds PADDING in the
    // sort-level slots but a named requirement's (`sort_domain_binder_slots`). A read is handed no
    // padding: at a parameter it is handed the provision's condition, which the load files for
    // the sort-level requirement too (`condition_domain_provisions_on_sort_level_requirements`).
    // Any other spec's provider is built by the dispatch alone, which fills every sort-level slot.
    let padded = crate::kb::fill_derive::DomainMember::of_spec(kb, spec).is_some();
    for (i, entry) in sort_level.iter().enumerate() {
        let Some(of) = DomainMember::of_spec(kb, entry.required_sort).filter(|_| !padded || entry.binder.is_some())
        else {
            continue;
        };
        if let Some(ty) = sole_binding(kb, &entry.spec) {
            at.push((type_params_as_vars(kb, &ty), spec_half + i, of));
        }
    }
    // Where the typer lays the dictionary out otherwise (alternatives), no slot is assumed. Said
    // of the provider, not of a block: a line's member has none.
    let (conditions, sub_offset) = block_layout(kb, provider, spec).map_err(|_| {
        format!(
            "`{}` provides `{}` in more than one clause, so its dictionary holds no condition",
            kb.local_name_of(provider),
            kb.local_name_of(spec)
        )
    })?;
    for (k, condition) in conditions.iter().enumerate() {
        let crate::kb::ProvisionCondition::Spec(c) = condition else {
            continue;
        };
        let Some(of) = spec_base_functor(kb, c).and_then(|s| DomainMember::of_spec(kb, s)) else {
            continue;
        };
        if let Some(ty) = sole_binding(kb, c) {
            at.push((type_params_as_vars(kb, &ty), sub_offset + k, of));
        }
    }
    Ok(at)
}

/// The type a `SortDomain` instance binds its carrier at: its one binding.
fn sole_binding(kb: &KnowledgeBase, instance: &Value) -> Option<Value> {
    match unwrap_spec_view_value(kb, instance)?.1.as_slice() {
        [(_, ty)] => Some(ty.clone()),
        _ => None,
    }
}

/// A rule member's `SortDomain` read at a type in its clause's frame ([`route_member_reads`]).
enum DomainRead {
    /// A typed column's parameter read ([`domain_param_read_slot`]), at the frame slot of the
    /// type variable it is at.
    Column(u32),
    /// The clause's implicit read of a type its goals need ([`domain_type_read_type`]).
    Goal(Value),
}

impl DomainRead {
    /// The type the read is at, in the clause's frame.
    fn at(&self) -> Value {
        match self {
            DomainRead::Column(p) => Value::Var(Var::DeBruijn(*p)),
            DomainRead::Goal(at) => at.clone(),
        }
    }
}

/// A `SortDomain` read in a rule member's clause, which a call through the spec fills from
/// nothing ([`route_member_reads`]).
struct MemberSite {
    provider: Symbol,
    spec: Symbol,
    member: Symbol,
    rid: RuleId,
    read: DomainRead,
    /// Which of the two specs the read is of (proposal 077.1).
    want: DomainMember,
}

/// Why a call through the spec would hand a member's `SortDomain` read nothing.
enum MemberMiss {
    /// A variable of the type is no parameter of the provider's sort.
    OwnVariable,
    /// The provision states no `SortDomain` condition at `at`, a type over the provider's
    /// parameters ([`at_provider_params`]); `why`, where its dictionary holds no condition slot
    /// at all.
    NoCondition { at: Value, why: Option<String> },
}

impl MemberSite {
    /// The refusal, located at the member's clause head, naming the line to write.
    fn refusal(&self, kb: &mut KnowledgeBase, miss: MemberMiss) -> (TypeError, Option<crate::span::SourceId>) {
        let provider = kb.local_name_of(self.provider).to_string();
        let spec = kb.local_name_of(self.spec).to_string();
        let member = kb.local_name_of(self.member).to_string();
        let column = match self.read {
            DomainRead::Column(p) => typed_column_at(kb, self.rid, p),
            DomainRead::Goal(_) => None,
        };
        let shown = match &column {
            Some(name) => format!("its column `?{}`", kb.local_name_of(*name)),
            None => "a typed column of it".to_string(),
        };
        let read_of = match self.want {
            DomainMember::Fill => "SortDomainFill",
            DomainMember::Check => "SortDomain",
        };
        let answers = format!("`{provider}`'s rule `{member}` answers `{spec}`'s `{member}`");
        let (expected, actual) = match (miss, &self.read) {
            (MemberMiss::OwnVariable, DomainRead::Column(_)) => {
                let params: Vec<&str> = kb
                    .type_param_syms_of(self.provider)
                    .iter()
                    .map(|p| kb.local_name_of(*p))
                    .collect();
                let example = match (&column, params.is_empty()) {
                    (Some(name), false) => format!(
                        ", as `?{}: {provider}[{}]`",
                        kb.local_name_of(*name),
                        params.join(", ")
                    ),
                    _ => String::new(),
                };
                (
                    format!(
                        "a column of `{member}` typed with no type variable but `{provider}`'s \
                         parameters, which a call through `{spec}` fixes"
                    ),
                    format!(
                        "{answers}, and the type of {shown} — written in its head, or worked out \
                         from its body where the head writes none — has a type variable of \
                         `{member}`'s own. A call through `{spec}` fixes `{provider}`'s parameters \
                         and no other type, so nothing hands that variable a `{read_of}`: write \
                         the column's type in the head with `{provider}`'s parameters{example}"
                    ),
                )
            }
            // No program measured reaches this arm: a type variable of the rule's own is
            // introduced only in a column's type, and the column is refused first.
            (MemberMiss::OwnVariable, DomainRead::Goal(_)) => (
                format!(
                    "a goal of `{member}` that needs a `{read_of}` at no type variable but \
                     `{provider}`'s parameters, which a call through `{spec}` fixes"
                ),
                format!(
                    "{answers}, and a goal of it needs the `{read_of}` at a type with a type \
                     variable of `{member}`'s own. A call through `{spec}` fixes `{provider}`'s \
                     parameters and no other type, so nothing hands that variable a `{read_of}`"
                ),
            ),
            (MemberMiss::NoCondition { at, why }, read) => {
                let at = type_display_at_sort_params(kb, &at);
                let why = why.map(|why| format!(" ({why})")).unwrap_or_default();
                let needs = match read {
                    DomainRead::Column(_) => format!("{shown} is typed at `{provider}`'s parameter `{at}`"),
                    DomainRead::Goal(_) => format!("a goal of it needs the `{read_of}` at `{at}`"),
                };
                (
                    format!(
                        "a condition `{read_of}[T = {at}]` on `{provider}`'s provision of \
                         `{spec}`, which a call through `{spec}` hands `{at}`'s `{read_of}` from"
                    ),
                    format!(
                        "{answers}, and {needs}. A call through `{spec}` hands it the `{read_of}` \
                         at `{at}` only from the provision's condition{why}: write \
                         `:- {read_of}[T = {at}]` on the provision"
                    ),
                )
            }
        };
        let span = kb.rule_head_span(self.rid);
        (
            TypeError::Other {
                site: TypeError::here(),
                span: span.map(|s| s.span),
                context: TypeErrorContext::rule(self.member, RuleField::Head),
                expected,
                actual,
            },
            span.map(|s| s.source),
        )
    }
}

/// The head variable of clause `rid` whose typed column names frame slot `p`, by name.
fn typed_column_at(kb: &KnowledgeBase, rid: RuleId, p: u32) -> Option<Symbol> {
    let (column, _) = kb
        .rule_type_bounds(rid)
        .iter()
        .find(|(_, bound)| kb.mentions_var(bound, &|v| v == Var::DeBruijn(p)))?;
    rule_head_var_slots(kb, rid)
        .into_iter()
        .find(|(_, _, d)| d == column)
        .map(|(_, name, _)| name)
}

/// Proposal 077 S2c — the pass that stamps a woven rule-member goal (`rule_requirements`'
/// `Weave::Member`).
pub(super) const RULE_MEMBER_WEAVE_PASS: &str = "anthill.kb.passes.rule_member_weave";

/// Proposal 077 S2c (WI-20261127-V69PS) — the spec whose RULE MEMBER `rule` is: a predicate
/// DECLARED in a SPEC — a sort that may be provided (one with no constructors, kernel-language
/// §5.1) and has a type parameter to be provided at — with no clause of its own: what only a
/// provider's relation answers (`SortDomainFill.fill`, `Pick.pick`). `None` for any other symbol. A
/// sort with no type parameter is no spec here: a relation it declares may take its rows from a
/// later load, as a namespace's does (proposal 061, guardians' `in_org`).
pub(crate) fn rule_member_spec(kb: &KnowledgeBase, rule: Symbol) -> Option<Symbol> {
    if kb.predicate_declarations_of(rule).is_empty() || !kb.rules_by_functor(rule).is_empty() {
        return None;
    }
    let owner = impl_parent_sort_of_op(kb, rule)?;
    (sort_may_be_provided(kb, owner) && sort_is_parametric(kb, owner)).then(|| kb.canonical_sort_sym(owner))
}

/// 077 S4 step 5 — does a clause of `relation` hold a goal of a spec's rule member that no typer
/// pass has read: one still written with its bracket (`SortDomainFill[T = Colour].fill(?c)`), which
/// [`lower_concrete_member_goals`] and [`lower_block_condition_goals`] replace? Asked by the
/// search of a domain's relation that no typer run has laid out (`resolve`'s
/// `lower_apply_domain`): such a goal is one of the spec's own rule, which has no clause, and
/// would fail where the clause the load made for the sort's constructor should answer.
pub(crate) fn holds_an_unread_member_goal(kb: &KnowledgeBase, relation: Symbol) -> bool {
    kb.rules_by_functor_iter(relation).any(|rid| {
        goal_sites(kb, rid).iter().any(|site| {
            matches!(
                site.as_expr(),
                Some(Expr::Apply { functor, recv_type: Some(_), .. }) if rule_member_spec(kb, *functor).is_some()
            )
        })
    })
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
/// `Pick.pick(?x)`, `SortDomainFill.fill(?x)`; and one whose bracket is the requirement itself,
/// `SortDomain[E].narrow(?v, ?x, ?open)` under `SortDomain[E]` (proposal 060 §3): of two
/// requirements of one spec, the bracket says which. A goal at any other bracket is left to the
/// routing's bracket check (`refuse_unread_brackets`).
pub(super) fn collect_covered_member_goals(
    kb: &KnowledgeBase,
    body_nodes: &[Rc<NodeOccurrence>],
    spec: Symbol,
    instance: TermId,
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
            recv_type,
            ..
        } = expr
        else {
            continue;
        };
        if !named_args.is_empty() || !type_args.is_empty() {
            continue;
        }
        if let Some(bracket) = recv_type {
            if !crate::kb::term_view::views_structurally_equal(kb, bracket, &Value::term(instance)) {
                continue;
            }
        }
        if rule_member_spec(kb, *functor).is_some_and(|owner| spec_reaches(kb, spec, owner)) {
            out.push((Rc::clone(&node), *functor));
        }
    }
    out
}

/// The rule member goals of `body_nodes` that no requirement of the clause reaches
/// ([`spec_reaches`]), `required` the specs of all of them.
pub(super) fn uncovered_member_goals(
    kb: &KnowledgeBase,
    body_nodes: &[Rc<NodeOccurrence>],
    required: &[Symbol],
) -> Vec<(Rc<NodeOccurrence>, Symbol)> {
    let mut out: Vec<(Rc<NodeOccurrence>, Symbol)> = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = body_nodes.to_vec();
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
        let Expr::Apply { functor, named_args, type_args, recv_type: None, .. } = expr else {
            continue;
        };
        let positional = named_args.is_empty() && type_args.is_empty();
        let covered = |owner| required.iter().any(|&spec| spec_reaches(kb, spec, owner));
        if positional && rule_member_spec(kb, *functor).is_some_and(|owner| !covered(owner)) {
            out.push((Rc::clone(&node), *functor));
        }
    }
    out
}

/// What a clause's requirements hold of a spec that none of them is at ([`held_member_part`]).
pub(super) enum HeldMember {
    None,
    /// One type parameter of the clause, by its slot, and the operand that names the part.
    Part(u32, Rc<NodeOccurrence>),
    /// Two requirements told apart by their names alone each hold it there: their names.
    Two(Symbol, Symbol),
    /// It is held at this many type parameters, and a goal of the spec's rule names none.
    Types(usize),
}

/// The requirements that clause `rid` writes, each as what a goal at `site` reads it through.
fn held_guards(kb: &KnowledgeBase, rid: RuleId, site: &Rc<NodeOccurrence>) -> Vec<HeldGuard> {
    kb.rule_provider_requirements(rid)
        .iter()
        .filter_map(|r| {
            let instance = Value::term(r.instance);
            let spec = sort_functor_of_view(kb, &instance)?;
            let out = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(r.dictionary)), site.span, site.owner);
            Some(HeldGuard { spec, carrier: r.carrier, instance, out, name: r.name })
        })
        .collect()
}

/// Does clause `rid` hold a requirement of `spec` at `at`, a type over its frame: one that it
/// writes, one that such a requirement brings, or one that its sort states?
pub(super) fn clause_holds_spec_at(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    at: &Value,
    site: &Rc<NodeOccurrence>,
) -> bool {
    let guards = held_guards(kb, rid, site);
    let written = guards.iter().any(|g| {
        same_sort_canonical(kb, g.spec, spec)
            && matches!(at.head(kb), ViewHead::Var(Var::DeBruijn(slot)) if slot == g.carrier)
    });
    if written {
        return true;
    }
    let Some(at) = spec_at_its_carrier(kb, spec, at) else { return false };
    // Two that hold it under two names are refused where one is read.
    !matches!(taken_from_guards(kb, &guards, spec, &at, site), TakenRequirement::None)
        || !matches!(sort_states_requirement(kb, rid, spec, &at), SortStates::No)
}

/// Kernel-language §5.3 — the part of clause `rid`'s requirements that reads a goal of a rule of
/// `owner`, a spec that one of them holds in its `requires` chain: `Low`'s, out of `High[T = A]`
/// where `sort High` writes `requires Low[T]`. Asked of ALL the clause's requirements together, as
/// a goal's routing asks ([`taken_from_guards`]): of two that hold it at one type the shallowest
/// answers, then the first written.
///
/// The goal is positional and says no type, and its argument's type is not asked: as under a
/// requirement of `owner` itself, the goal reads the requirement's. So one type parameter holds
/// it, or the goal says not which.
pub(super) fn held_member_part(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    owner: Symbol,
    site: &Rc<NodeOccurrence>,
) -> HeldMember {
    let guards = held_guards(kb, rid, site);
    let mut slots: Vec<u32> = Vec::new();
    for guard in &guards {
        for slot in debruijn_vars(kb, guard.instance.expect_term()) {
            if !slots.contains(&slot) {
                slots.push(slot);
            }
        }
    }
    let mut held: Vec<HeldMember> = Vec::new();
    for slot in slots {
        let at = Value::term(kb.alloc(Term::Var(Var::DeBruijn(slot))));
        let Some(at) = spec_at_its_carrier(kb, owner, &at) else { continue };
        match taken_from_guards(kb, &guards, owner, &at, site) {
            TakenRequirement::Part(part) => held.push(HeldMember::Part(slot, part)),
            TakenRequirement::Two(first, second) => held.push(HeldMember::Two(first, second)),
            TakenRequirement::None => {}
        }
    }
    match held.len() {
        0 => HeldMember::None,
        1 => held.pop().expect("one"),
        n => HeldMember::Types(n),
    }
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
    if kb.try_resolve_symbol(SORT_DOMAIN_FILL_EACH).map(|f| kb.canonical_sym(f)) == Some(kb.canonical_sym(member)) {
        return Err(
            "`fillEach` is written with no type, `SortDomain.fillEach(?open)`: each part of the list has \
             its own `SortDomain`"
                .to_string(),
        );
    }
    // `fill` and `check`, each woven as its own dispatch and under its own spec alone.
    let fill = (SORT_DOMAIN_FILL, SORT_DOMAIN_FILL_SPEC, "SortDomainFill", "fill", APPLY_DOMAIN_GOAL);
    let check = (SORT_DOMAIN_CHECK, SORT_DOMAIN_SPEC, "SortDomain", "check", APPLY_CHECK_OPEN_GOAL);
    for (own, own_spec, own_spec_name, name, apply) in [fill, check] {
        let own = kb.try_resolve_symbol(own).map(|o| kb.canonical_sym(o));
        if own != Some(kb.canonical_sym(member)) {
            continue;
        }
        // Proposal 077.1 — each of the two rules reads a dictionary of its own spec.
        let own_spec = kb
            .try_resolve_symbol(own_spec)
            .map(|s| kb.canonical_sort_sym(s));
        if own_spec != Some(spec) {
            return Err(format!(
                "`{name}` under a `{}` requirement is not dispatched (proposal 077 §9): a `{name}` \
                 relation reads a `{own_spec_name}` dictionary — state `{own_spec_name}[T = …]` instead",
                kb.local_name_of(spec),
            ));
        }
        return Ok(Weave::Member {
            apply: kb
                .try_resolve_symbol(apply)
                .unwrap_or_else(|| panic!("`{apply}` is a bootstrap builtin")),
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
            // Nor one that a part of a requirement reads: the guards' pass's too.
            let held = if equation { HeldMember::None } else { held_member_part(kb, rid, owner, &node) };
            if matches!(held, HeldMember::Part(..)) {
                continue;
            }
            let spec = kb.local_name_of(owner).to_string();
            refused.push((
                TypeError::Other {
                    site: TypeError::here(),
                    span: Some(node.span.span),
                    context: TypeErrorContext::rule(*functor, RuleField::Body),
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
                    } else if let HeldMember::Types(n) = held {
                        format!(
                            "the requirements of the clause hold `{spec}` at {n} types, and the \
                             goal says none of them: state the `{spec}` it reads beside them"
                        )
                    } else if let HeldMember::Two(first, second) = held {
                        format!(
                            "two requirements of the clause each hold a `{spec}`, `{}` and `{}` — \
                             two names, two dictionaries — and the goal says neither: state the \
                             `{spec}` it reads beside them",
                            kb.local_name_of(first),
                            kb.local_name_of(second),
                        )
                    } else if let (sort, n @ 2..) = {
                        let sort = kb.rule_domain(rid);
                        (sort, requirements_holding(kb, sort, owner).len())
                    } {
                        format!(
                            "the requirements of `{}` hold `{spec}` at {n} types, and the goal says \
                             none of them: write the type, `{spec}[…].{}(…)`",
                            kb.local_name_of(sort),
                            kb.local_name_of(*functor),
                        )
                    } else {
                        format!(
                            "`{}` is a rule member of `{spec}`, answered by a provider's relation \
                             through a dictionary, and no requirement of the clause covers this \
                             goal (a goal at a requirement is written positionally)",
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
/// any clause: `SortDomainFill[T = Colour].fill(?x)`, `Pick[T = Letter].pick(?x)`. The bracket names
/// one provision — a type has one `SortDomain`, its carrier's (077 §5.1), and a spec's member is
/// answered by the provider the bracket's type selects — so its dictionary is built at load, as a
/// guard's at a concrete type is ([`fetch_at_goal`]), and the goal reads it: `apply_domain(D, x)`
/// for `fill` under `SortDomain`, `apply_member(D, Spec, member, x…)` otherwise
/// ([`member_weave`]). Refused, located at the goal: a bracket at which the provisions build no
/// dictionary, with what the fetch says; `fill` under another spec than `SortDomain`, as under a
/// requirement. Left to the routing's bracket check (`refuse_unread_brackets`): a bracket naming a
/// type variable — a block's condition reads it ([`lower_block_condition_goals`]), a `check` at
/// the clause's own sort's parameter is lowered through the citation's dictionary
/// ([`lower_parameter_domain_goal`]), and the check refuses any other —, the member applied where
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
        // 077 S3b step 2 — the parameter reads a `check` or a `fill` at a parameter takes, one per
        // parameter, put before the body's goals ([`lower_parameter_domain_goal`]).
        let mut param_reads = ParameterReads::default();
        for site in goal_sites(kb, rid) {
            match lower_concrete_member_goal(kb, &site) {
                Some(Ok(lowered)) => wraps.push((site, lowered)),
                Some(Err(refusal)) => refused.push(refusal),
                None => {
                    if let Some(lowered) = lower_parameter_domain_goal(kb, rid, &site, &mut param_reads) {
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
        let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
        kb.set_rule_body_nodes(rid, body);
    }
    refused
}

/// Proposal 077.1 §5 — A `SortDomain` GOAL THAT LEAVES A TYPE ARGUMENT OUT IS AT THE TYPE OF ITS
/// VALUE. A rule has only the type parameters of its head, so `SortDomain[List].check(?l)` takes
/// the argument of `List` from the type the clause gives `?l`, and so does
/// `SortDomainFill[List].fill(?l)`: under `?l: List[Bool]` each is the goal at `List[Bool]`. Where
/// the clause gives none the goal is refused at load. MEASURED before (2026-12-30): over untyped
/// facts, `cand(?n, ?l), SortDomain[List].check(?l)` held of a list of any elements, and the `fill`
/// gave lists whose elements had no value.
///
/// AFTER the typer, whose stamps are the types read here, and BEFORE every pass that reads a
/// `SortDomain` goal's bracket.
///
/// A GOAL THE LOAD WROTE IS LEFT AS IT IS where its value has no type: a field that leaves an
/// argument out holds a value at any argument (kernel-language §5.2), and the `fill` derived for
/// its sort holds the goal at that type (`fill_derive::emit_fill_clauses`). So is a copy of a
/// written `fill` in a derived `check`, whose original is refused.
pub(super) fn fill_left_out_arguments(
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
        let of_the_load = kb.rule_label(rid).is_some_and(|l| kb.is_derived_label(l))
            || kb.written_check_copy_of(rid).is_some();
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        for site in goal_sites(kb, rid) {
            match goal_at_its_values_type(kb, Some(rid), &site) {
                Some(Ok(at)) => wraps.push((site, at)),
                Some(Err(refusal)) if !of_the_load && !is_caller_fill(kb, &site) => refused.push(refusal),
                Some(Err(_)) | None => {}
            }
        }
        if !wraps.is_empty() {
            let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
            kb.set_rule_body_nodes(rid, body);
        }
    }
    refused
}

/// `written`, a type that leaves a type argument out, with the arguments that `own`, the type of a
/// value there, gives. `None` where `own` is of another sort.
pub(super) fn at_its_values_type(kb: &mut KnowledgeBase, written: &Value, own: &Value) -> Option<Value> {
    let open = expand_sorts_deep(kb, written, SlotVar::Flexible);
    let mut subst = Substitution::new();
    unify_types(kb, &mut subst, &open, own).then(|| walk_type_deep_value(kb, &subst, &open))
}

/// `site`, a `SortDomain` or `SortDomainFill` goal that leaves a type argument out, with the
/// argument its value's type gives, or its refusal ([`fill_left_out_arguments`]); `None` for any
/// other goal. A query's goal is asked too, with no `rid`.
pub(super) fn goal_at_its_values_type(
    kb: &mut KnowledgeBase,
    rid: Option<RuleId>,
    site: &Rc<NodeOccurrence>,
) -> Option<Result<Rc<NodeOccurrence>, (TypeError, Option<crate::span::SourceId>)>> {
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
    if !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    // `fill(?x)`, or `check(?x, ?rest, ?open)`: the value is the first of either.
    let value = pos_args.first()?;
    let owner = rule_member_spec(kb, *functor)?;
    let spec = kb.canonical_sort_sym(recv.head(kb).functor_sym()?);
    DomainMember::of_spec(kb, spec)?;
    if !spec_reaches(kb, spec, owner) {
        return None;
    }
    let key = spec_carrier_param_or_sole(kb, spec)?;
    let written = recv.named_field(kb, kb.local_name_of(key))?.to_value();
    if !instance_names_no_variable(kb, &written) || !leaves_a_slot_open(kb, &written) {
        return None;
    }
    let own = goal_arg_type(kb, value);
    if let Some(own) = &own {
        // A type parameter of the rule is given by the goal that calls it: `rule any(?l: List)` is
        // `rule any[E](?l: List[E])`.
        let given = |kb: &mut KnowledgeBase, at: &Value| {
            instance_is_concrete(kb, at)
                || rid.is_some_and(|rid| {
                    type_vars_of(kb, at).into_iter().all(|var| match var {
                        Var::Global(v) | Var::Rigid(v) if is_own_sort_parameter(kb, rid, v) => true,
                        _ => citation_fixes(kb, rid, var),
                    })
                })
        };
        if let Some(at) = at_its_values_type(kb, &written, own).filter(|at| given(kb, at)) {
            let base = kb.make_sort_ref(spec);
            let bracket = parameterized_value(kb, base, &[(key, at)], site.span, site.owner);
            return Some(Ok(site.rebuilt_expr(Expr::Apply {
                functor: *functor,
                pos_args: pos_args.clone(),
                named_args: Vec::new(),
                type_args: Vec::new(),
                recv_type: Some(bracket),
            })));
        }
    }
    // A value with no type, one at another sort, and one whose type is not given in full.
    let actual = match own.filter(|ty| !matches!(ty.head(kb), ViewHead::Var(_))) {
        Some(own) => format!("a value of the type `{}`", type_display_name_value(kb, &own)),
        None => "a value that the rule gives no type".to_string(),
    };
    Some(Err((
        TypeError::Other {
            site: TypeError::here(),
            span: Some(site.span.span),
            context: TypeErrorContext::rule(kb.canonical_sym(*functor), RuleField::Body),
            expected: format!(
                "a value whose type gives in full the type argument that `{}` leaves out",
                type_display_name_value(kb, &written),
            ),
            actual,
        },
        Some(site.span.source),
    )))
}

/// The parameter reads [`lower_parameter_domain_goal`] gives one clause: each type variable's frame
/// slot, the slot its read's dictionary is bound to, and the spec that is of; and the reads.
#[derive(Default)]
struct ParameterReads {
    at: Vec<(u32, u32, crate::kb::fill_derive::DomainMember)>,
    reads: Vec<Rc<NodeOccurrence>>,
}

/// 077 S3b step 2 (proposal 077 §9, row 2) — `SortDomain[T = T].check(?x, [], ?)` in a rule of `sort
/// Wrap[T]`, `T` the clause's own sort's parameter: read through the dictionary the citation
/// passes at `T`, as a typed column at `T` reads its own. `Wrap[T = Bool].isT(true)` over `rule
/// isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x, [], ?)` holds. The rule, or its sort, writes
/// the requirement (proposal 077.1 §4, `unproved_values::undeclared_check`).
///
/// The clause takes `T`'s canonical variable into its frame where no typed head put it there
/// ([`sort_param_slots`] reads it then), and the PARAMETER READ a typed column's bound takes
/// ([`domain_param_read`]): a citation routes it at the type its bracket, or its arguments, fix
/// `T` to (`citation_requirement_routes`). The goal becomes `apply_check(?d, ?x)`, `?d` the read's
/// `out`. Unrouted — nothing at the citation fixes `T` — the check holds of a bound value at some
/// type and waits on an unbound one, as a condition's type nothing pinned does (077 S3.5e,
/// question 8 (a)); an operation's body passes an absence there, refused where it is read.
///
/// WI-20261221-KRBX3 (proposal 060 §3, proposal 077.1 §4) — A `fill` GOAL AT A TYPE PARAMETER IS
/// READ SO TOO, and a rule writes no requirement for it: `rule both[A](?a: A, ?l) :-
/// SortDomainFill[A].fill(?b), ?l <=> [?a, ?b]`. And so is either goal at a type built of type
/// parameters, `SortDomainFill[List[A]].fill(?l)`: its dictionary is built at load over one read
/// for each parameter, as a typed column's is (`column_domain_dictionary`). The parameter is one of
/// the clause's sort, or of the rule, at a column its head types ([`citation_fixes`]). A goal at
/// the rule's parameter itself, whose requirement the rule writes, is that requirement's
/// (`install_rule_provider_dictionaries`).
///
/// `None` for any other goal, which is the routing's to refuse (`refuse_unread_brackets`).
fn lower_parameter_domain_goal(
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
    use crate::kb::fill_derive::DomainMember;
    let fill = kb.try_resolve_symbol(SORT_DOMAIN_FILL).map(|f| kb.canonical_sym(f));
    let want = match pos_args.len() {
        CHECK_COLUMNS if is_domain_check(kb, *functor) => DomainMember::Check,
        1 if fill == Some(kb.canonical_sym(*functor)) => DomainMember::Fill,
        _ => return None,
    };
    if !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    let spec = want.spec(kb)?;
    if recv.head(kb).functor_sym().map(|s| kb.canonical_sort_sym(s)) != Some(kb.canonical_sort_sym(spec))
    {
        return None;
    }
    // A provision block's rule, and a `check` copied from one, is answered through the block's
    // dictionary, which its condition passes (`lower_block_condition_goals`): no citation passes
    // one here. Lowered, the read was routed by nothing and the check held at some type —
    // MEASURED (review of step 2): `SortDomain[T = Box[T = Int64]].check(box(v: true))` held
    // over `provides SortDomainFill[T = Box[T = T]] where rule fill(?x) :- ?x <=> box(v: ?v),
    // SortDomain[T = T].check(?v)`. Left to the routing, which refuses it naming the condition.
    // A goal that the load adds has its read, which the routing hands the condition, or refuses for
    // naming none ([`route_member_reads`]), as it does a typed column's. MEASURED 2027-01-01 with it
    // left: `rule pick(lbox(?x)) :- ?x <=> ?y` in a block with the condition `Rank[E]`, for `rule
    // pick(?x: T)`, loaded and gave no answer.
    if kb.is_clause_of_a_block(rid) && !is_caller_fill(kb, site) {
        return None;
    }
    // The type in the clause's frame. A parameter of the clause's sort is put there where no head
    // column at it did (`?a: A` puts it: MEASURED before, 2026-12-19, `rule goA(?a: A, ?t) :-
    // vals(?t, ?x), SortDomain[T = A].check(?x, [], ?)` in `sort Fwd[A]` was refused at load).
    let at = recv.named_field(kb, "T")?.to_value();
    let bare = matches!(at.head(kb), ViewHead::Var(_));
    // The load adds a goal after the clause's requirements have their dictionaries.
    let added = is_caller_fill(kb, site);
    for var in type_vars_of(kb, &at) {
        let held = match var {
            Var::Global(v) | Var::Rigid(v) => v,
            Var::DeBruijn(k) => {
                let globals = kb.rule_globals(rid);
                *globals.get(globals.len().checked_sub(1 + k as usize)?)?
            }
        };
        if is_own_sort_parameter(kb, rid, held) {
            if frame_slot_of(kb.rule_globals(rid), held).is_none() {
                kb.prepend_rule_frame_var(rid, held);
            }
        } else if (bare && want == DomainMember::Check && !added) || !citation_fixes(kb, rid, var) {
            return None;
        }
    }
    let at = crate::kb::node_occurrence::value_to_term(kb, &at).ok()?;
    let at = type_in_clause_frame(kb, rid, at)?;
    if bare && !added && want == DomainMember::Fill && clause_holds_spec_at(kb, rid, kb.canonical_sort_sym(spec), &Value::term(at), site) {
        return None;
    }
    let dictionary = parameter_goal_dictionary(kb, rid, want, at, reads, site)?;
    let apply = kb.try_resolve_symbol(match want {
        DomainMember::Check => APPLY_CHECK_OPEN_GOAL,
        DomainMember::Fill => APPLY_DOMAIN_GOAL,
    })?;
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    let dictionary = match *kb.get_term(dictionary) {
        Term::Var(d) => Expr::Var(d),
        _ => Expr::Spliced(Value::term(dictionary)),
    };
    let mut operands = vec![NodeOccurrence::new_expr(dictionary, site.span, site.owner)];
    operands.extend(pos_args.iter().cloned());
    Some(NodeOccurrence::synthesized_call(
        apply,
        operands,
        Vec::new(),
        Rc::clone(site),
        pass,
        site.owner,
    ))
}

/// The dictionary of `want`'s spec at `at`, a type in clause `rid`'s frame, over a parameter read
/// for each type variable it asks one of: one that `reads` holds, or one made here. `None`, with no
/// read made, where a part of the type provides none.
fn parameter_goal_dictionary(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    want: crate::kb::fill_derive::DomainMember,
    at: TermId,
    reads: &mut ParameterReads,
    site: &Rc<NodeOccurrence>,
) -> Option<TermId> {
    use crate::kb::fill_derive::DomainMember;
    let syms = ProjectionSyms::resolve(kb)?;
    let mut ground = |kb: &mut KnowledgeBase, ty: TermId, want: DomainMember| {
        let spec = want.spec(kb)?;
        ground_part_dictionary(kb, &syms, spec, ty)
    };
    let mut asked: Vec<(u32, DomainMember)> = Vec::new();
    let mut stand_in = |kb: &mut KnowledgeBase, v: Var, want: DomainMember| {
        let Var::DeBruijn(p) = v else { return None };
        asked.push((p, want));
        Some(kb.alloc(Term::Var(v)))
    };
    domain_dictionary_at(kb, &syms, want, at, &mut stand_in, &mut ground)?;
    // A `SortDomain` holds the `SortDomainFill`: one read serves both.
    asked.sort_by_key(|&(p, want)| (p, want == DomainMember::Fill));
    let pass = typed_head_domain_pass(kb);
    for (p, want) in asked {
        if reads.at.iter().any(|&(q, _, of)| q == p && (of == DomainMember::Check || of == want)) {
            continue;
        }
        let spec = want.spec(kb)?;
        // It fails only where the spec has no carrier or the kernel no dictionary, both declared
        // wherever the spec resolves.
        let (d, read) = domain_param_read(kb, rid, spec, p, site, pass, site.owner)
            .expect("a parameter read is built wherever its spec resolves");
        reads.at.push((p, d, want));
        reads.reads.push(read);
    }
    let mut held = |kb: &mut KnowledgeBase, v: Var, want: DomainMember| {
        let Var::DeBruijn(p) = v else { return None };
        let of_p = |of: DomainMember| reads.at.iter().find(|&&(q, _, o)| q == p && o == of).copied();
        let (_, d, of) = of_p(want).or_else(|| of_p(DomainMember::Check))?;
        let d = kb.alloc(Term::Var(Var::DeBruijn(d)));
        domain_evidence_as(kb, d, of, want)
    };
    domain_dictionary_at(kb, &syms, want, at, &mut held, &mut ground)
}

/// Each goal of a rule that a spec declares, written with no type, at the type it is at
/// ([`member_goal_type`]): BEFORE the clause is typed, which holds the goal's values to that type.
pub(super) fn write_member_goal_types(kb: &mut KnowledgeBase) {
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid)
            || rule_body_is_typed_once(kb, rid)
            || kb.is_clause_of_a_refused_load(rid)
            || kb.is_directional_equation(rid)
            || kb.is_clause_of_a_block(rid)
        {
            continue;
        }
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        for site in goal_sites(kb, rid) {
            let Some(Expr::Apply { functor, pos_args, named_args, type_args, recv_type: None }) = site.as_expr() else {
                continue;
            };
            if !named_args.is_empty() || !type_args.is_empty() {
                continue;
            }
            let Some(at) = member_goal_type(kb, rid, *functor) else { continue };
            let typed = site.rebuilt_expr(Expr::Apply {
                functor: *functor,
                pos_args: pos_args.clone(),
                named_args: Vec::new(),
                type_args: Vec::new(),
                recv_type: Some(Value::term(at)),
            });
            wraps.push((site, typed));
        }
        if !wraps.is_empty() {
            let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
            kb.set_rule_body_nodes(rid, body);
        }
    }
}

/// Each goal of a rule that a spec declares, at a parameter of the clause's own sort, as its
/// dispatch ([`lower_parameter_member_goal`]).
///
/// AFTER the requirements that the clause writes have taken their goals
/// (`install_rule_provider_dictionaries`): `rule has[A](?x: A) :- Pick[A], Pick.pick(?x)` in `sort
/// Pick[T]` reads `Pick[A]`. BEFORE a goal that nothing reads is refused
/// ([`refuse_uncovered_member_goals`]).
pub(super) fn lower_parameter_member_goals(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid)
            || rule_body_is_typed_once(kb, rid)
            || kb.is_clause_of_a_refused_load(rid)
            || kb.is_directional_equation(rid)
            || kb.is_clause_of_a_block(rid)
        {
            continue;
        }
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        for site in goal_sites(kb, rid) {
            match lower_parameter_member_goal(kb, rid, &site) {
                Some(Ok(lowered)) => wraps.push((site, lowered)),
                Some(Err(refusal)) => {
                    refused.push(refusal);
                    // One fault, one refusal: the goal is taken out, or the checks below refuse it
                    // again for having no clause. The load is refused, so the clause never runs.
                    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
                    let none = Expr::Const(Literal::Bool(false));
                    wraps.push((Rc::clone(&site), NodeOccurrence::synthesized_expr(none, site, pass, None)));
                }
                None => {}
            }
        }
        if !wraps.is_empty() {
            let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
            kb.set_rule_body_nodes(rid, body);
        }
    }
    refused
}

/// A goal of a rule that a spec declares, at the parameter of the clause's own sort, as its
/// dispatch: `Pick[T].pick(?x)` in a rule of `sort Pick[T]`, or of a sort that writes `requires
/// Pick[T]` ([`own_parameter_member_dictionary`]). `None` for any other goal.
fn lower_parameter_member_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
) -> Option<Result<Rc<NodeOccurrence>, (TypeError, Option<crate::span::SourceId>)>> {
    let Some(Expr::Apply { functor, pos_args, named_args, type_args, recv_type }) = site.as_expr() else {
        return None;
    };
    if !named_args.is_empty() || !type_args.is_empty() {
        return None;
    }
    let member = kb.canonical_sym(*functor);
    let refuse = |why: String| {
        (
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(member, RuleField::Body),
                expected: "one requirement of the rule's sort that the goal reads".to_string(),
                actual: why,
            },
            Some(site.span.source),
        )
    };
    let (spec, dictionary, read) =
        match own_parameter_member_dictionary(kb, rid, member, recv_type.as_ref()?, site)? {
            Ok(held) => held,
            Err(why) => return Some(Err(refuse(why))),
        };
    if let Some(read) = read {
        kb.prepend_generated_body_goals(rid, vec![read]);
    }
    let apply = kb.try_resolve_symbol(APPLY_MEMBER_GOAL).expect("`apply_member` is a bootstrap builtin");
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    let name = |of: Symbol| NodeOccurrence::new_expr(Expr::Ref(of), site.span, site.owner);
    let mut operands = vec![dictionary, name(spec), name(member)];
    operands.extend(pos_args.iter().cloned());
    Some(Ok(NodeOccurrence::synthesized_call(apply, operands, Vec::new(), Rc::clone(site), pass, site.owner)))
}

/// Proposal 077.1 — A `check` WHOSE LIST NOTHING READS ONLY TESTS: `SortDomain[T].check(?x, [],
/// ?)`, whose `?open` is a variable that stands nowhere else in its clause, is run as the test with
/// no list (`apply_check(D, ?x)`), and builds none.
///
/// It is the same goal, for each value of `?x` has one `?open`. Under a negation it is the goal
/// that can be decided: `not` waits while its goal holds a variable with no value (kernel-language
/// §5.3), and nothing gives that one a value. MEASURED 2026-12-31 with this pass left out: over
/// `sort Colour`, `?x <=> 1, not(SortDomain[Colour].check(?x, [], ?))` waited for ever.
///
/// After every pass that lowers a `check` to its dispatch. Idempotent.
pub(super) fn drop_unread_lists(kb: &mut KnowledgeBase) {
    let Some(open_check) = kb.try_resolve_symbol(APPLY_CHECK_OPEN_GOAL) else {
        return;
    };
    fn walk(occ: &Rc<NodeOccurrence>, at: &mut dyn FnMut(&Rc<NodeOccurrence>, &Expr)) {
        let Some(expr) = occ.as_expr() else { return };
        at(occ, expr);
        for_each_child(expr, |c| walk(c, at));
    }
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid) || rule_body_is_typed_once(kb, rid) {
            continue;
        }
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        let mut sites: Vec<Rc<NodeOccurrence>> = Vec::new();
        let mut stands: HashMap<u32, usize> = HashMap::new();
        for goal in &body {
            walk(goal, &mut |occ, expr| match expr {
                Expr::Apply { functor, .. } if *functor == open_check => sites.push(Rc::clone(occ)),
                Expr::Var(Var::DeBruijn(v)) => *stands.entry(*v).or_default() += 1,
                _ => {}
            });
        }
        if sites.is_empty() {
            continue;
        }
        let head = kb.rule_head_value(rid).clone();
        let Ok(head) = crate::kb::node_occurrence::value_to_term(kb, &head) else {
            continue;
        };
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        for site in sites {
            let unread = |kb: &KnowledgeBase, open: Var| {
                matches!(open, Var::DeBruijn(v) if stands.get(&v) == Some(&1))
                    && count_var_occurrences(kb, head, open) == 0
            };
            if let Some(test) = test_with_no_list(kb, &site, &unread) {
                wraps.push((site, test));
            }
        }
        if !wraps.is_empty() {
            let body = sites_replaced(kb, &body, &wraps);
            kb.set_rule_body_nodes(rid, body);
        }
    }
}

/// The lowered `check` `site` as the test with no list, where its `?open` is a variable that
/// `unread` says nothing reads ([`drop_unread_lists`]); `None` for any other goal.
pub(super) fn test_with_no_list(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    unread: &dyn Fn(&KnowledgeBase, Var) -> bool,
) -> Option<Rc<NodeOccurrence>> {
    let Some(Expr::Apply { functor, pos_args, .. }) = site.as_expr() else {
        return None;
    };
    let [dictionary, value, _, open] = pos_args.as_slice() else { return None };
    if Some(*functor) != kb.try_resolve_symbol(APPLY_CHECK_OPEN_GOAL) {
        return None;
    }
    let Some(Expr::Var(open)) = open.as_expr() else { return None };
    if !unread(kb, *open) {
        return None;
    }
    let test = kb.try_resolve_symbol(APPLY_CHECK_GOAL)?;
    let operands = vec![Rc::clone(dictionary), Rc::clone(value)];
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    Some(NodeOccurrence::synthesized_call(test, operands, Vec::new(), Rc::clone(site), pass, site.owner))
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
///
/// 077 S4 step 5 — `SortDomain` AT A TYPE THAT LEAVES A PARAMETER UNWRITTEN IS READ TOO
/// (`SortDomain[T = Duo[A = Bool]]`, `Duo`'s `B` unwritten): its provider is built at load with
/// the unwritten mark there (`sort_domain_route`), which a `fill` reads as a type not fixed yet
/// and a value given there holds at (`resolve`'s `domain_evidence`, 077 S3.5e). It is the goal
/// the load writes for a field of such a type (`fill_derive`'s `emit_fill_clauses`), which until
/// this step handed the type itself and left the provider to be built at each call; a program's
/// own goal there was refused as a bracket nothing reads, a limit of the build and no decision.
/// Another spec's bracket there stays unread: no provision is chosen at a type not written.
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
    if !spec_reaches(kb, spec, owner) {
        return None;
    }
    let of_sort_domain = crate::kb::fill_derive::DomainMember::of_spec(kb, spec).is_some();
    let read = instance_is_concrete(kb, recv) || (of_sort_domain && instance_names_no_variable(kb, recv));
    if !read {
        return None;
    }
    Some((spec, kb.canonical_sym(*functor), recv.clone()))
}

/// Proposal 060 §3 — `SortDomain.fillEach(?open)` as its kernel goal, `fill_each(?open)`; `None`
/// for any other goal. It is written with no type, and reads no dictionary: each task of the list
/// holds that of its part.
fn lower_fill_each_goal(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>) -> Option<Rc<NodeOccurrence>> {
    let Some(Expr::Apply { functor, pos_args, named_args, type_args, recv_type: None }) = site.as_expr() else {
        return None;
    };
    let fill_each = kb.try_resolve_symbol(SORT_DOMAIN_FILL_EACH)?;
    if kb.canonical_sym(*functor) != kb.canonical_sym(fill_each)
        || pos_args.len() != 1
        || !named_args.is_empty()
        || !type_args.is_empty()
    {
        return None;
    }
    let goal = kb.try_resolve_symbol(FILL_EACH_GOAL)?;
    let pass = kb.register_pass(RULE_MEMBER_WEAVE_PASS);
    Some(NodeOccurrence::synthesized_call(goal, pos_args.to_vec(), Vec::new(), Rc::clone(site), pass, site.owner))
}

/// The goal `site` lowered ([`lower_concrete_member_goals`]), or its refusal; `None` for a goal
/// [`concrete_member_goal`] does not read.
pub(super) fn lower_concrete_member_goal(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
) -> Option<Result<Rc<NodeOccurrence>, (TypeError, Option<crate::span::SourceId>)>> {
    if let Some(goal) = lower_fill_each_goal(kb, site) {
        return Some(Ok(goal));
    }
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
                context: TypeErrorContext::rule(member, RuleField::Body),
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
    // A sort has one domain, so its provider is built and not searched for, as it is at a typed
    // column: no requirement with a name is asked, which the type leaves to its values
    // (`MySet[Int64]` over `requires O: WeakOrd[T]`).
    let of_domain = match crate::kb::fill_derive::DomainMember::of_spec(kb, spec) {
        Some(_) => ProjectionSyms::resolve(kb).zip(crate::kb::node_occurrence::value_to_term(kb, &at).ok()),
        None => None,
    };
    // A requirement that the sort states without a name, and that nothing provides, is asked as any.
    let of_domain = of_domain.filter(|(_, ty)| super::type_requirements::unmet_at_closed(kb, *ty).is_none());
    let built = of_domain.and_then(|(syms, ty)| ground_part_dictionary(kb, &syms, spec, ty));
    let dictionary = match built.map(Value::term).map_or_else(|| fetch_at_goal(kb, &bracket, &at), Ok) {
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
    Some(Ok(NodeOccurrence::synthesized_call(
        apply,
        operands,
        Vec::new(),
        Rc::clone(site),
        pass,
        site.owner,
    )))
}
