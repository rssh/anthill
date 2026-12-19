//! WI-20260911-5G28A S3, WI-20260925-SHED7 (proposal 060 §2.3, 067); 077 S3b, the `SortDomain`
//! step — the ONE LAYOUT of a sort's `SortDomain` dictionary, checked once the domains are
//! recorded.
//!
//! A sort with a domain provides `SortDomain` and `Fillable` at its own type, conditional on the
//! `SortDomain` of each parameter its domain reads:
//!
//! ```text
//! List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]
//! List provides Fillable[T = List[T = T]]   :- SortDomain[T = T]
//! ```
//!
//! **MADE AT THE CALL, STORED AS NO ROW** (077 S3b, decided with the user 2026-12-16, "One
//! domain per sort"). Where the sort writes no `SortDomain` provision, the provider search builds
//! the two where a goal asks for them (`typing::domain_made_at_the_call`,
//! `synth::sort_domain_instance`), and a reader that asks whether a sort provides a spec, and at
//! which binding, reads the made one where no row stands (`typing::made_domain_view`). A sort
//! that writes its domain has the row it writes. From 077 S3.1 to that step this pass stored the
//! two rows for every sort with a domain, about 5% of a load (077 S1 (a), the release CLI: the
//! stdlib's 370.8 ms to 390.1 ms); a demand gate before that had stored none until a written
//! requirement named `SortDomain`, and a rule's guard (`declaredSD[A = Colour](?w)`) was refused.
//!
//! WHICH RELATION RUNS A PROVIDER'S `fill` is its `SortDomain` entry's
//! (`KnowledgeBase::sort_domain`) — a map of the rule member's own, found by the dictionary's
//! `impl`. Not a row of the sort's OPERATION table: that table is keyed by SHORT name, so a
//! `fill` row collided with any operation the sort has or inherits under that name — in one
//! load phase the relation took the operation's dispatch, across two the operation lost its
//! row — and `Dictionary.ops` listed the relation as a callable operation.
//!
//! THE LAYOUT `kb::fill_derive` records for the sort: ONE CONDITION PER PARAMETER, in
//! declaration order — the order of the dictionary's subs, so a dictionary the typer builds at the
//! call is read by the derived `fill` clause exactly as one the resolver builds from a type. A
//! parameter no field fills is a condition too (077 S3b.6b++, "every parameter is a condition"):
//! the whole-type test reads the type off the providers a dictionary holds, and `Ph[P = Int64]`
//! and `Ph[P = String]` are two types. The one exception is a parameter a named requirement
//! introduces (`SortedSet`'s `O`, by `requires O: WeakOrd[T]`), whose provider the requirement's
//! own slot holds (decided with the user 2026-12-13, "Hold O's provider").
//!
//! `Fillable` is made beside `SortDomain`, with the same conditions: `SortDomain provides
//! Fillable` is a conversion every carrier owes, and the pass that materializes conversions
//! derives nothing for a conditional provision.


use crate::intern::Symbol;
use crate::kb::KnowledgeBase;

/// Check the one layout of every sort's `SortDomain` dictionary: the derived `fill` clauses read
/// their conditions at the offset the loader recorded (`SortDomainEntry::sub_offset`), and a
/// dictionary the typer lays out (`typing::sort_domain_dict_len`) must hold them there. Runs after
/// `expand_rule_head_bound_type_params`, the last pass that edits a bound, and before the typer.
pub(crate) fn run(kb: &mut KnowledgeBase) -> Vec<super::load::LoadError> {
    if kb.try_resolve_symbol(super::typing::SORT_DOMAIN_SPEC).is_none() {
        return Vec::new();
    }
    let mut errors = Vec::new();
    // ONE LAYOUT (`typing::sort_domain_sub_offset`), checked because a drift would not fail
    // anything — it would hand an element's `fill` the wrong dictionary.
    let mut entries: Vec<(Symbol, super::fill_derive::SortDomainEntry)> = kb
        .sort_domains
        .iter()
        .filter(|(_, e)| !e.conditions.is_empty())
        .map(|(&s, e)| (s.sym(), e.clone()))
        .collect();
    // In the sorts' interning order, so the errors come out alike on every run.
    entries.sort_by_key(|(s, _)| s.to_bits());
    for (s, e) in entries {
        let want = e.sub_offset + e.conditions.len();
        let got = super::typing::sort_domain_dict_len(kb, s);
        if got != Some(want) {
            errors.push(super::load::LoadError::Other {
                message: format!(
                    "WI-20260925-SHED7: `{}`'s `SortDomain` dictionary is laid out with {got:?} \
                     subs by the typer, where its derived `fill` reads {want} (its conditions \
                     at offset {}) — the two layouts disagree",
                    kb.qualified_name_of(s),
                    e.sub_offset,
                ),
            });
        }
    }
    errors
}
