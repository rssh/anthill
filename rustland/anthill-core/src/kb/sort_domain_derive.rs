//! WI-20260911-5G28A S3, WI-20260925-SHED7 (proposal 060 §2.3, 067) — the `SortDomain`
//! and `Fillable` PROVISION ROWS of every sort that has a domain.
//!
//! ```text
//! List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]
//! List provides Fillable[T = List[T = T]]   :- SortDomain[T = T]
//! ```
//!
//! WHICH RELATION RUNS A PROVIDER'S `fill` is its `SortDomain` entry's
//! (`KnowledgeBase::sort_domain`) — a map of the rule member's own, found by the dictionary's
//! `impl`. Not a row of the sort's OPERATION table: that table is keyed by SHORT name, so a
//! `fill` row collided with any operation the sort has or inherits under that name — in one
//! load phase the relation took the operation's dispatch, across two the operation lost its
//! row — and `Dictionary.ops` listed the relation as a callable operation.
//!
//! The rows follow the layout `kb::fill_derive` recorded for the sort: ONE CONDITION PER
//! PARAMETER A FIELD FILLS, in declaration order — the order of the dictionary's subs, so a
//! dictionary the typer constructs from these rows is read by the derived `fill` clause
//! exactly as one the resolver builds from a type. `SortedSet`'s `O`, which no field fills,
//! is no condition.
//!
//! `Fillable`'s row is asserted beside `SortDomain`'s because `SortDomain provides Fillable`
//! is a conversion every carrier owes, and the pass that materializes conversions has run
//! before this one — and derives nothing for a CONDITIONAL row in any case.
//!
//! **WHAT READS THE ROWS.** The general requirement machinery: the call site of `operation
//! countAt[X]() requires SortDomain[T = X]` resolves `SortDomain[T = Colour]` against the
//! provider relation like any other requirement, and so does a rule's guard
//! (`rule declaredSD[A](…) :- SortDomain[T = A], …` cited at `Colour`). Not yet the resolver,
//! which builds a `SortDomain` dictionary from a type structurally
//! (`KnowledgeBase::domain_evidence`), nor a typed column's route
//! (`typing::sort_domain_route`), both of which read the table (proposal 077 S3.3 and S4).
//!
//! **EVERY SORT WITH A DOMAIN GETS ITS ROWS** (proposal 077 §5.3, decided 2026-12-02: eagerly).
//! A demand gate derived none until a written requirement named `SortDomain` or `Fillable`,
//! and a rule's guard was no such requirement: 077's row 2, `declaredSD[A = Colour](?w)`, was
//! refused for "no impl provides `SortDomain`". MEASURED (077 S1 (a), the release CLI): the
//! rows cost about 5% of a load — the stdlib's 370.8 ms to 390.1 ms, paid once by its sealed
//! load — and the gate's own walk, 3.6 ms of it, went with them. Opening the gate moved no
//! answer of the gate's 13253 rows, and no family's verdict (2026-12-03); what moved were the
//! rows that list a sort's provisions exactly, which now list these two.


use crate::intern::Symbol;
use crate::kb::KnowledgeBase;

/// Assert the provision rows of every sort with a domain. Runs after
/// `expand_rule_head_bound_type_params`, the last pass that edits a bound, and before the typer,
/// which resolves `requires SortDomain[…]` against the provider relation.
pub(crate) fn run(kb: &mut KnowledgeBase) -> Vec<super::load::LoadError> {
    let Some(spec) = kb.try_resolve_symbol(super::typing::SORT_DOMAIN_SPEC) else {
        return Vec::new();
    };
    let fillable = kb.try_resolve_symbol(super::typing::FILLABLE_SPEC);
    // The provision relation's obligation, `derive_forwarded_provisions`' at its load site:
    // the requires-chain cache invalidated after the rows are asserted (below). The
    // provider index owes this pass nothing since WI-20261010-ANK4X — it takes each row
    // where the row is asserted — where it used to be dropped here and rebuilt after.
    let spec_canon = kb.canonical_sort_sym(spec);
    // The provisions standing now — an author's, a witness's, and this pass's own rows from
    // an earlier load phase — each at its CARRIER (WI-20261121-JE2MT): a sort is skipped
    // where one stands at `SortDomain[T = s]`, the carrier its derived row would be at.
    // MEASURED before (`spec-carrier-set` b1): read through the parameter an operation
    // receives on, which `SortDomain` has none of, `sort W { provides SortDomain[T = Colour] }`
    // was filed under `W`, and `Colour` was derived a second row beside it.
    let already = super::typing::ProvisionsOfSpec::of(kb, spec);
    let mut errors = Vec::new();
    let mut sorts: Vec<Symbol> = kb.sort_domains.keys().map(|d| d.sym()).collect();
    // Registration order would be nicer than a hash walk; the symbol's index is the order
    // the sorts were interned in, which is stable for one program.
    sorts.sort_by_key(|s| s.to_bits());
    for s in sorts {
        if s == spec_canon || already.any_at_sort(kb, s) {
            continue;
        }
        let Some(entry) = kb.sort_domain(s).cloned() else {
            continue;
        };
        // Each condition is the parameter the sort DECLARES for it — not the `j`-th of its
        // type parameters, which counts a WI-452 marked structured one too.
        //
        // 077 S3b step 6b — a WHOLE-TYPE TEST reads each argument as a TYPE, so its conditions
        // are `TypeValue`'s: `Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`,
        // and `Function`'s over `A`, `B` and `E`.
        let cond_spec = match entry.kind {
            super::fill_derive::SortDomainKind::TypeTest => {
                let Some(type_value) = super::typing::type_value_spec_sym(kb) else {
                    errors.push(super::load::LoadError::Other {
                        message: format!(
                            "077 S3b: `{}`'s domain is the whole-type test, whose conditions are \
                             `anthill.reflect.TypeValue`, which this KB never loaded",
                            kb.qualified_name_of(s),
                        ),
                    });
                    continue;
                };
                type_value
            }
            _ => spec,
        };
        let conds: Vec<(Symbol, Symbol)> = entry
            .conditions
            .iter()
            .map(|&j| (cond_spec, entry.params[j].decl))
            .collect();
        super::eq_derive::assert_derived_provision(kb, s, spec, &conds);
        if let Some(fillable) = fillable {
            super::eq_derive::assert_derived_provision(kb, s, fillable, &conds);
        }
    }
    kb.invalidate_requires_chain_cache();
    // ONE LAYOUT (`typing::sort_domain_sub_offset`): the derived `fill` clauses read their
    // conditions at the offset the loader recorded, and a dictionary the typer builds from
    // these rows must hold them there. Checked now that the rows exist, because a drift
    // would not fail anything — it would hand an element's `fill` the wrong dictionary.
    let mut entries: Vec<(Symbol, super::fill_derive::SortDomainEntry)> = kb
        .sort_domains
        .iter()
        .filter(|(_, e)| !e.conditions.is_empty())
        .map(|(&s, e)| (s.sym(), e.clone()))
        .collect();
    // In the sorts' interning order, as the rows above, so the errors come out alike on every run.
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
