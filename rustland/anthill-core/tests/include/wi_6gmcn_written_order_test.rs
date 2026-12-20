//! WI-20261011-6GMCN — WHAT A LOAD DERIVES IS IN THE ORDER IT IS WRITTEN, the same on every
//! load of the same sources (decided with the user 2026-12-20: "because it's written and user
//! can control it, unlike other"). Three walks set the order of what the derivation passes
//! assert, and each took it from a hash map, whose seed is a load's own:
//!
//!  * (a) the composites every equality derivation walks (`eq_derive::composite_sorts`) — the
//!    derived `SortProvidesInfo` and `ProvidesConditionInfo` rows got their rule ids in another
//!    order at every load; now a sort comes where its first constructor is written;
//!  * (b) a sort's constructors (`KnowledgeBase::constructors_of_sort`) — `Result`'s two
//!    derived `NonEq` clauses, `:- NonEq[T]` and `:- NonEq[E]`, were `clause: 4` and `clause: 5`
//!    either way round; now `[ok, err]`, as `result.anthill` writes them, and the clause at `T`
//!    first;
//!  * (c) the operation bodies the flow pass reads (`flow_derive::run`) — the `flow` and
//!    `traced` facts got their rule ids in another order at every load; now by where each
//!    operation is declared.
//!
//! MEASURED before (2026-12-20, a survey not committed: every live clause of the KB — rule id,
//! label, head as source text — after 4 fresh loads in one process): of 94 relations after the
//! library's own load, and 96 after a later load that derives, exactly `SortProvidesInfo`,
//! `ProvidesConditionInfo`, `flow` and `traced` differed between loads; with the three walks
//! ordered, none does over 8.
//!
//! NOT THE RECIPE, BY NAME: every listing here is a FRESH load (`load_stdlib_kb_prepared`,
//! `try_load_kb_prepared`), because the shared base is ONE load copied, and a copy repeats its
//! hash order — the defect cannot be seen through it. The later load follows the recipe
//! switches, so `ANTHILL_TEST_FRESH_LOAD=1` runs it as one call over the library and the file.

use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;

/// Loads compared. A back-out of (a) or (c) reorders dozens of rows, and one of (b) tosses the
/// constructors of every sort with two or more, so eight loads that agree are not met by chance
/// in practice: each back-out below failed both listing rows at every run measured.
const LOADS: usize = 8;

const LATER: &str = r#"
namespace wi6gmcn.later
  import anthill.prelude.{Int64, Bool, PartialEq}
  sort Box
    sort T = ?
    entity box(v: T)
  end
  sort Two
    sort A = ?
    sort B = ?
    entity both(a: A, b: B)
    entity right(b: B)
  end
  operation apply2(f: (Int64) -> Int64, x: Int64) -> Int64 = f(x)
  operation useBox() -> Bool = PartialEq.eq(box(v: 1), box(v: 2))
end
"#;

/// Every live clause of `kb`: its rule id, its label and its head as source text, in rule
/// order.
fn listing(kb: &KnowledgeBase) -> Vec<String> {
    let printer = TermPrinter::new(kb);
    kb.live_rule_ids()
        .into_iter()
        .map(|rid| {
            let label = kb
                .rule_label(rid)
                .map(|l| kb.qualified_name_of(l).to_owned());
            format!(
                "{rid:?} {label:?} {}",
                printer.print_value(kb.rule_head_value(rid))
            )
        })
        .collect()
}

/// Every listing is the first: the first line where one is not, when there is one.
fn one_listing(listings: &[Vec<String>]) -> Result<(), String> {
    let first = &listings[0];
    for (i, other) in listings.iter().enumerate().skip(1) {
        if other == first {
            continue;
        }
        let at = first
            .iter()
            .zip(other)
            .position(|(a, b)| a != b)
            .unwrap_or(first.len().min(other.len()));
        return Err(format!(
            "load {i} lists {} clauses and load 0 {}; the first that differs, #{at}:\n  load 0: {}\n  load {i}: {}",
            other.len(),
            first.len(),
            first.get(at).map_or("(none)", String::as_str),
            other.get(at).map_or("(none)", String::as_str),
        ));
    }
    Ok(())
}

/// The library alone, loaded fresh `LOADS` times in this process: one listing, rule ids in.
/// MEASURED (2026-12-20, one walk backed out at a time, its hash order restored): (a) failed it
/// 6 runs of 6, (b) 8 of 8, (c) 6 of 6.
#[test]
fn every_load_of_the_library_lists_one_kb() {
    let listings: Vec<Vec<String>> = (0..LOADS)
        .map(|_| listing(&crate::common::load_stdlib_kb_prepared(|_| {}).0))
        .collect();
    if let Err(at) = one_listing(&listings) {
        panic!("{LOADS} loads of the same library are not one KB: {at}");
    }
}

/// A later load that derives — an equality for its composites, a flow for its operation — on
/// the library, `LOADS` times: one listing. MEASURED as the row above: (a) failed it 6 runs of
/// 6, (b) 8 of 8, (c) 6 of 6.
#[test]
fn every_later_load_that_derives_lists_one_kb() {
    let listings: Vec<Vec<String>> = (0..LOADS)
        .map(|_| {
            listing(&crate::common::expect_loaded(
                crate::common::try_load_kb_prepared(LATER, |_| {}),
            ))
        })
        .collect();
    if let Err(at) = one_listing(&listings) {
        panic!("{LOADS} loads of the same sources are not one KB: {at}");
    }
}

/// (b) — a sort's constructors in the order they are written. The prelude's are registered at
/// the bootstrap before their files are read, in the files' order: `List`'s `[nil, cons]`,
/// `Option`'s `[none, some]` — where their INTERNING order is `cons, nil` and `some, none`,
/// which is why this order is not the symbols'. MEASURED: (b) backed out failed it 6 runs of 8
/// — it passes only when all three land as written, one load in eight; (a) or (c) backed out
/// pass it, 6 of 6, by design.
#[test]
fn a_sorts_constructors_are_in_the_order_they_are_written() {
    let kb = crate::common::load_stdlib_kb();
    for (sort, written) in [
        ("anthill.prelude.Result", ["ok", "err"]),
        ("anthill.prelude.List", ["nil", "cons"]),
        ("anthill.prelude.Option", ["none", "some"]),
    ] {
        let sym = kb
            .try_resolve_symbol(sort)
            .unwrap_or_else(|| panic!("`{sort}` is declared"));
        let ctors: Vec<&str> = kb
            .constructors_of_sort(sym)
            .into_iter()
            .map(|c| kb.local_name_of(c))
            .collect();
        assert_eq!(
            ctors, written,
            "`{sort}`'s constructors, in the order its file writes them"
        );
    }
}

/// (b), as the ticket found it — `Result`'s derived `NonEq` clause at `T` is numbered before
/// its clause at `E`, as `ok(value: T)` is written before `err(error: E)`. MEASURED: (b) backed
/// out failed it 3 runs of 8, a coin a load; (a) or (c) backed out pass it, 6 of 6, by design —
/// the clause numbers are a scope's own, and its derivations run in a fixed order.
#[test]
fn results_noneq_clause_at_t_is_numbered_before_its_clause_at_e() {
    let kb = crate::common::load_stdlib_kb();
    let relation = kb
        .try_resolve_symbol("anthill.reflect.ProvidesConditionInfo")
        .expect("the condition relation is declared");
    let rows = kb.rules_by_functor(relation);
    let printer = TermPrinter::new(&kb);
    let clause_of = |param: &str| -> i64 {
        let condition = format!("condition: SortView(NonEq, T: {param})");
        let row = rows
            .iter()
            .map(|&rid| printer.print_value(kb.rule_head_value(rid)))
            .find(|head| {
                head.starts_with(
                    "ProvidesConditionInfo(sort_ref: Result, provided: SortView(NonEq,",
                ) && head.contains(&condition)
            })
            .unwrap_or_else(|| panic!("`Result` derives `NonEq` under `NonEq[{param}]`"));
        let n = row
            .split("clause: ")
            .nth(1)
            .expect("a condition row writes its clause");
        n[..n.find(|c: char| !c.is_ascii_digit()).unwrap_or(n.len())]
            .parse()
            .expect("a clause is a number")
    };
    let (at_t, at_e) = (clause_of("T"), clause_of("E"));
    assert!(
        at_t < at_e,
        "`Result`'s `NonEq` clause at `T` is #{at_t} and at `E` #{at_e}: `ok(value: T)` is written first"
    );
}
