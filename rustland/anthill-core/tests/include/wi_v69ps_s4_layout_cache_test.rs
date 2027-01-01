//! WI-20261127-V69PS, proposal 077 stage S4, after step 6 — THE LAYOUT OF A `SortDomain`
//! PROVIDER IS COMPUTED ONCE, AND KEPT (`fill_derive::DomainLayoutCache`;
//! `docs/design/077-s4-plan.md`, section 14). The user, 2026-12-25: "we can have cache, but it
//! should be cache, not parrallel source of truth".
//!
//! Step 6 deleted the table of domains, and with it the copy of each sort's layout: where a
//! provider holds the providers of its sort's parameters is computed where it is asked
//! (`fill_derive::domain_layout`). One kind of goal asks while the search runs: since proposal
//! 077.1 stage 3, a goal that selects facts by a type its rule's `SortDomain` names (`FH[E = (A) ->
//! Int64].fh(…)`); until it, a test of a value against a function type, three times a test for
//! `(Int64) -> Int64`, which the runs named below measured. In a release build one
//! computation is 0.13 to 0.44 µs and one read of a kept layout 0.01 to 0.03 (MEASURED
//! 2026-12-25, 14.3 of the plan). So the computation's answer is kept, by sort.
//!
//! WHAT MAKES IT A CACHE: one function fills it, with its own answer, and in a build with debug
//! assertions every use of a kept layout computes it again and compares. The suites run such a
//! build, so every kept layout that any test uses is compared. It is forgotten with the
//! requirement chains that a layout is read off (`KnowledgeBase::invalidate_requires_chain_cache`),
//! and a kept layout is read only under the counts of the name table that it was kept at. A copy
//! of the KB starts with none kept, as it starts with no requirement chain kept.
//!
//! BACK-OUTS, measured 2026-12-25 (`docs/measurements/077-s4/cache/backouts.py`, `backouts.txt`),
//! each a temporary mutation in one optimized build with debug assertions, over the four rows
//! here, the unit test of the cache (`kb::fill_derive::layout_cache_tests`), the 524 tests of the
//! domains (`wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`, `wi_yfd7f`,
//! `wi_rah0z`, `wi_shed7`, `wi_09e6m`, `wi_80zv8`, `wi_hwd8a`) and the 17 of `wi_4zrtg`: 546.
//! Each row names the axes that fail it, and passes under every axis it does not name.
//!
//! The row of a function type asked for fifty TESTS then, and asks for fifty goals over facts
//! since proposal 077.1 stage 3; its axis, [K], was measured again there (2026-12-29).
//!
//! | axis | the mutation | what fails |
//! |---|---|---|
//! | [K] | `fill_derive::domain_layout` never reads a kept layout | [`fifty_goals_at_a_function_type_compute_a_layout_once`], and the control of [`a_copy_of_the_kb_starts_with_no_layout_kept`] |
//! | [F] | `KnowledgeBase::invalidate_requires_chain_cache` does not forget the kept layouts | [`a_later_load_that_adds_a_requirement_finds_no_layout_kept`] |
//! | [S] | `DomainLayoutCache::read_under` compares nothing: a layout is read under any counts of the name table | the unit test |
//! | [F+S] | both: nothing is ever forgotten | the two rows of a later load, and the unit test |
//! | [P] | `KnowledgeBase::deep_clone` copies the kept layouts | [`a_copy_of_the_kb_starts_with_no_layout_kept`] |
//! | [C] | no use of a kept layout is compared with its computation | nothing, and nothing should: no kept layout is stale |
//! | [F+C] | | [`a_later_load_that_adds_a_requirement_finds_no_layout_kept`], by its own assertion |
//! | [F+S+C] | | the two rows of a later load, by their own assertions, and the unit test |
//!
//! THE 541 OTHER TESTS PASS UNDER EVERY AXIS: inside one load, and in the searches after it, no
//! layout changes once it is computed. The forgetting is for a later load that changes a sort of
//! an earlier one, and the two rows here that do it declare the sort AGAIN, for which no error is
//! reported today (`docs/design/077-s4-plan.md` 13.4, finding 9: named, and not built). It is the
//! one way known to change a layout after a search has read it.

use super::wi_v69ps_s4_goal_over_parameter_test::all;
use crate::common::{load_in_a_later_call, load_kb_with, rendered_load_errors, shown_pattern_rows};
use anthill_core::kb::KnowledgeBase;
use anthill_core::kb::load::LoadOptions;

/// Fifty facts that each hold a function value, and one rule that asks for each of them by its
/// type, `(A) -> Int64` at `Int64`.
fn fifty_function_values() -> String {
    let facts: String = (0..50).map(|k| format!("  fact fh(t: {k}, h: inc)\n  fact key({k})\n")).collect();
    format!(
        "namespace lc1\n  import anthill.prelude.{{Int64}}\n  import anthill.reflect.{{SortDomain}}\n\n  \
         operation inc(x: Int64) -> Int64 = x + 1\n  \
         sort FH[E]\n    entity fh(t: Int64, h: E)\n  end\n{facts}  \
         sort Sel[A]\n    rule at(?t: Int64) :- SortDomain[A], FH[E = (A) -> Int64].fh(t: ?t)\n  end\n  \
         rule checkF(?t: Int64) :- key(?t), Sel[Int64].at(?t)\nend\n"
    )
}

/// THE CAPABILITY. Fifty goals that select a fact by the type `(A) -> Int64` read `A` off the
/// provider of `Int64`, at least 50 reads of its layout: at most two layouts are computed, and a
/// second search computes none.
///
/// Fails under [K]: at least 50 computed by each search. Passes under [F], [S] and [C], by design:
/// nothing here changes a layout.
#[test]
fn fifty_goals_at_a_function_type_compute_a_layout_once() {
    let mut kb = load_kb_with(&fifty_function_values());
    let at_start = KnowledgeBase::domain_layouts_computed_by_this_thread();
    assert_eq!(all(&mut kb, "lc1.checkF(?t)").len(), 50);
    let after_first = KnowledgeBase::domain_layouts_computed_by_this_thread();
    assert!(
        after_first - at_start <= 2,
        "the first search computed {} layouts for 50 goals at one type",
        after_first - at_start,
    );

    assert_eq!(all(&mut kb, "lc1.checkF(?t)").len(), 50);
    assert_eq!(
        KnowledgeBase::domain_layouts_computed_by_this_thread() - after_first,
        0,
        "the second search computed a layout that the first kept",
    );
}

/// `Pair` has one type parameter, and a fact that holds a function over `Pair[Colour]` is selected
/// by its type.
const A_PAIR_AND_A_FUNCTION_OVER_IT: &str = r#"
namespace lc2
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort Pair
    sort A = ?
    entity pair(a: A)
  end

  operation size(p: Pair[Colour]) -> Int64 = 1
  sort FH[E]
    entity fh(t: Int64, h: E)
  end
  fact fh(t: 1, h: size)
  sort Sel[A]
    rule at(?t: Int64) :- SortDomain[A], FH[E = (A) -> Int64].fh(t: ?t)
  end
  rule checkP(?t: Int64) :- Sel[Pair[Colour]].at(?t)
end
"#;

/// A later load declares `Pair` again, with a type parameter of its own. No error is reported
/// for it (`docs/design/077-s4-plan.md` 13.4, finding 9: named, and not built), and `Pair` then
/// has two type parameters.
const THE_PAIR_AGAIN_WITH_A_PARAMETER_OF_ITS_OWN: &str = r#"
namespace lc2
  sort Pair
    sort B = ?
    entity other(b: B)
  end
end
"#;

fn later(kb: &mut KnowledgeBase, source: &str) {
    let errors = load_in_a_later_call(kb, source, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    assert!(errors.is_empty(), "{errors:#?}");
}

/// Where a `SortDomain` provider of `sort` holds its first condition, and the type parameters
/// its conditions are of — read as the search reads the layout, so a kept one is what answers.
fn layout(kb: &mut KnowledgeBase, sort: &str) -> (usize, Vec<String>) {
    let sym = kb.try_resolve_symbol(sort).unwrap_or_else(|| panic!("`{sort}` is declared"));
    let (first, conditions) = kb.sort_domain_provider_layout(sym).unwrap_or_else(|| panic!("`{sort}` has a domain"));
    (first, conditions.into_iter().map(|p| kb.qualified_name_of(p).to_string()).collect())
}

/// THE FORGETTING. A search keeps `Pair`'s layout, and a later load then gives `Pair` a second
/// type parameter: after it the layout is the one that the declarations give now, and the
/// search answers what it answers in a KB where nothing was kept before the later load.
///
/// Fails under [F+S], where nothing is ever forgotten: the layout that the search kept is used
/// after the later load, and its comparison with the computation stops the test. Fails under
/// [F+S+C] too, where nothing compares: the parameters read after the later load are the one of
/// before it. PASSES UNDER [F] ALONE AND UNDER [S] ALONE, by design: the later load registers a
/// type parameter, which moves a count of the name table, and it forgets the requirement chains;
/// either one empties the cache. Passes under [K]: a layout that is never read is never stale.
#[test]
fn a_later_load_that_changes_a_layout_finds_none_kept() {
    let mut kb = load_kb_with(A_PAIR_AND_A_FUNCTION_OVER_IT);
    // The search reads `Pair`'s layout, so it is kept when the later load starts.
    assert_eq!(all(&mut kb, "lc2.checkP(?t)"), ["1"]);
    assert_eq!(layout(&mut kb, "lc2.Pair"), (1, vec!["lc2.Pair.A".to_string()]));

    later(&mut kb, THE_PAIR_AGAIN_WITH_A_PARAMETER_OF_ITS_OWN);
    assert_eq!(
        layout(&mut kb, "lc2.Pair"),
        (1, vec!["lc2.Pair.A".to_string(), "lc2.Pair.B".to_string()]),
        "the layout read after the later load is the one kept before it",
    );
    // What the goal answers once `Pair[Colour]` leaves a parameter unwritten is not this row's
    // to say: only that it is what a KB answers where nothing was kept.
    let answers = shown_pattern_rows(&mut kb, "lc2.checkP(?t)");

    // THE CONTROL: the same two loads, and no search between them.
    let mut nothing_kept = load_kb_with(A_PAIR_AND_A_FUNCTION_OVER_IT);
    later(&mut nothing_kept, THE_PAIR_AGAIN_WITH_A_PARAMETER_OF_ITS_OWN);
    assert_eq!(answers, shown_pattern_rows(&mut nothing_kept, "lc2.checkP(?t)"));
}

/// `Mark` has no type parameter and no requirement, and a fact that holds a function over it is
/// selected by its type.
const A_MARK_AND_A_FUNCTION_OVER_IT: &str = r#"
namespace lc3
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort Mark
    entity mark(c: Colour)
  end

  operation weight(m: Mark) -> Int64 = 1
  sort FH[E]
    entity fh(t: Int64, h: E)
  end
  fact fh(t: 1, h: weight)
  sort Sel[A]
    rule at(?t: Int64) :- SortDomain[A], FH[E = (A) -> Int64].fh(t: ?t)
  end
  rule checkM(?t: Int64) :- Sel[Mark].at(?t)
end
"#;

/// A later load declares `Mark` again, with a requirement and no type parameter: no name moves
/// and no type parameter is registered.
const THE_MARK_AGAIN_WITH_A_REQUIREMENT: &str = r#"
namespace lc3
  import anthill.prelude.{WeakOrd}

  sort Mark
    requires WeakOrd[Colour]
    entity other
  end
end
"#;

/// THE FORGETTING WITH THE REQUIREMENT CHAINS. A search keeps `Mark`'s layout, and a later load
/// then gives `Mark` a requirement: a provider of `Mark`'s `SortDomain` holds the requirement's
/// provider first, so its conditions start one place further on.
///
/// Fails under [F]: the kept layout is used after the later load, and its comparison with the
/// computation stops the test; under [F+C], where nothing compares, the conditions still start
/// at 1. Passes under [S] alone, by design: no count of the name table moves here, so the counts
/// are not what forgets this layout. Passes under [K].
#[test]
fn a_later_load_that_adds_a_requirement_finds_no_layout_kept() {
    let mut kb = load_kb_with(A_MARK_AND_A_FUNCTION_OVER_IT);
    assert_eq!(all(&mut kb, "lc3.checkM(?t)"), ["1"]);
    assert_eq!(layout(&mut kb, "lc3.Mark"), (1, vec![]));

    later(&mut kb, THE_MARK_AGAIN_WITH_A_REQUIREMENT);
    assert_eq!(layout(&mut kb, "lc3.Mark"), (2, vec![]));
}

/// A COPY OF THE KB STARTS WITH NO LAYOUT KEPT (`KnowledgeBase::deep_clone`). The requirement
/// chains that a layout is computed from start empty in a copy, and a kept layout is as new as
/// its chains; found by `/code-review`, 2026-12-25. The layout is asked here by the inspector
/// and not by a search: a KB that has answered a query through these helpers is not copied.
///
/// Fails under [P], where the copy takes the kept layouts: the copy computes none. Passes under
/// every other axis but [K], under which the original computes its layout again.
#[test]
fn a_copy_of_the_kb_starts_with_no_layout_kept() {
    let computed = KnowledgeBase::domain_layouts_computed_by_this_thread;
    let mut kb = load_kb_with(A_PAIR_AND_A_FUNCTION_OVER_IT);
    let expected = (1, vec!["lc2.Pair.A".to_string()]);
    assert_eq!(layout(&mut kb, "lc2.Pair"), expected);

    let mut copy = kb.deep_clone().expect("a KB that a load has left can be copied");
    let before = computed();
    assert_eq!(layout(&mut copy, "lc2.Pair"), expected);
    assert_eq!(computed() - before, 1, "the copy computes the layout: it took none");

    // THE CONTROL: the original still has its own.
    let before = computed();
    assert_eq!(layout(&mut kb, "lc2.Pair"), expected);
    assert_eq!(computed() - before, 0);
}
