//! WI-20261127-V69PS, 077 S3b step 4, as proposal 060's rewrite (WI-20261221-KRBX3) leaves it — what a
//! typed column does with the argument of a call. From step 4 to the rewrite the clause ran the deep
//! `check` of a given value in front of its body, and a `fill` behind it. A call runs no test and no
//! `fill` now: a value that a program or a query writes is tested at load, and a variable gets its
//! values in the rule or the query that holds it.

use crate::common::{
    assert_refused_naming, load_kb_with, pattern_answer_counts, pattern_last_ints, query_pattern_refusals,
    query_pattern_term,
};
use anthill_core::kb::resolve::{ResolveConfig, ResolveStats};
use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace s3b4
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{SortDomain, SortDomainFill, nonvar}

  -- A written domain that lists fewer values than its sort has: `hb` is a `Hue` and not in it.
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[T = Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end
  sort Box[T]
    entity box(v: T)
  end

  -- A clause that commits before its body ends, and a clause beside it.
  rule pick(?b: Box[T = Hue], ?n) :- ?b <=> box(v: ?), !, ?n <=> 1
  rule pick(?b, ?n) :- ?n <=> 2

  -- A body with nothing to enumerate, and one that enumerates a hundred answers.
  fact ten(0)
  fact ten(1)
  fact ten(2)
  fact ten(3)
  fact ten(4)
  fact ten(5)
  fact ten(6)
  fact ten(7)
  fact ten(8)
  fact ten(9)
  rule few(?b: Box[T = Hue], ?n, ?m) :- ?b <=> box(v: ?), ?n <=> 1, ?m <=> 1
  rule many(?b: Box[T = Hue], ?n, ?m) :- ?b <=> box(v: ?), ten(?n), ten(?m)

  -- A written domain whose own `check` holds fewer values than its `fill` lists, and one whose
  -- `check` holds more.
  sort Own
    entity oa
    entity ob
    provides SortDomainFill[T = Own] where
      rule fill(oa) :- true
      rule fill(ob) :- true
      end
    provides SortDomain[T = Own] where
      rule check(?x, ?rest, ?rest) :- ?x <=> oa
    end
  end
  rule ownCol(?x: Own) :- true
  sort Two
    entity ta
    entity tb
    provides SortDomainFill[T = Two] where
      rule fill(ta) :- true
      end
    provides SortDomain[T = Two] where
      rule check(?x, ?rest, ?rest) :- true
    end
  end
  rule twoCol(?x: Two) :- true

  -- Generation: a column at an unbound argument, and a query's typed variable at its type.
  sort Hue3
    entity h1
    entity h2
    entity h3
  end
  rule cl(?l: List[T = Hue3]) :- true
  rule anyL(?l) :- true

  -- A clause that waits on its argument, with a typed column.
  rule late(?x: Hue3) :- nonvar(?x)
end
"#;

fn kb() -> KnowledgeBase {
    load_kb_with(PROGRAM)
}

/// The search of `pattern`, drained up to `max_solutions` (0: all): its definite answers, its
/// answers, and its telemetry.
fn search(kb: &mut KnowledgeBase, pattern: &str, max_solutions: usize) -> (usize, usize, ResolveStats) {
    let goal = query_pattern_term(kb, pattern);
    let config = ResolveConfig {
        max_solutions,
        ..ResolveConfig::default()
    };
    let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &config);
    assert!(!stats.truncated, "`{pattern}` was truncated: {stats:?}");
    (solutions.iter().filter(|s| s.is_definite()).count(), solutions.len(), stats)
}

/// The steps the search of `pattern` takes to its first `n` answers, which it must reach.
fn steps_to(kb: &mut KnowledgeBase, pattern: &str, n: usize) -> i64 {
    let (definite, all, stats) = search(kb, pattern, n);
    assert_eq!((definite, all), (n, n), "`{pattern}` answers {n} definitely");
    stats.steps as i64
}

/// A VALUE ITS DOMAIN LEAVES OUT IS REFUSED WHERE THE CALL IS WRITTEN. `box(v: hb)` is a
/// `Box[T = Hue]`, and `Hue`'s written domain leaves `hb` out: no call passes it, so no body runs on
/// it and no cut commits to a clause that refuses it. `box(v: hr)` is in the domain: the first clause
/// of `pick` commits and answers `1`, and `many` enumerates its hundred answers.
#[test]
fn a_value_its_domain_leaves_out_is_refused_at_the_call() {
    let mut kb = kb();
    let hb = "s3b4.Box.box(v: s3b4.Hue.hb)";
    for query in [format!("s3b4.pick({hb}, ?n)"), format!("s3b4.many({hb}, ?n, ?m)")] {
        let refused = query_pattern_refusals(&mut kb, &query);
        assert_refused_naming(&refused, &["got `hb`, which the `fill` rules of `Hue` leave out"], &query);
    }
    assert_eq!(pattern_last_ints(&mut kb, "s3b4.pick(s3b4.Box.box(v: s3b4.Hue.hr), ?n)"), vec![1], "`hr`");
    assert_eq!(
        pattern_answer_counts(&mut kb, "s3b4.many(s3b4.Box.box(v: s3b4.Hue.hr), ?n, ?m)"),
        (100, 100),
        "`many` at `hr`",
    );
}

/// A BLOCK'S OWN `check` IS THE TEST OF A WRITTEN VALUE. `Own`'s block lists `oa` and `ob` in its
/// `fill`, and its own `check` holds `oa` alone: `ownCol(ob)` is refused, and `ownCol(oa)` answers.
/// The variable GENERATES with the block's `fill`: `ownCol(?x)` answers `oa` and `ob`.
/// Decided with the user (2026-12-11): a given value is tested with the block's `check` and a
/// variable gets its values from its `fill`, so the two should agree.
#[test]
fn a_blocks_own_check_is_the_test_of_a_written_value() {
    let mut kb = kb();
    let refused = query_pattern_refusals(&mut kb, "s3b4.ownCol(s3b4.Own.ob)");
    assert_refused_naming(&refused, &["got `ob`, which the `check` of `Own` refuses"], "`ob`");
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.ownCol(s3b4.Own.oa)"), (1, 1), "`oa`");
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.ownCol(?x)"), (2, 2), "the `fill` generates `oa` and `ob`");
}

/// A COMPLETE VALUE RUNS NO FILL. `Two`'s block lists `ta` in its `fill`, and its own `check`
/// holds every `Two`: `twoCol(tb)` runs the `check`, which holds, and no fill, and answers once.
/// Before step 4 the fill refuted `tb`. Decided with the user (2026-12-11): the fill after the
/// body only walks again a value that is complete when the call starts. The column generates
/// with the `fill`: `twoCol(?x)` answers `ta` alone.
/// FAILS under B (a complete value keeps its fill: no answer for `tb`) and K (the same).
#[test]
fn a_complete_value_runs_no_fill() {
    let mut kb = kb();
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.twoCol(s3b4.Two.tb)"), (1, 1), "`tb`");
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.twoCol(s3b4.Two.ta)"), (1, 1), "`ta`");
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.twoCol(?x)"), (1, 1), "the `fill` generates `ta`");
}

/// A VALUE WITH AN UNBOUND PART KEEPS ITS FILL. `[?a, h2]` is walked by the `check`, which waits
/// on `?a`, and the fill after the body generates `?a`: three answers, each definite.
/// FAILS under G (a value with an unbound part runs no fill: one answer, the `check` waiting on
/// `?a`).
#[test]
fn a_value_with_an_unbound_part_keeps_its_fill() {
    let mut kb = kb();
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.cl([?a, s3b4.Hue3.h2])"), (3, 3), "`?a` is generated");
}

/// A QUERY THAT WRITES THE TYPE THE COLUMN HAS ADDS NO TEST: `cl(?l: List[T = Hue3])`, over `cl(?l:
/// List[T = Hue3])`, costs to its first `n` answers what `cl(?l)` costs, for the values that the
/// `fill` gives are proven. CONTROL: `anyL(?l)` writes no type, so the query `anyL(?l: List[T = Hue3])`
/// tests each value, and costs more.
#[test]
fn a_query_at_the_columns_own_type_adds_no_test() {
    let mut kb = kb();
    let list = "anthill.prelude.List[T = s3b4.Hue3]";
    for n in [1, 10, 40] {
        let plain = steps_to(&mut kb, "s3b4.cl(?l)", n);
        assert_eq!(steps_to(&mut kb, &format!("s3b4.cl(?l: {list})"), n), plain, "{n}");
        assert!(steps_to(&mut kb, &format!("s3b4.anyL(?l: {list})"), n) > plain, "{n}");
    }
}

/// A CLAUSE THAT WAITS ON ITS ARGUMENT RUNS WITH EACH VALUE that the query's `fill` gives it: `late(?x)`
/// waits on `?x` (`nonvar`), and answers once for each `Hue3`.
#[test]
fn a_waiting_clause_runs_with_each_value_of_the_fill() {
    let mut kb = kb();
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.late(?x)"), (3, 3));
}
