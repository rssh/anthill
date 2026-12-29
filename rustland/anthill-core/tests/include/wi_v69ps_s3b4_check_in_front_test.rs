//! WI-20261127-V69PS, 077 S3b step 4 (proposal 077 §9, question 8, amended with the user
//! 2026-12-11) — a typed column's test in front of the body is the deep `check`, at a call that
//! is not trusted. Both tests stand in front of the body, HEAD's shallow guard and the `check`,
//! and the clause runs what its argument asks for when it opens:
//!
//! - a TRUSTED call runs neither test, nor the fill (step 3, unchanged);
//! - a value runs the `check`, which walks it whole, and the fill after the body;
//! - a COMPLETE (ground) value runs the `check` and no fill, which would walk it again;
//! - an UNBOUND variable runs the guard, which waits, and the fill, which generates: the `check`
//!   could only wait, and would walk again each value the fill generates.
//!
//! A query's typed variable keeps the guard. Each row names the back-out switches that fail it
//! (`docs/measurements/077-s3b/s3b4-backouts.py`; the table is in
//! `docs/design/077-s3b-check-member.md`, "S3b.4 — back-outs"). The cost of a bound value's `check`
//! (A, R), the trusted call's (T) and the emitter's names (N) are measured by rows of other files:
//! YR3N7's, 0WT09's, YFD7F's and FHEEK's.

use crate::common::{load_kb_with, pattern_answer_counts, pattern_last_ints, query_pattern_term};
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
      rule check(?x) :- ?x <=> oa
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
      rule check(?x) :- true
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

/// A VALUE ITS DOMAIN LEAVES OUT IS REFUSED BEFORE THE BODY RUNS. `box(v: hb)` is a
/// `Box[T = Hue]`, and `Hue`'s written domain leaves `hb` out. HEAD's guard reads only the
/// value's outer type, so `pick`'s first clause ran its body: the cut committed to the clause,
/// and the fill after it refuted the value, too late for the second clause. The `check` in front
/// refuses it first, and the second clause answers `2`. `box(v: hr)` is in the domain: the first
/// clause commits and answers `1`.
/// FAILS under K (step 4 backed out: no answer for `hb`).
#[test]
fn a_value_its_domain_leaves_out_is_refused_before_the_body() {
    let mut kb = kb();
    assert_eq!(pattern_last_ints(&mut kb, "s3b4.pick(s3b4.Box.box(v: s3b4.Hue.hb), ?n)"), vec![2], "`hb`");
    assert_eq!(pattern_last_ints(&mut kb, "s3b4.pick(s3b4.Box.box(v: s3b4.Hue.hr), ?n)"), vec![1], "`hr`");
}

/// THE BODY DOES NOT RUN ON SUCH A VALUE. `many`'s body enumerates a hundred answers and `few`'s
/// none: at `box(v: hb)` both answer nothing, at the same cost, since neither body runs. At
/// `box(v: hr)` `many` answers a hundred times.
/// FAILS under K: `many`'s body enumerates its hundred answers, and the fill refutes each.
#[test]
fn the_body_does_not_run_on_a_value_its_domain_leaves_out() {
    let mut kb = kb();
    let hb = |rel: &str| format!("s3b4.{rel}(s3b4.Box.box(v: s3b4.Hue.hb), ?n, ?m)");
    let (few, many) = (search(&mut kb, &hb("few"), 0), search(&mut kb, &hb("many"), 0));
    assert_eq!((few.0, few.1, many.0, many.1), (0, 0, 0, 0), "neither answers at `hb`");
    assert_eq!(many.2.steps, few.2.steps, "`many` costs what `few` costs at `hb`");
    assert_eq!(
        pattern_answer_counts(&mut kb, "s3b4.many(s3b4.Box.box(v: s3b4.Hue.hr), ?n, ?m)"),
        (100, 100),
        "`many` at `hr`",
    );
}

/// A BLOCK'S OWN `check` IS THE TEST IN FRONT. `Own`'s block lists `oa` and `ob` in its `fill`,
/// and its own `check` holds `oa` alone: `ownCol(ob)` runs that `check`, and answers nothing.
/// Before step 4 the guard passed `ob` and the fill held it. `ownCol(oa)` answers. And the column
/// GENERATES with the block's `fill`, behind the guard: `ownCol(?x)` answers `oa` and `ob`.
/// Decided with the user (2026-12-11): a typed column tests a given value with the block's
/// `check` and generates with its `fill`, so the two should agree.
/// FAILS under K (`ownCol(ob)` answers once) and S (`ownCol(?x)` answers `oa` alone: the `check`
/// woken behind the fill refutes `ob`).
#[test]
fn a_blocks_own_check_is_the_test_in_front() {
    let mut kb = kb();
    assert_eq!(pattern_answer_counts(&mut kb, "s3b4.ownCol(s3b4.Own.ob)"), (0, 0), "`ob`");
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

/// AN UNBOUND ARGUMENT RUNS THE GUARD IN FRONT, and the fill generates: `cl(?l)` runs the tests
/// a query's typed variable at its type runs (`anyL(?l: List[T = Hue3])`, whose test in front is
/// the guard: decided with the user, 2026-12-11), and costs, to its first `n` answers, what the
/// query costs but for a constant, the query's own goals. The `check` in front would wait, and
/// walk again each value the fill generates.
/// FAILS under S (an unbound argument runs the `check`: `cl` costs 16 / 261 / 931, the query
/// 11 / 98 / 347). A query's typed variable that ran the `check` would fail it too: the
/// prototype's did, and cost 22 / 267 / 937 (measured, not kept).
#[test]
fn an_unbound_argument_runs_the_guard_in_front() {
    let mut kb = kb();
    let typed = "s3b4.anyL(?l: anthill.prelude.List[T = s3b4.Hue3])";
    let cost = |kb: &mut KnowledgeBase, n: usize| (steps_to(kb, "s3b4.cl(?l)", n), steps_to(kb, typed, n));
    let (c1, q1) = cost(&mut kb, 1);
    let (c10, q10) = cost(&mut kb, 10);
    let (c40, q40) = cost(&mut kb, 40);
    assert_eq!(
        (q10 - c10, q40 - c40),
        (q1 - c1, q1 - c1),
        "one cost but for a constant: `cl` {c1} {c10} {c40}, the query {q1} {q10} {q40}",
    );
}

/// A WAITING ANSWER PRINTS THE TEST THE CLAUSE RUNS. `late(?x)` waits on `?x` (`nonvar`), and its
/// answer is the clause's body, opened again for the residual: both of the column's tests stand in
/// the stored body, and the residual keeps what the open keeps at an unbound argument, the guard.
/// FAILS under W (the residual prints the `check` beside the guard) and S (the `check` in place
/// of the guard).
#[test]
fn a_waiting_answer_prints_the_test_the_clause_runs() {
    let mut kb = kb();
    let goal = query_pattern_term(&mut kb, "s3b4.late(?x)");
    let sols = kb.resolve_typed(&goal, &ResolveConfig::default());
    assert_eq!(sols.len(), 1, "one waiting answer");
    let printer = anthill_core::persistence::print::TermPrinter::new(&kb);
    let residual: Vec<String> = sols[0].residual.iter().map(|v| printer.print_value(v)).collect();
    assert_eq!(
        residual,
        ["__domain_guard(?x, Hue3)", "nonvar(?x)", "apply_domain(?_, ?x, Dictionary(Dictionary(impl: Hue3), impl: Hue3))"],
        "the guard, the body and the fill",
    );
}
