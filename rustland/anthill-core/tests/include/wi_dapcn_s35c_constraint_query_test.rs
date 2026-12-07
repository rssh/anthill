//! 077 S3.5c (WI-20261127-DAPCN) — A QUANTIFIED CONSTRAINT IS ONE QUERY (kernel-language §6.2).
//!
//! Its goals, the condition's and then the body's, are typed together at load, as a written
//! query is, and held besides to what a rule body's goals are held to. The guard runs the goals
//! this typing gave; no clause holds them (decided by the user, 2026-12-06, "Query, no
//! container"). These rows drive the checks a rule body's goals get that the constraint's lost
//! with its clause, each restored, and what the guard does where the typing is not there: before
//! any typer run, and under a constraint whose goals were refused.
//!
//! BACK-OUTS, measured over `wi_tests` (one switch each; the design doc's "S3.5c — built"):
//!   * [L6] the walk's contradiction is not refused: [`one_variable_at_two_declared_types_is_refused`].
//!   * [L10] a goal's argument that does not fit its column is not refused:
//!     [`an_argument_that_does_not_fit_its_column_is_refused`].
//!   * [L11] a `===` / `!==` goal's two sides are not compared, and [L2] a constraint's findings
//!     are kept as a query's are: [`a_comparison_of_two_sides_at_types_that_do_not_meet_is_refused`].
//!   * [L8] a refused constraint's guard holds: [`a_fact_under_a_refused_constraint_is_rejected`].
//!   * A refused constraint left out of later typer runs (the review's back-out, measured on its
//!     row): [`a_later_load_is_refused_for_a_constraint_an_earlier_one_refused`].
//!   * [L9] a guard with no typing yet types its goals where it runs:
//!     [`a_guard_checked_before_any_typer_run_has_no_goals`].
//!   * [Q] a constraint's guard runs its goals untyped, lowered as before: the two guard rows,
//!     [`a_fact_under_a_refused_constraint_is_rejected`] and
//!     [`a_guard_checked_before_any_typer_run_has_no_goals`].
//!
//! The controls pass under each, by design: each rule twin is refused by the rule's own typing,
//! a fact under a constraint that loads is admitted, and the guard checked after the typer holds.

use anthill_core::kb::typing::type_check_sorts_typed;
use anthill_core::kb::{ClauseKind, ClauseLabel, GuardCheck, GuardSource, KnowledgeBase};

use crate::common::{load_errors_of, load_kb_with, load_outcome, load_stdlib_kb_untyped};

/// `holder`'s facts stand at two instances of `Wrap`. `isInt` and `isColour` each fix the
/// instance. `num` and `name` are facts at two declared types.
const PROGRAM: &str = r#"namespace s35cq
  import anthill.prelude.{Int64, String}
  sort Colour
    entity red
    entity green
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  sort Holder[E]
    entity holder(h: Wrap[T = E])
  end
  import s35cq.Colour.{red, green}
  import s35cq.Wrap.{wrap}
  import s35cq.Holder.{holder}
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))
  rule isInt(?x: Wrap[T = Int64]) :- holder(h: ?x)
  rule isColour(?x: Wrap[T = Colour]) :- holder(h: ?x)
  entity num(v: Int64)
  entity name(s: String)
  fact num(v: 1)
  fact name(s: "a")
"#;

/// [`PROGRAM`] with `extra` inside its namespace.
fn with(extra: &str) -> String {
    format!("{PROGRAM}{extra}end\n")
}

/// The check of the program's one guard. The KB holds no other: the standard library's one
/// constraint is a denial, and a denial registers no guard (§6.2).
fn the_check(kb: &mut KnowledgeBase) -> GuardCheck {
    assert_eq!(kb.guard_count(), 1, "the program's constraint is the KB's one guard");
    let mut checks = kb.check_all_guards();
    assert_eq!(checks.len(), 1, "one guard, one check: {checks:?}");
    checks.pop().expect("one check")
}

/// ONE VARIABLE AT TWO DECLARED TYPES IS REFUSED. `forall ?x: num(v: ?x) -: name(s: ?x)` puts
/// `?x` at `num`'s `Int64` and at `name`'s `String`: the constraint is refused at load, named, as
/// a rule whose declared positions disagree is (068-implementation §6.2, decision 3). The
/// control: the rule twin, `clashR(?x) :- num(v: ?x), name(s: ?x)`, is refused the same way by
/// its own typing.
///
/// Fails under [L6]: the walk's contradiction is not refused, and the constraint loads, its guard
/// violated. The control passes under it.
#[test]
fn one_variable_at_two_declared_types_is_refused() {
    let constraint = load_errors_of(&with("  constraint clash: forall ?x: num(v: ?x) -: name(s: ?x)\n"));
    assert!(
        constraint
            .iter()
            .any(|e| e.contains("clash.goals (constraint)") && e.contains("contradictory variable types")),
        "the constraint is refused, named: {constraint:?}"
    );
    let rule = load_errors_of(&with("  rule clashR(?x) :- num(v: ?x), name(s: ?x)\n"));
    assert!(
        rule.iter().any(|e| e.contains("contradictory variable types")),
        "the rule twin is refused so: {rule:?}"
    );
}

/// AN ARGUMENT THAT DOES NOT FIT ITS COLUMN IS REFUSED. In `forall ?x: isInt(?x) -: isColour(?x)`,
/// `isInt`'s column puts `?x` at `Wrap[T = Int64]`, and `isColour`'s column takes a `Wrap[T =
/// Colour]`: the constraint is refused at load, at the argument, in the words a rule's misfit
/// gets. The control: the rule twin, `clashR(?x) :- isInt(?x), isColour(?x)`, is refused with
/// the same words. Until the constraint's goals were typed as one query, its `⊥ :- …` clause was
/// typed as a rule and refused so; typed as a query, the misfit typed nothing, and the constraint
/// loaded and was violated by `wrap(1)` (MEASURED, before this was refused).
///
/// Fails under [L10]: the constraint loads, its guard violated. The control passes under it.
#[test]
fn an_argument_that_does_not_fit_its_column_is_refused() {
    let words = "type mismatch in isColour._1 (rule-column): expected Wrap[T = Colour], got Wrap[T = Int64]";
    let constraint = load_errors_of(&with("  constraint clash: forall ?x: isInt(?x) -: isColour(?x)\n"));
    assert!(constraint.iter().any(|e| e.contains(words)), "the constraint is refused: {constraint:?}");
    let rule = load_errors_of(&with("  rule clashR(?x) :- isInt(?x), isColour(?x)\n"));
    assert!(rule.iter().any(|e| e.contains(words)), "the rule twin is refused so: {rule:?}");
}

/// A COMPARISON OF TWO SIDES AT TYPES THAT DO NOT MEET IS REFUSED. In `forall ?x: num(v: ?x) -:
/// ?x === "a"`, `?x` is at `num`'s `Int64` and the other side is a `String`: the constraint is
/// refused, as a relational clause's `===` is (WI-20261124-YFD7F S0), and so is the `!==` form.
/// The control: the rule twin, `sameR(?x) :- num(v: ?x), ?x === "a"`, is refused with the same
/// words. Typed as a query, the sides were not compared: `===` loaded and was violated by
/// `num(v: 1)`, and `!==` loaded and held (MEASURED, before this was refused).
///
/// Fails under [L11] and [L2]. The control passes under each.
#[test]
fn a_comparison_of_two_sides_at_types_that_do_not_meet_is_refused() {
    for (connective, callee) in [("===", "struct_eq"), ("!==", "struct_neq")] {
        let errors = load_errors_of(&with(&format!("  constraint sameC: forall ?x: num(v: ?x) -: ?x {connective} \"a\"\n")));
        let words = format!("type mismatch in {callee}.b (op-arg): expected Int64, got String");
        assert!(errors.iter().any(|e| e.contains(&words)), "`{connective}` is refused: {errors:?}");
    }
    let rule = load_errors_of(&with("  rule sameR(?x) :- num(v: ?x), ?x === \"a\"\n"));
    let words = "type mismatch in struct_eq.b (op-arg): expected Int64, got String";
    assert!(rule.iter().any(|e| e.contains(words)), "the rule twin is refused so: {rule:?}");
}

/// A GUARD CHECKED BEFORE ANY TYPER RUN HAS NO GOALS TO RUN. A load that stops before its typer
/// (`LoadOptions::run_typer`) registers the constraint, and its goals are not typed yet. Checked
/// by hand then, the guard says so, loudly, where it would run goals no typing gave. Once the
/// typer has run, the same guard holds: `holder`'s `wrap(1)` is an `isInt`.
///
/// Fails under [L9]: a guard with no typing types its goals where it runs, and holds at the first
/// check. The check after the typer passes under it. Fails under [Q] too: the guard lowers its
/// goals, and holds.
#[test]
fn a_guard_checked_before_any_typer_run_has_no_goals() {
    let (mut kb, result) = load_stdlib_kb_untyped(&with("  constraint someInt: some ?x: isInt(?x) -: true\n"));
    match the_check(&mut kb) {
        GuardCheck::Unsupported(GuardSource::Written { label, .. }, detail) => {
            assert_eq!(label, "someInt");
            assert!(detail.contains("its goals are not typed"), "the guard says its goals are not typed: {detail}");
        }
        other => panic!("before the typer, the guard runs nothing: {other:?}"),
    }
    let errors = type_check_sorts_typed(&mut kb, result.loaded());
    assert!(errors.is_empty(), "the program types: {errors:?}");
    assert_eq!(the_check(&mut kb), GuardCheck::Holds, "typed, it holds");
}

/// `holder(h: wrap(v: 2))`, a fact at `Wrap[T = Int64]`, asserted under the guards it triggers;
/// whether it was admitted.
fn admitted(kb: &mut KnowledgeBase) -> bool {
    let goal = crate::common::query_pattern(kb, "s35cq.Holder.holder(h: s35cq.Wrap.wrap(v: 2))");
    let fact = anthill_core::kb::node_occurrence::value_to_term(kb, &anthill_core::eval::Value::Node(goal))
        .expect("a pattern has a term");
    let trigger = kb.try_resolve_symbol("s35cq.Holder").expect("`Holder`");
    let domain = kb.try_resolve_symbol("s35cq").expect("the namespace");
    kb.assert_checked(fact, ClauseKind::Fact, trigger, domain, None, ClauseLabel::Runtime)
        .is_some()
}

/// A FACT UNDER A REFUSED CONSTRAINT IS REJECTED. `forall ?h: holder(h: ?h) -: true` leaves
/// `Holder`'s `E` open, and the load refuses it (§9 item 2). The KB the refused load left still
/// holds the guard. A `holder` fact asserted under it is rejected: the guard cannot confirm the
/// fact keeps an invariant whose goals were refused. The control: under `forall ?h: holder(h:
/// ?h) -: isInt(?h)`, which loads, the same fact is admitted.
///
/// Fails under [L8]: the refused constraint's guard holds, and the fact is admitted. The
/// control passes under it. Fails under [Q] too: the guard lowers its goals, and holds.
#[test]
fn a_fact_under_a_refused_constraint_is_rejected() {
    let (mut refused, errors) =
        load_outcome(&with("  constraint openH: forall ?h: holder(h: ?h) -: true\n")).kb_and_errors();
    let rendered: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
    assert!(
        rendered
            .iter()
            .any(|e| e.contains("this goal over `holder`'s facts leaves its type open") && e.contains("its `E`")),
        "the constraint is refused at load: {rendered:?}"
    );
    assert!(!admitted(&mut refused), "a fact under the refused constraint is rejected");
    let mut loaded = load_kb_with(&with("  constraint intH: forall ?h: holder(h: ?h) -: isInt(?h)\n"));
    assert!(admitted(&mut loaded), "a fact under a constraint that loads is admitted");
}

/// A LATER LOAD IS REFUSED FOR A CONSTRAINT AN EARLIER ONE REFUSED. The typer types a
/// constraint's goals at each load, as a rule body's: one refused and left as it was is refused
/// again, never skipped in silence, and a later load is not told it holds. The control: a later
/// load into a KB whose constraint loaded is clean.
///
/// Fails with the refused constraint left out of the typer's later runs (the review's back-out,
/// 077 S3.5c): the later load loads clean. The control passes either way.
#[test]
fn a_later_load_is_refused_for_a_constraint_an_earlier_one_refused() {
    let words = "this goal over `holder`'s facts leaves its type open";
    let later = "namespace s35cq.later\n  rule later_one(1)\nend\n";
    let (mut refused, errors) =
        load_outcome(&with("  constraint openH: forall ?h: holder(h: ?h) -: true\n")).kb_and_errors();
    assert!(
        errors.iter().any(|e| e.to_string().contains(words)),
        "the first load refuses the constraint: {errors:?}"
    );
    let again = crate::common::load_in_a_later_call(&mut refused, later, Default::default())
        .expect_err("the later load is refused for the constraint");
    assert!(
        again.iter().any(|e| e.to_string().contains(words)),
        "the later load names the constraint's refusal: {again:?}"
    );
    let mut loaded = load_kb_with(&with("  constraint intH: forall ?h: holder(h: ?h) -: isInt(?h)\n"));
    crate::common::load_in_a_later_call(&mut loaded, later, Default::default())
        .expect("a later load into a KB whose constraint loaded is clean");
}


