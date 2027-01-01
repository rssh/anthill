//! WI-20261127-V69PS, proposal 077 stage S4 — THE TWO FIXES OF STEP 6d OF STAGE S3b THAT ARE TYPING
//! AT LOAD (`docs/design/077-s4-plan.md`, section 15). The ticket's note of 2026-12-21 leaves them
//! in it: "THE TWO FIXES OF STEP 6d THAT ARE TYPING AT LOAD STAY HERE: a column whose type is
//! written with a type constructor (`Concat`, `Without`) is read as the type it reduces to, and a
//! column at a type with a higher-kinded parameter keeps the constructor written there bare."
//!
//! **FIX 1 — A TYPE WRITTEN WITH A TYPE CONSTRUCTOR IS THE TYPE IT REDUCES TO**, at a rule head's
//! column and at a query's typed variable (`typing::written_bound_reduced`, called by
//! `load::expand_rule_head_bound_type_params` and by `typing::typed_query_variable_goals`). A
//! signature's return type is reduced where a call reads it; a type written where nothing is called
//! had no such place and stayed the constructor's application, which is no value's type.
//!
//! BEFORE (MEASURED 2026-12-25 at 32d7d2e03, the programs of
//! `docs/measurements/077-s4/step6d-typing/`, `answers-before.txt`): over `rule colC(?r: Concat[A =
//! (x: Int64), B = (y: Int64)]) :- true`, a goal whose argument the load knows to be an `(x: Int64,
//! y: Int64)` was refused, "expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y:
//! Int64)"; one whose argument it does not know answered nothing, where the same column written
//! `(x: Int64, y: Int64)` answered; `colC(?r)` at `Bool` fields gave one answer with no value; and a
//! query's `?r: Concat[…]` answered nothing.
//!
//! **FIX 2 — A CONSTRUCTOR WRITTEN BARE AT A HIGHER-KINDED PARAMETER STAYS BARE**
//! (`load::constructor_written_bare_at`, read by `load::expand_unwritten_type_params_named`, which a
//! rule head's bound and a query's typed variable both go through). Over `sort HK[F[T]] end`,
//! `HK[F = Option]` is a whole type: `Option` there is the constructor, and no `Option[T = …]` with
//! its `T` left out.
//!
//! BEFORE (the same measure): over `rule colO(?x: HK[F = Option]) :- true` and `sort OptTag {
//! entity otag(n: Int64); requires HK[F = Option] }`, the goal `colO(otag(n: 1))` was refused at
//! load, "the type of `colO`'s column `_1` is left open at this goal: it is `HK[F = Option[T =
//! ?T]]`, and nothing fixes its `Option.T`", where a `SortDomain` goal and an operation's parameter
//! at the same type took the value; and a query's `?x: HK[F = Option]` was refused, "leaves a type
//! parameter unwritten: … write the type in full" (measured on the build of 32d7d2e03).
//!
//! BACK-OUTS, measured 2026-12-25 (`docs/measurements/077-s4/step6d-typing/backouts.py`, with what
//! it printed in `backouts.txt`): each a temporary mutation of one file in one build, over this
//! file and the tests that name a type constructor, a higher-kinded parameter or a domain. Every
//! row here passes with no mutation. Each row names the axis that fails it, and passes under the
//! two it does not name.
//!
//! | axis | the mutation | what it moves |
//! |---|---|---|
//! | [S] | fix 1 off at a rule head: the sweep keeps every bound as it is written (`expand_rule_head_bound_type_params`) | the nine rows of a column written with a constructor |
//! | [Q] | fix 1 off at a query's typed variable (`typed_query_variable_goals`) | the one row of a query's variable |
//! | [H] | fix 2 off: a bare constructor at a higher-kinded parameter is expanded as before (`expand_unwritten_type_params_named`) | the six rows of a column at a higher-kinded parameter, and the row of a query's variable at one |
//!
//! | [P] | the passes of the reduction stop where a pass leaves the kinds of constructor that it found (`written_type_reduced`; the stop it had before the review of 2026-12-25) | the one row of three constructors nested in turn |
//!
//! [P] WAS FIRST SEEN IN A PROGRAM (`docs/measurements/077-s4/step6d-typing/
//! three-constructors-in-turn.anthill`: with the build that had that stop, `via` answers nothing
//! and the control answers 1), and is measured by the script as the others are.
//!
//! TWO ROWS PASS UNDER EVERY AXIS, BY DESIGN: the control at the reduced type
//! ([`the_same_column_written_at_the_reduced_type_is_what_it_was`]) and the one of an application
//! written at a higher-kinded parameter
//! ([`an_application_written_at_a_higher_kinded_parameter_is_judged_by_the_kind_check`]).
//!
//! NOT HELD BY A ROW, because they are not decided (`docs/measurements/077-s4/step6d-typing/
//! RESUME.md`, section 6): a field or an operation's parameter written with a constructor, a
//! constraint's typed variable, a constructor over a type parameter of the rule, and a bound that
//! the reducer refuses.

use super::wi_v69ps_s4_goal_over_parameter_test::all;
use crate::common::{load_errors_of, load_in_a_later_call, load_kb_with, rendered_load_errors};
use anthill_core::kb::load::LoadOptions;

/// The one refusal of `source`'s load, which must hold `wanted`.
#[track_caller]
fn the_one_refusal(source: &str, wanted: &str) -> String {
    let errors = load_errors_of(source);
    assert_eq!(errors.len(), 1, "one refusal, got {errors:#?}");
    assert!(
        errors[0].contains(wanted),
        "the refusal holds `{wanted}`, got: {}",
        errors[0]
    );
    errors[0].clone()
}

// ---------------------------------------------------------------------------------------------
// Fix 1: a type written with a type constructor
// ---------------------------------------------------------------------------------------------

/// THE LOAD KNOWS THE VALUE'S TYPE, AND THE COLUMN TAKES IT. `recs`' second column is an `(x:
/// Int64, y: Int64)` by its one fact, so the goal `colC(?r)` is typechecked at load. FAILS under
/// [S]: the load is refused, "expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y:
/// Int64)".
#[test]
fn a_column_written_with_a_constructor_takes_a_value_the_load_knows() {
    let mut kb = load_kb_with(
        r#"
namespace d6a
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true

  fact recs(1, (x: 1, y: 2))
  rule atC(?n: Int64, ?r: Concat[A = (x: Int64), B = (y: Int64)]) :- recs(?n, ?r)
  rule viaC(?n: Int64) :- atC(?n, ?r), colC(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6a.viaC(?n)"), ["1"]);
}

/// THE LOAD DOES NOT KNOW THE VALUE'S TYPE, AND THE COLUMN TESTS IT WHEN THE PROGRAM RUNS. `recs`
/// holds a record and a `7`, so its second column has no one type; the column's test takes the
/// record and refuses the `7`, as the test of the same column written at the reduced type does
/// (`viaT`, which passes under every axis). FAILS under [S]: `viaC` answers nothing, since no
/// value is of the type `Concat[…]`.
#[test]
fn a_column_written_with_a_constructor_tests_a_value_the_load_does_not_know() {
    let mut kb = load_kb_with(
        r#"
namespace d6b
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true
  rule colT(?r: (x: Int64, y: Int64)) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule atC(?n: Int64, ?r: Concat[A = (x: Int64), B = (y: Int64)]) :- recs(?n, ?r)
  rule viaC(?n: Int64) :- atC(?n, ?r), colC(?r)
  rule atT(?n: Int64, ?r: (x: Int64, y: Int64)) :- recs(?n, ?r)
  rule viaT(?n: Int64) :- atT(?n, ?r), colT(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6b.viaT(?n)"), ["1"], "the control at the reduced type");
    assert_eq!(all(&mut kb, "d6b.viaC(?n)"), ["1"]);
}

/// THREE CONSTRUCTORS NESTED IN TURN REDUCE TO THE END. The first pass reduces the inner `Without`
/// alone: `Concat` waits on it, and the outer `Without` waits on `Concat`. Both kinds are still
/// written after it, and the next pass finishes: the column is `(a: Int64)`. FAILS under [P]
/// (the passes stop after the first, the column keeps `Without[T = Concat[…], …]`, and `via`
/// answers nothing) and under [S].
#[test]
fn three_constructors_nested_in_turn_reduce_to_the_end() {
    let mut kb = load_kb_with(
        r#"
namespace d6p
  import anthill.prelude.{Int64, Concat, Without}

  rule col(?r: Without[T = Concat[A = Without[T = (a: Int64, b: Int64), Drop = (b: Int64)], B = (c: Int64)], Drop = (c: Int64)]) :- true
  rule colT(?r: (a: Int64)) :- true

  fact recs(1, (a: 1))
  fact recs(2, 7)
  rule atW(?n: Int64, ?r: Without[T = Concat[A = Without[T = (a: Int64, b: Int64), Drop = (b: Int64)], B = (c: Int64)], Drop = (c: Int64)]) :- recs(?n, ?r)
  rule via(?n: Int64) :- atW(?n, ?r), col(?r)
  rule atT(?n: Int64, ?r: (a: Int64)) :- recs(?n, ?r)
  rule viaT(?n: Int64) :- atT(?n, ?r), colT(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6p.viaT(?n)"), ["1"], "the control at the reduced type");
    assert_eq!(all(&mut kb, "d6p.via(?n)"), ["1"]);
    // A LATER LOAD LEAVES THE BOUND AS IT IS: with the stop of [P] the later load's pass reduced
    // the bound further, after its goals were made.
    let later = "namespace d6p2\n  import anthill.prelude.{Int64}\n  fact other(1)\nend\n";
    let errors = load_in_a_later_call(&mut kb, later, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    assert!(errors.is_empty(), "the later load is clean, got {errors:#?}");
    assert_eq!(all(&mut kb, "d6p.via(?n)"), ["1"], "after the later load");
}

/// `Without` REDUCES AS `Concat` DOES: the column is the type with the dropped field gone, `(x:
/// Int64)`. FAILS under [S]: `viaW` answers nothing.
#[test]
fn a_column_written_with_without_is_the_type_with_the_field_dropped() {
    let mut kb = load_kb_with(
        r#"
namespace d6c
  import anthill.prelude.{Int64, Without}

  rule colW(?r: Without[T = (x: Int64, y: Int64), Drop = (y: Int64)]) :- true
  rule colX(?r: (x: Int64)) :- true

  fact recs(1, (x: 1))
  fact recs(2, 7)
  rule atW(?n: Int64, ?r: Without[T = (x: Int64, y: Int64), Drop = (y: Int64)]) :- recs(?n, ?r)
  rule viaW(?n: Int64) :- atW(?n, ?r), colW(?r)
  rule atX(?n: Int64, ?r: (x: Int64)) :- recs(?n, ?r)
  rule viaX(?n: Int64) :- atX(?n, ?r), colX(?r)
end
"#,
    );
    let control = all(&mut kb, "d6c.viaX(?n)");
    assert_eq!(control, ["1"], "the control at the reduced type");
    assert_eq!(all(&mut kb, "d6c.viaW(?n)"), control);
}

/// A CONSTRUCTOR WRITTEN INSIDE ANOTHER TYPE REDUCES WHERE IT STANDS: a list of `Concat[…]` is a
/// list of the record. FAILS under [S]: `viaL` answers nothing.
#[test]
fn a_constructor_written_inside_another_type_reduces_where_it_stands() {
    let mut kb = load_kb_with(
        r#"
namespace d6d
  import anthill.prelude.{Int64, Concat, List}

  rule colL(?l: List[Concat[A = (x: Int64), B = (y: Int64)]]) :- true
  rule colM(?l: List[(x: Int64, y: Int64)]) :- true

  fact lists(1, [(x: 1, y: 2)])
  fact lists(2, [7])
  rule atL(?n: Int64, ?l: List[Concat[A = (x: Int64), B = (y: Int64)]]) :- lists(?n, ?l)
  rule viaL(?n: Int64) :- atL(?n, ?l), colL(?l)
  rule atM(?n: Int64, ?l: List[(x: Int64, y: Int64)]) :- lists(?n, ?l)
  rule viaM(?n: Int64) :- atM(?n, ?l), colM(?l)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6d.viaM(?n)"), ["1"], "the control at the reduced type");
    assert_eq!(all(&mut kb, "d6d.viaL(?n)"), ["1"]);
}

/// THE COLUMN GIVES THE VALUES OF THE REDUCED TYPE: a variable with no value gets the four
/// records of two booleans, in the order in which the column written at the reduced type gives
/// them. FAILS under [S]: `colC(?r)` answers once with no value, and that answer is not definite.
#[test]
fn a_column_written_with_a_constructor_gives_the_values_of_the_reduced_type() {
    let mut kb = load_kb_with(
        r#"
namespace d6e
  import anthill.prelude.{Bool, Concat}

  rule colC(?r: Concat[A = (x: Bool), B = (y: Bool)]) :- true
  rule colT(?r: (x: Bool, y: Bool)) :- true
end
"#,
    );
    let reduced = all(&mut kb, "d6e.colT(?r)");
    assert_eq!(
        reduced,
        [
            "(x: true, y: true)",
            "(x: true, y: false)",
            "(x: false, y: true)",
            "(x: false, y: false)",
        ],
        "the control at the reduced type"
    );
    assert_eq!(all(&mut kb, "d6e.colC(?r)"), reduced);
}

/// THE LOAD REFUSES A VALUE OF ANOTHER TYPE, AND NAMES THE REDUCED TYPE. FAILS under [S]: the
/// refusal names the constructor, "expected Concat[A = (x: Int64), B = (y: Int64)], got Int64" —
/// which it said of every value, the right ones too.
#[test]
fn a_value_of_another_type_is_refused_at_load_naming_the_reduced_type() {
    the_one_refusal(
        r#"
namespace d6f
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true
  rule other(?n) :- colC(7), ?n <=> 1
end
"#,
        "type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Int64",
    );
}

/// AN ALIAS IN THE BOUND IS THE TYPE IT STANDS FOR, as a bound's alias is to every reader of it:
/// an operand written through an alias reduces (`colAl`), and so does a column written at an
/// alias of a constructor (`colXY`). FAILS under [S]: `viaAl` and `viaXY` answer nothing.
#[test]
fn an_alias_in_the_bound_is_the_type_it_stands_for() {
    let mut kb = load_kb_with(
        r#"
namespace d6g
  import anthill.prelude.{Int64, Concat}

  sort RowA = (x: Int64)
  sort XY = Concat[A = (x: Int64), B = (y: Int64)]
  rule colAl(?r: Concat[A = RowA, B = (y: Int64)]) :- true
  rule colXY(?r: XY) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule atAl(?n: Int64, ?r: Concat[A = RowA, B = (y: Int64)]) :- recs(?n, ?r)
  rule viaAl(?n: Int64) :- atAl(?n, ?r), colAl(?r)
  rule atXY(?n: Int64, ?r: XY) :- recs(?n, ?r)
  rule viaXY(?n: Int64) :- atXY(?n, ?r), colXY(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6g.viaAl(?n)"), ["1"]);
    assert_eq!(all(&mut kb, "d6g.viaXY(?n)"), ["1"]);
}

/// A LATER LOAD FINDS THE BOUND REDUCED, AND LEAVES IT. The sweep that reduces visits every live
/// rule at every load, and a bound may not change once its goals are generated: a load in which
/// one would is refused ("the head bound of rule … expands only now"). A bound that an earlier
/// load reduced writes no constructor, so the later load's visit changes nothing, and a rule of
/// the later load reaches the earlier load's column. FAILS under [S]: `viaLater` answers nothing.
#[test]
fn a_later_load_finds_the_bound_reduced_and_leaves_it() {
    let mut kb = load_kb_with(
        r#"
namespace d6r
  import anthill.prelude.{Int64, Concat}

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
  rule atC(?n: Int64, ?r: Concat[A = (x: Int64), B = (y: Int64)]) :- recs(?n, ?r)
  rule viaC(?n: Int64) :- atC(?n, ?r), colC(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6r.viaC(?n)"), ["1"], "before the later load");
    let later = r#"
namespace d6s
  import d6r.{colC, atC}
  import anthill.prelude.{Int64}

  rule viaLater(?n: Int64) :- atC(?n, ?r), colC(?r)
end
"#;
    let errors = load_in_a_later_call(&mut kb, later, LoadOptions::default())
        .map(|_| Vec::new())
        .unwrap_or_else(rendered_load_errors);
    assert!(errors.is_empty(), "the later load is clean, got {errors:#?}");
    assert_eq!(all(&mut kb, "d6s.viaLater(?n)"), ["1"]);
    assert_eq!(all(&mut kb, "d6r.viaC(?n)"), ["1"], "after the later load");
}

const QUERY_FACTS: &str = r#"
namespace d6q
  import anthill.prelude.{Int64, Concat}

  fact recs(1, (x: 1, y: 2))
  fact recs(2, 7)
end
"#;

/// A QUERY'S TYPED VARIABLE IS READ AS A RULE HEAD'S COLUMN IS: written with `Concat`, it takes
/// the record and refuses the `7`: the first fact's number is the answer. FAILS under [Q]:
/// the query answers nothing. It passes under [S], which leaves the query's variable alone.
#[test]
fn a_querys_typed_variable_written_with_a_constructor_is_the_reduced_type() {
    let mut kb = load_kb_with(QUERY_FACTS);
    assert_eq!(
        all(
            &mut kb,
            "d6q.recs(?n, ?r: anthill.prelude.Concat[A = (x: Int64), B = (y: Int64)])"
        ),
        ["1"]
    );
}

/// THE CONTROL: the same column and the same query's variable written at the reduced type answer
/// what they answered before the step. PASSES UNDER EVERY AXIS, by design: nothing here is
/// written with a constructor.
#[test]
fn the_same_column_written_at_the_reduced_type_is_what_it_was() {
    let mut kb = load_kb_with(
        r#"
namespace d6t
  import anthill.prelude.{Int64}

  rule colT(?r: (x: Int64, y: Int64)) :- true

  fact recs(1, (x: 1, y: 2))
  rule atT(?n: Int64, ?r: (x: Int64, y: Int64)) :- recs(?n, ?r)
  rule viaT(?n: Int64) :- atT(?n, ?r), colT(?r)
end
"#,
    );
    assert_eq!(all(&mut kb, "d6t.viaT(?n)"), ["1"]);
    let mut kb = load_kb_with(QUERY_FACTS);
    assert_eq!(all(&mut kb, "d6q.recs(?n, ?r: (x: Int64, y: Int64))"), ["1"]);
}

// ---------------------------------------------------------------------------------------------
// Fix 2: a constructor written bare at a higher-kinded parameter
// ---------------------------------------------------------------------------------------------

/// `HK` takes a constructor, and two sorts require it at two constructors.
const HK_SORTS: &str = r#"
  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end
"#;

fn with_hk_sorts(namespace: &str, rules: &str) -> String {
    format!(
        "namespace {namespace}\n  import anthill.prelude.{{Int64, Option, List}}\n{HK_SORTS}\n{rules}\nend\n"
    )
}

/// THE COLUMN TAKES A VALUE WHOSE SORT REQUIRES `HK` AT THE CONSTRUCTOR WRITTEN. FAILS under [H]:
/// the load is refused, "the type of `colO`'s column `_1` is left open at this goal: it is `HK[F =
/// Option[T = ?T]]`, and nothing fixes its `Option.T`".
#[test]
fn a_column_at_a_higher_kinded_parameter_takes_a_value_whose_sort_requires_it() {
    let mut kb = load_kb_with(&with_hk_sorts(
        "d6h",
        "  rule colO(?x: HK[F = Option]) :- true\n  rule viaO(?n) :- colO(otag(n: 1)), ?n <=> 1",
    ));
    assert_eq!(all(&mut kb, "d6h.viaO(?n)"), ["1"]);
}

/// A VALUE WHOSE SORT REQUIRES `HK` AT ANOTHER CONSTRUCTOR IS REFUSED AT LOAD, and the refusal
/// names the type as it is written. FAILS under [H], by its message: the refusal names `HK[F =
/// Option[T = ?T]]`.
#[test]
fn a_value_whose_sort_requires_another_constructor_is_refused_naming_the_type_written() {
    the_one_refusal(
        &with_hk_sorts(
            "d6i",
            "  rule colO(?x: HK[F = Option]) :- true\n  rule viaL(?n) :- colO(ltag2(n: 2)), ?n <=> 1",
        ),
        "type mismatch in colO._1 (rule-column): expected HK[F = Option], got ListTag",
    );
}

/// A VALUE WITH NO TYPE IS REFUSED AT LOAD: `HK` provides no `SortDomain`, so no test reads a value
/// there when the program runs. FAILS under [H], by its message: the refusal names `HK[F =
/// Option[T = ?T]]`.
#[test]
fn a_value_with_no_type_at_a_higher_kinded_parameter_is_refused_at_load() {
    let refusal = the_one_refusal(
        &with_hk_sorts(
            "d6j",
            "  fact hs(1, otag(n: 1))\n  fact hs(2, ltag2(n: 2))\n  \
             rule colO(?x: HK[F = Option]) :- true\n  rule viaH(?n) :- hs(?n, ?x), colO(?x)",
        ),
        "type mismatch in colO._1 (rule-column): expected a value that the load has typechecked: `HK[F = Option]` provides no `SortDomain`",
    );
    assert!(
        refusal.contains("it comes from `hs`, whose column has no written type"),
        "the refusal says why no test reads the value, got: {refusal}"
    );
}

/// INSIDE ANOTHER TYPE THE CONSTRUCTOR STAYS BARE TOO: a list of `HK[F = Option]` takes a list of
/// `otag`, and refuses a list of `ltag2` naming the element's type as it is written. FAILS under
/// [H]: the first load is refused ("left open at this goal: it is `List[T = HK[F = Option[T =
/// ?T]]]`"), and the second refusal names `HK[F = Option[T = ?T]]`.
#[test]
fn a_higher_kinded_parameter_inside_another_type_keeps_its_constructor() {
    let mut kb = load_kb_with(&with_hk_sorts(
        "d6k",
        "  rule colL(?l: List[HK[F = Option]]) :- true\n  rule viaN(?n) :- colL([otag(n: 1)]), ?n <=> 1",
    ));
    assert_eq!(all(&mut kb, "d6k.viaN(?n)"), ["1"]);
    the_one_refusal(
        &with_hk_sorts(
            "d6l",
            "  rule colL(?l: List[HK[F = Option]]) :- true\n  rule viaN(?n) :- colL([ltag2(n: 2)]), ?n <=> 1",
        ),
        "type mismatch in cons.head (entity-field): expected HK[F = Option], got ListTag",
    );
}

/// A SORT WITH A SECOND PARAMETER: the constructor stays bare, and the other parameter is read as
/// any parameter is — written (`colT`), or left out and given by the goal's argument (`colA`).
/// FAILS under [H]: the load is refused at both goals ("left open at this goal").
#[test]
fn beside_a_second_parameter_the_constructor_stays_bare() {
    let mut kb = load_kb_with(
        r#"
namespace d6m
  import anthill.prelude.{Int64, Option, List}

  sort Tagged[F[T], A]
  end
  sort OptInt
    entity optInt(n: Int64)
    requires Tagged[F = Option, A = Int64]
  end

  rule colT(?x: Tagged[F = Option, A = Int64]) :- true
  rule colA(?x: Tagged[F = Option]) :- true
  rule viaT(?n) :- colT(optInt(n: 1)), ?n <=> 1
  rule viaA(?n) :- colA(optInt(n: 1)), ?n <=> 1
end
"#,
    );
    assert_eq!(all(&mut kb, "d6m.viaT(?n)"), ["1"]);
    assert_eq!(all(&mut kb, "d6m.viaA(?n)"), ["1"]);
}

/// WRITTEN BY POSITION, THE CONSTRUCTOR STAYS BARE AS IT DOES WRITTEN BY NAME: `HK[Option]` is
/// `HK[F = Option]`. FAILS under [H]: the load is refused ("left open at this goal").
#[test]
fn a_constructor_written_by_position_stays_bare_too() {
    let mut kb = load_kb_with(&with_hk_sorts(
        "d6n",
        "  rule colP(?x: HK[Option]) :- true\n  rule viaP(?n) :- colP(otag(n: 1)), ?n <=> 1",
    ));
    assert_eq!(all(&mut kb, "d6n.viaP(?n)"), ["1"]);
}

/// A QUERY'S TYPED VARIABLE GOES THROUGH THE SAME EXPANSION, so the constructor stays bare there
/// too: the query takes the fact's `otag`. FAILS under [H]: the query
/// is refused, "the query's typed variable `?x: HK[F = Option]` leaves a type parameter unwritten:
/// … write the type in full" — of a type that is written in full.
#[test]
fn a_querys_typed_variable_at_a_higher_kinded_parameter_keeps_its_constructor() {
    let mut kb = load_kb_with(&with_hk_sorts("d6p", "  fact ho(1, otag(n: 1))"));
    assert_eq!(
        all(&mut kb, "d6p.ho(?n, ?x: d6p.HK[F = anthill.prelude.Option])"),
        ["1"]
    );
}

/// THE EDGE OF THE FIX: only a constructor written BARE stays as it is. An application written at
/// a higher-kinded parameter (`F = Option[Int64]`) is no constructor; it is read as any written
/// argument is, and the kind check refuses it. PASSES UNDER EVERY AXIS, by design: the fix does
/// not reach an application.
#[test]
fn an_application_written_at_a_higher_kinded_parameter_is_judged_by_the_kind_check() {
    let refusal = the_one_refusal(
        &with_hk_sorts(
            "d6o",
            "  rule colB(?x: HK[F = Option[Int64]]) :- true\n  rule viaB(?n) :- colB(otag(n: 1)), ?n <=> 1",
        ),
        "which takes a constructor leaving `T` open (`F[T]`)",
    );
    assert!(
        refusal.contains("to `Option[T = Int64]`, which leaves none of its parameters open"),
        "the refusal names the application, got: {refusal}"
    );
}
