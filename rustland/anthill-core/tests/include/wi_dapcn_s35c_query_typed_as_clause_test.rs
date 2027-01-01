//! 077 S3.5c item 6 (WI-20261127-DAPCN) — A QUERY IS TYPED AS A CLAUSE WITH NO CALLER, through a
//! rule's typing (kernel-language §5.3: "a query is a rule body with no head"; the user,
//! 2026-12-07: "Yes, build it").
//!
//! A query's goals are typed as a rule body's (`collect_query_var_types`) and walked as a rule
//! body's (`walk_query_goals`), and the walked goals are the ones that run. So a query is held to
//! what a rule body is held to: a `@[simp]` law applies; a call that performs an effect is refused
//! (the user, 2026-12-07: "let refuse them in typing"); an argument that does not fit its column
//! is refused, and so is a `===` whose sides do not meet, and a variable two positions put at
//! types that do not meet. What a query keeps of its own is that it has no caller: a type its
//! goals leave open is refused (060.1 §9 item 2).
//!
//! Before, a query was typed by a driver of its own. It walked only a call owing a dictionary, and
//! refused only what §9 item 2 refuses (077's design doc, "A query is typed by a driver of its own
//! (measured 2026-12-07)"): under `g(?a, ?b) <=> ?a @[simp]`, the query `p(g(5, 7))` ran as
//! written, and answered one undecided answer, where the rule `viaRule() :- p(g(5, 7))` answered
//! one definite answer.
//!
//! BACK-OUTS, MEASURED over `wi_tests` (2026-12-07; one temporary switch each, in one build, then
//! removed; the design doc's "S3.5c item 6 — built" lists every row each fails). With no switch,
//! every row passes.
//!
//! | back out | red here | red elsewhere |
//! |---|---|---|
//! | the walk: a goal walked only where it holds a call owing a dictionary | the three law rows, `an_effectful_call_in_a_query_is_refused` | 18 rows |
//! | the effect refusal dropped at a written query's walk | `an_effectful_call_in_a_query_is_refused` | 10 rows |
//! | a written query's goal not held to its columns, nor its `===` sides compared | `an_argument_that_does_not_fit_its_column_is_refused`, `a_comparison_of_two_sides_at_types_that_do_not_meet_is_refused` | 8 rows |
//! | a written query's contradiction not refused | `one_variable_at_two_declared_types_is_refused` | none |
//! | a written query's typing refusing only what §9 item 2 refuses and a column's misfit, as before | `a_field_of_an_argument_that_does_not_fit_the_column_is_refused`, `a_call_inside_an_argument_whose_result_does_not_fit_is_refused` | 17 rows |
//! | the findings of the copy a query's goals are read on not read | `a_field_of_an_argument_that_does_not_fit_the_column_is_refused` | 11 rows |
//! | the copy keeping a column's misfit alone | `a_call_inside_an_argument_whose_result_does_not_fit_is_refused` | none |
//! | a goal holding a value paired with its dictionary not walked | none | 7 rows (`wi_aagb8_abstract_value_goal_test`) |
//!
//! The controls pass under each, by design: each is a rule's, typed by the rule's own typing, or
//! a query that holds nothing the change refuses.

use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::GuardCheck;
use anthill_core::parse;
use anthill_core::kb::load;

use crate::common::{
    load_errors_of, load_kb_with, pattern_answer_counts, query_pattern_refusals, run_time_goal,
};

/// A law that passes its first argument through, over a body-less `g`; two facts at `Int64`; an
/// operation that performs `Clock`; two operations whose parameters are at two types; a relation
/// whose column is at `Option[T = Int64]`, and an operation that hands its `String` through.
const PROGRAM: &str = r#"namespace s35cq.q
  import anthill.prelude.{Int64, String, Bool, Option}
  import anthill.prelude.Option.{some}
  import anthill.prelude.Time.{now, Clock}

  operation g(a: Int64, b: Int64) -> Int64
  rule pk: g(?a, ?b) <=> ?a @[simp]

  operation stampAt(n: Int64) -> String effects {Clock} = now()
  operation ti(a: Int64) -> Bool = true
  operation ts(a: String) -> Bool = true
  operation idS(s: String) -> String = s

  fact p(5)
  fact q(5)
  fact both(true, true)
  rule optInt(?x: Option[T = Int64]) :- true
  rule pInt(?x: Int64) :- p(?x)
"#;

/// [`PROGRAM`] with `extra` inside its namespace.
fn with(extra: &str) -> String {
    format!("{PROGRAM}{extra}end\n")
}

/// What typing the written query of the goals `patterns` refuses, rendered: empty where it types.
/// Its goals are typed together, as one query's are (`load::convert_query_terms`).
fn query_refusals(patterns: &[&str]) -> Vec<String> {
    let mut kb = load_kb_with(&with(""));
    let src: String = patterns.iter().map(|p| format!("fact {p}\n")).collect();
    let parsed = parse::parse(&src).expect("the goals parse");
    let scanned = load::scan_query_definitions(&mut kb, &[&parsed]);
    assert!(scanned.is_empty(), "the goals scan: {scanned:?}");
    let ids: Vec<_> = parsed
        .items
        .iter()
        .filter_map(|item| match item {
            parse::ir::Item::Fact(f) => Some(f.term),
            _ => None,
        })
        .collect();
    let scope = kb.global_scope();
    let mut var_map = std::collections::HashMap::new();
    match load::convert_query_terms(&mut kb, &parsed, &ids, scope, &mut var_map) {
        Ok(_) => Vec::new(),
        Err(errors) => errors.iter().map(|e| e.to_string()).collect(),
    }
}

/// THE ROW. The query `p(g(5, 7))`: the law rewrites `g(5, 7)` to `5` where the query is typed,
/// and `p(5)` is one definite answer. Before, the goal ran as written: `g` has no body, and the
/// answer was undecided.
#[test]
fn a_law_applies_in_a_written_query() {
    let mut kb = load_kb_with(&with(""));
    assert_eq!(
        pattern_answer_counts(&mut kb, "s35cq.q.p(s35cq.q.g(5, 7))"),
        (1, 1),
        "one answer, definite"
    );
}

/// The same goal built at run time and handed to a raw door, which types it where it is asked:
/// one definite answer. Before, one undecided answer, as at the prompt.
#[test]
fn a_law_applies_at_the_raw_door() {
    let mut kb = load_kb_with(&with(""));
    let goal = run_time_goal(&mut kb, "s35cq.q.p(s35cq.q.g(5, 7))");
    let (solutions, _) = kb
        .resolve_with_stats(&[goal], &ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("the goal types: {refused}"));
    let definite = solutions.iter().filter(|s| s.is_definite()).count();
    assert_eq!((definite, solutions.len()), (1, 1), "one answer, definite");
}

/// A quantified constraint's goals are one query (kernel-language §6.2), and the law applies in
/// them: `forall ?x: p(?x) -: q(g(?x, 7))` loads and holds, `q(g(5, 7))` being `q(5)`. Beside
/// `fact p(6)` it is violated, `q(6)` being no fact. Before, it was refused at load: "not decided
/// … `q(g(5, 7))` holds a call no implementation runs".
#[test]
fn a_law_applies_in_a_quantified_constraint() {
    let constraint = "  constraint qOfG: forall ?x: p(?x: Int64) -: q(g(?x, 7))\n";
    let mut kb = load_kb_with(&with(constraint));
    let checks = kb.check_all_guards();
    assert!(matches!(checks.as_slice(), [GuardCheck::Holds]), "it holds: {checks:?}");
    let violated = load_errors_of(&with(&format!("{constraint}  fact p(6)\n")));
    assert!(
        violated.iter().any(|e| e.contains("qOfG") && e.contains("violat")),
        "beside `p(6)` it is violated: {violated:?}"
    );
}

/// AN EFFECTFUL CALL IN A QUERY IS REFUSED where the query is typed, as in a rule body (§5.3).
/// Before, the query typed, and its goal was declined when it ran: undecided.
#[test]
fn an_effectful_call_in_a_query_is_refused() {
    let refused = query_refusals(&["s35cq.q.stampAt(1, ?r)"]);
    assert!(
        refused.iter().any(|e| e.contains("the call `s35cq.q.stampAt`, which performs `Clock`")),
        "the call is refused, naming the effect: {refused:?}"
    );
}

/// A GOAL'S ARGUMENT THAT DOES NOT FIT ITS COLUMN IS REFUSED, as in a rule body: `pInt("a")` puts a
/// `String` in `pInt`'s `Int64` column. Before, the query typed, and answered nothing. `p` writes no
/// type for its column, so it has none (proposal 060 §3): `p("a")` is typed, and no fact is at it. That
/// row FAILS where a goal reads the types that the facts give.
#[test]
fn an_argument_that_does_not_fit_its_column_is_refused() {
    let refused = query_refusals(&["s35cq.q.pInt(\"a\")"]);
    assert!(!refused.is_empty(), "the goal is refused");
    let rule = load_errors_of(&with("  rule viaRuleBad() :- pInt(\"a\")\n"));
    for e in &refused {
        assert!(rule.iter().any(|r| r.contains(e.split(": ").last().unwrap_or(e))), "{e} is the rule's refusal too: {rule:?}");
    }
    assert_eq!(query_refusals(&["s35cq.q.p(\"a\")"]), Vec::<String>::new(), "`p` has no column type");
    let mut kb = load_kb_with(&with("  rule viaRule() :- p(\"a\")\n"));
    assert_eq!(pattern_answer_counts(&mut kb, "s35cq.q.p(\"a\")"), (0, 0));
    assert_eq!(pattern_answer_counts(&mut kb, "s35cq.q.viaRule()"), (0, 0));
}

/// A COMPARISON OF TWO SIDES AT TYPES THAT DO NOT MEET IS REFUSED, as in a rule body: in `pInt(?x),
/// ?x === "a"`, `?x` is at `pInt`'s `Int64` and the other side is a `String`. Before, the query typed,
/// and answered nothing.
///
/// The rule twin is refused at `===`'s side, the query at `pInt`'s column: a query reads a
/// relation's columns last, as the load stamped them (`stamped_column_type`), where a rule reads
/// them where it meets the goal. One misfit, read from its two ends.
#[test]
fn a_comparison_of_two_sides_at_types_that_do_not_meet_is_refused() {
    let words = "expected Int64, got String";
    let refused = query_refusals(&["s35cq.q.pInt(?x)", "?x === \"a\""]);
    assert!(refused.iter().any(|e| e.contains(words)), "the query is refused: {refused:?}");
}

/// A FIELD OF A GOAL'S COMPOUND ARGUMENT THAT DOES NOT FIT THE COLUMN IS REFUSED, as in a rule
/// body: `optInt(some("s"))` puts a `String` in the `value` of `optInt`'s `Option[T = Int64]`
/// column. Meeting the argument with its column walks it again at that type, and the field's
/// misfit is found there, on the copy the query's goals are read on (`settle_late_positions`).
///
/// MEASURED before the copy's findings were read (2026-12-07, a probe of this build): the query
/// was refused by nothing and answered nothing, where its rule twin was refused, "type mismatch
/// in some.value (entity-field): expected Int64, got String". Only the copy's column misfits
/// were read.
#[test]
fn a_field_of_an_argument_that_does_not_fit_the_column_is_refused() {
    let words = "some.value (entity-field): expected Int64, got String";
    let refused = query_refusals(&["s35cq.q.optInt(anthill.prelude.Option.some(\"s\"))"]);
    assert!(refused.iter().any(|e| e.contains(words)), "the query is refused: {refused:?}");
}

/// A CALL INSIDE A GOAL'S ARGUMENT WHOSE RESULT DOES NOT FIT ITS PLACE IS REFUSED, as in a rule
/// body: in `optInt(some(idS("a")))`, `idS`'s `String` result fills the `value` of `optInt`'s
/// `Option[T = Int64]` column. The call's result is a late position the argument's meeting with
/// the column leaves on the copy the query's goals are read on, and its misfit is kept there
/// (`settle_copied_positions`).
///
/// MEASURED before (2026-12-07, a probe of this build): the query was refused by nothing and
/// answered nothing, where its rule twin was refused, "type mismatch in idS.return (op-return):
/// expected String, got Int64". The copy kept a column's misfit alone.
#[test]
fn a_call_inside_an_argument_whose_result_does_not_fit_is_refused() {
    let words = "idS.return (op-return): expected String, got Int64";
    let refused = query_refusals(&["s35cq.q.optInt(anthill.prelude.Option.some(s35cq.q.idS(\"a\")))"]);
    assert!(refused.iter().any(|e| e.contains(words)), "the query is refused: {refused:?}");
}

/// ONE VARIABLE AT TWO DECLARED TYPES IS REFUSED, as a rule whose declared positions disagree
/// is (068-implementation §6.2, decision 3): in `both(ti(?x), ts(?x))`, `?x` is at `ti`'s `Int64`
/// and at `ts`'s `String`. Before, a query's contradiction typed it no further, and it loaded.
#[test]
fn one_variable_at_two_declared_types_is_refused() {
    let words = "contradictory variable types";
    let refused = query_refusals(&["s35cq.q.both(s35cq.q.ti(?x), s35cq.q.ts(?x))"]);
    assert!(refused.iter().any(|e| e.contains(words)), "the query is refused: {refused:?}");
}

/// THE CONTROL, passing either way by design: a rule body applies the law at load.
#[test]
fn control_a_rule_body_applies_the_law_either_way() {
    let mut kb = load_kb_with(&with("  rule viaRule() :- p(g(5, 7))\n"));
    assert_eq!(pattern_answer_counts(&mut kb, "s35cq.q.viaRule()"), (1, 1), "one answer, definite");
}

/// THE CONTROL, passing either way by design: a query holding nothing the change refuses or
/// rewrites answers as before.
#[test]
fn control_a_plain_query_answers_either_way() {
    let mut kb = load_kb_with(&with(""));
    assert_eq!(pattern_answer_counts(&mut kb, "s35cq.q.p(5)"), (1, 1), "one answer, definite");
    assert!(query_pattern_refusals(&mut kb, "s35cq.q.q(?x)").is_empty(), "`q(?x)` types");
    assert_eq!(
        pattern_answer_counts(&mut kb, "s35cq.q.optInt(anthill.prelude.Option.some(1))"),
        (1, 1),
        "`optInt(some(1))`: one answer, definite"
    );
}

/// THE CONTROL, passing either way by design: each rule twin is refused by the rule's own typing.
#[test]
fn control_each_rule_twin_is_refused_either_way() {
    for (rule, words) in [
        ("rule viaEffect(?r) :- stampAt(1, ?r)", "the call `s35cq.q.stampAt`, which performs `Clock`"),
        ("rule viaSides(?x) :- pInt(?x), ?x === \"a\"", "expected Int64, got String"),
        ("rule viaBoth(?x) :- both(ti(?x), ts(?x))", "contradictory variable types"),
        (
            "rule viaOpt() :- optInt(some(\"s\"))",
            "some.value (entity-field): expected Int64, got String",
        ),
        (
            "rule viaOptCall() :- optInt(some(idS(\"a\")))",
            "idS.return (op-return): expected String, got Int64",
        ),
    ] {
        let errors = load_errors_of(&with(&format!("  {rule}\n")));
        assert!(errors.iter().any(|e| e.contains(words)), "`{rule}` is refused: {errors:?}");
    }
}
