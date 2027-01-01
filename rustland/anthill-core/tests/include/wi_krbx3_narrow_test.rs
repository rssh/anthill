//! WI-20261221-KRBX3 stage S3 (proposal 060 §3) — `narrow`, `narrowAndFill` AND `fillEach`, the three
//! rules of `SortDomain` that stand on its `check`. `SortDomain[T].narrow(?x, ?y, ?open)` tests the
//! value of `?x`, which has no type, and gives it to `?y`, a `T`; `?open` gets the parts that have no
//! value. `SortDomain.fillEach(?open)` gives each of them the values of its type, and
//! `narrowAndFill` is the two together.
//!
//! `narrow` and `narrowAndFill` are rules with a body, in the library; the kernel runs `check` and
//! `fillEach`. So a goal of `narrow` is typed, and handed its `SortDomain`, as a goal of any rule.
//!
//! BACKED OUT, each part alone (the results are at the tests):
//!
//! * [open] the column `?x` of `narrow`, which the head gives no type and the body tests, has the type
//!   that the body finds;
//! * [cond] a rule of a `where` block that hands on the requirement of its provision is refused;
//! * [handed] a rule of a sort that hands the sort's requirement to a rule that tests is not seen to
//!   test;
//! * [once] a rule that is handed two requirements is asked for the first alone;
//! * [round] each part is filled in rounds of its own, one part behind the other.
//!
//! With [cond] the block of `Two` is refused, so every program that has it fails: seven tests here.

use crate::common::{load_errors_of, load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

const SORTS: &str = "
  sort Colour
    entity red
    entity green
    entity blue
  end
  rule warm(?c: Colour) :- ?c <=> red
  rule isInts(?l: List[Int64]) :- true
  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule src(?l) :- ?l <=> [1, 2]
  rule src(?l) :- ?l <=> \"junk\"
  rule raw(?v) :- ?v <=> red
  rule raw(?v) :- ?v <=> 5
  -- a pair of two different values, whose `check` is written by hand
  sort Two[E]
    entity two(lo: E, hi: E)
    provides SortDomainFill[Two[E]] where
      rule fill(two(?x, ?y)) :- SortDomainFill[E].fill(?x), SortDomainFill[E].fill(?y), ?x !== ?y
    end
    provides SortDomain[Two[E]] :- SortDomain[E] where
      rule check(two(?x, ?y), ?rest, ?open) :- SortDomain[E].check(?x, ?oy, ?open), \
      SortDomain[E].check(?y, ?rest, ?oy), SortDomain[E].narrow(?x, ?a, ?), SortDomain[E].narrow(?y, ?b, ?), ?a !== ?b
    end
  end
  -- a `check` with a call of a typed rule
  sort Hot
    entity hot(a: Colour, b: Colour)
    provides SortDomainFill[Hot] where
      rule fill(hot(?x, ?y)) :- SortDomainFill[Colour].fill(?x), SortDomainFill[Colour].fill(?y), warm(?x)
    end
    provides SortDomain[Hot] where
      rule check(hot(?x, ?y), ?rest, ?open) :- SortDomain[Colour].check(?x, ?oy, ?open), \
      SortDomain[Colour].check(?y, ?rest, ?oy), SortDomain[Colour].narrow(?x, ?a, ?), warm(?a)
    end
  end
  sort Wrap[T]
    requires SortDomain[T]
    entity wrapped(v: T)
    rule inner(?v, ?y: T) :- SortDomain[T].narrow(?v, ?y, ?)
    rule outer(?v, ?y: T) :- inner(?v, ?y)
    rule second(?v, ?y: T) :- Both[T, T].atB(?v, ?y, ?y)
  end
  sort Both[A, B]
    requires SortDomain[A]
    requires SortDomain[B]
    entity bothOf(a: A, b: B)
    rule atB(?v, ?a: A, ?b: B) :- SortDomain[B].narrow(?v, ?b, ?)
  end
";

fn program(body: &str) -> String {
    format!(
        "namespace krbx3n\n  import anthill.prelude.{{List, Bool, Int64, String}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n{SORTS}\n{body}\nend\n"
    )
}

/// The first `limit` answers of `krbx3n.{relation}(?x)`, in the order of the search, each with
/// whether it is unconditional.
fn answers(kb: &mut KnowledgeBase, relation: &str, limit: usize) -> Vec<(String, bool)> {
    let goal = run_time_goal(kb, &format!("krbx3n.{relation}(?x)"));
    let x = goal.pos_arg(kb, 0).expect("the query has an argument").to_value();
    let config = ResolveConfig { max_solutions: limit, ..ResolveConfig::default() };
    let (answers, stats) = kb
        .resolve_with_stats(&[goal], &config)
        .unwrap_or_else(|refused| panic!("`{relation}` is refused: {refused}"));
    assert!(stats.errors.is_empty(), "`{relation}` faults: {:?}", stats.errors);
    answers
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(kb, &v), a.is_definite())
        })
        .collect()
}

/// Each rule of `rules`, a rule head's column with its body, has the unconditional answers beside
/// it, in their order, and no other.
#[track_caller]
fn all_answer(rules: &[(&str, &str, &str, &[&str])]) {
    let body: String =
        rules.iter().map(|(name, column, body, _)| format!("  rule {name}({column}) :- {body}\n")).collect();
    let mut kb = load_kb_with(&program(&body));
    let wrong: Vec<String> = rules
        .iter()
        .filter_map(|(name, column, body, expected)| {
            let expected: Vec<(String, bool)> = expected.iter().map(|a| (a.to_string(), true)).collect();
            let got = answers(&mut kb, name, 50);
            (got != expected).then(|| format!("{name}({column}) :- {body}\n  expected {expected:?}\n  got {got:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Proposal 060 §3's own programs: a value gets a type, its part gets the values of its type
/// where the program writes `fillEach`, and a value of another type has no answer. Passes with each
/// part backed out, by design: the rules at a written type, with a value.
#[test]
fn the_programs_of_the_proposal() {
    let list = "SortDomain[List[Bool]]";
    all_answer(&[
        ("typed", "?l: List[Bool]", &format!("srcOpen(?v), {list}.narrow(?v, ?l, ?open), SortDomain.fillEach(?open)"), &["[true, true]", "[true, false]"]),
        ("useA", "?l: List[Bool]", &format!("srcOpen(?r), {list}.narrowAndFill(?r, ?l), ?l <=> [?, false]"), &["[true, false]"]),
        ("useB", "?l: List[Bool]", &format!("srcOpen(?r), {list}.narrow(?r, ?l, ?open), ?l <=> [?, false], SortDomain.fillEach(?open)"), &["[true, false]"]),
        ("viaSrcNarrowed", "?i: List[Int64]", "src(?l), SortDomain[List[Int64]].narrowAndFill(?l, ?i), isInts(?i)", &["[1, 2]"]),
        ("twice", "?b: List[Colour]", "?v <=> [?a, ?a], SortDomain[List[Colour]].narrowAndFill(?v, ?b), ?b <=> [red, ?]", &["[red, red]"]),
        ("nothing", "?l: List[anthill.reflect.SortDomainTask]", "SortDomain.fillEach(?l), ?l <=> []", &["nil"]),
    ]);
}

/// A part with no value and no `fillEach`: the typed column of `narrow` gives it the values of its
/// type, as every typed column does while the test stands in front of a rule's body. Stage S4 of the
/// ticket takes that test away, and `useC` then has ONE CONDITIONAL answer, `[true, ?]`. Passes with
/// each part backed out, by design.
#[test]
fn a_part_that_nothing_fills_has_the_values_of_the_typed_column() {
    let mut kb = load_kb_with(&program(
        "  rule useC(?l: List[Bool]) :- srcOpen(?r), SortDomain[List[Bool]].narrow(?r, ?l, ?)\n",
    ));
    let expected = ["[true, true]", "[true, false]"].map(|a| (a.to_string(), true));
    assert_eq!(answers(&mut kb, "useC", 50), expected);
}

/// A variable with no value: `?y` and it are one variable, `?open` holds it, as it holds any part
/// with no value (`open`: the list has one element; `openNone`: it is not empty), and the value that
/// it gets later is tested when it is there. Where `?y` has a value already, `?x` gets it. Passes
/// with each part backed out, by design: this is what the body of `narrow` says.
#[test]
fn a_variable_with_no_value_is_tested_when_it_gets_one() {
    all_answer(&[
        ("late", "?y: Colour", "SortDomain[Colour].narrow(?x, ?y, ?), ?x <=> green", &["green"]),
        ("open", "?y: Colour", "SortDomain[Colour].narrow(?x, ?y, ?o), ?o <=> [?], ?x <=> green", &["green"]),
        ("openNone", "?y: Colour", "SortDomain[Colour].narrow(?x, ?y, ?o), ?o <=> [], ?x <=> green", &[]),
        ("lateBad", "?y: Colour", "SortDomain[Colour].narrow(?x, ?y, ?), ?x <=> 5", &[]),
        ("before", "?x: Colour", "?y <=> red, SortDomain[Colour].narrow(?x, ?y, ?)", &["red"]),
    ]);
}

/// Two parts at types with values without end share the search: the second gets a second value
/// before the first has had all of its own, which it never has. [round] fails it: one of the two
/// keeps its first value.
#[test]
fn the_parts_are_filled_side_by_side() {
    let mut kb = load_kb_with(&program(
        "  rule parts(?l: List[List[Bool]]) :- ?v <=> [?, ?], SortDomain[List[List[Bool]]].narrowAndFill(?v, ?l)\n",
    ));
    let got: Vec<String> = answers(&mut kb, "parts", 5).into_iter().map(|(a, _)| a).collect();
    assert_eq!(got.len(), 5, "{got:?}");
    let first_moves = got.iter().any(|a| a == "[[true], nil]");
    let second_moves = got.iter().any(|a| a == "[nil, [true]]");
    assert!(first_moves && second_moves, "{got:?}");
}

/// At a type parameter: of a rule that writes the requirement, where of two requirements the goal's
/// type says which; and of the rule's sort. [open] fails it, at load.
#[test]
fn a_goal_at_a_type_parameter_reads_the_requirement_there() {
    let mut kb = load_kb_with(&program(
        "  rule given[E](?x: E) :- SortDomain[E], raw(?v), SortDomain[E].narrow(?v, ?x, ?open), SortDomain.fillEach(?open)
  rule pair[A, B](?a: A, ?b: B) :- SortDomain[A], SortDomain[B], raw(?v), raw(?w), \
         SortDomain[A].narrow(?v, ?a, ?), SortDomain[B].narrowAndFill(?w, ?b)
  rule tested[E](?x: E, ?o: List[anthill.reflect.SortDomainTask]) :- SortDomain[E], SortDomain[E].check(?x, [], ?o)
  rule colour(?x: Colour) :- given(?x)
  rule int(?x: Int64) :- given(?x)
  rule both(?p: Int64) :- pair(?a, ?b), int(?a), colour(?b), ?p <=> ?a
  rule whole(?x: Colour) :- ?x <=> red, tested(?x, [])
  rule ofSort(?x: Colour) :- raw(?v), Wrap[Colour].inner(?v, ?x)
  rule ofSort2(?x: Colour) :- raw(?v), Wrap[Colour].outer(?v, ?x)
  rule ofSort3(?x: Colour) :- raw(?v), Wrap[Colour].second(?v, ?x)
  rule noType[E](?x: E, ?z: Int64) :- SortDomain[E], raw(?v), SortDomain.narrow(?v, ?z, ?)
  rule atInt(?z: Int64) :- noType(red, ?z)\n",
    ));
    for (relation, expected) in [("colour", "red"), ("int", "5"), ("both", "5"), ("whole", "red"), ("ofSort", "red"), ("ofSort2", "red"), ("ofSort3", "red"), ("atInt", "5")] {
        assert_eq!(answers(&mut kb, relation, 50), [(expected.to_string(), true)], "{relation}");
    }
}

/// A `check` written by hand calls a typed rule with a part that it narrows, at a type parameter
/// and at a type. [cond] fails it, at load.
#[test]
fn a_check_block_narrows_a_part_for_a_typed_call() {
    all_answer(&[
        ("differ", "?v", "?v <=> two(red, ?), SortDomain[Two[Colour]].narrowAndFill(?v, ?)", &["two(lo: red, hi: green)", "two(lo: red, hi: blue)"]),
        ("equal", "?v", "?v <=> two(red, red), SortDomain[Two[Colour]].narrowAndFill(?v, ?)", &[]),
        ("warmFirst", "?v", "?v <=> hot(?, blue), SortDomain[Hot].narrowAndFill(?v, ?)", &["hot(a: red, b: blue)"]),
        ("coldFirst", "?v", "?v <=> hot(green, blue), SortDomain[Hot].narrowAndFill(?v, ?)", &[]),
    ]);
}

/// A type argument that the goal leaves out is that of `?y`, for `?x` has no type. Passes
/// with each of the others backed out, by design: `narrow` is a rule as any other is.
#[test]
fn a_type_argument_left_out_is_the_typed_variables() {
    all_answer(&[("ints", "?y: List[Int64]", "src(?x), SortDomain[List].narrow(?x, ?y, ?)", &["[1, 2]"])]);
}

/// What the load refuses. The lines with no letter pass with each part backed out, by design: each
/// has a refusal of its own.
#[test]
fn the_load_refuses_other_forms() {
    let mut wrong: Vec<String> = Vec::new();
    for (body, expected) in [
        // At a type that provides no `SortDomain` there is no test to run.
        ("  rule q(?y) :- raw(?x), SortDomain[(Int64) -> Int64].narrow(?x, ?y, ?)", "no impl provides anthill.reflect.SortDomain"),
        ("  rule q(?y) :- raw(?x), SortDomain[Bool].fillEach([])", "`fillEach` is written with no type"),
        ("  rule q(?y) :- raw(?x), SortDomain.fillEach([1])", "expected SortDomainTask, got Int64"),
        ("  rule q(?y) :- raw(?x), SortDomain[Colour].narrow(?x, ?y)", "(3 positional), got 2 positional"),
        ("  rule q(?y: Int64) :- raw(?x), SortDomain[Colour].narrow(?x, ?y, ?)", "expected Colour, got Int64"),
        ("  rule q(?y) :- raw(?x), SortDomain[Colour].narrowAndFill(?x, ?y), isInts(?y)", "expected List[T = Int64], got Colour"),
        ("  rule q[E](?y: E) :- raw(?x), SortDomain[E].narrow(?x, ?y, ?)", "expected a requirement of `SortDomain` the clause declares"),
        ("  sort W[T]\n    entity w(v: T)\n    rule inner(?v, ?y: T) :- SortDomain[T].narrow(?v, ?y, ?)\n  end", "expected a requirement of `SortDomain` the clause declares"),
        ("  rule q[E](?x: E, ?z: Int64) :- SortDomain[E], raw(?v), SortDomain[E].narrowAndFill(?v, ?z)", "expected E, got Int64"),
        // … and a goal that calls a rule that narrows with the requirement of its sort is refused
        // where nothing tests, through a second rule of that sort too: [handed]; and through a rule that has two, and tests
        // with the second: [once].
        ("  rule q(?y: (Int64) -> Int64) :- raw(?x), Wrap[(Int64) -> Int64].inner(?x, ?y)", "requirement `SortDomain[Int64 -> Int64]`"),
        ("  rule q(?y: (Int64) -> Int64) :- raw(?x), Wrap[(Int64) -> Int64].outer(?x, ?y)", "requirement `SortDomain[Int64 -> Int64]`"),
        ("  rule q(?y: (Int64) -> Int64) :- raw(?x), Wrap[(Int64) -> Int64].second(?x, ?y)", "requirement `SortDomain[Int64 -> Int64]`"),
        (
            "  sort Q\n    entity q(c: Colour)\n    provides SortDomainFill[Q] where\n      rule fill(q(red)) :- true\n    end\n    \
             provides SortDomain[Q] where\n      rule check(q(red), ?r, ?r) :- true\n      rule narrow(?x, ?x, []) :- true\n    end\n  end",
            "a type does not write its own",
        ),
    ] {
        let errors = load_errors_of(&program(body));
        if !errors.iter().any(|e| e.contains(expected)) {
            wrong.push(format!("{body}\n  expected {expected}\n  got {errors:#?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
