//! WI-20261221-KRBX3 stage S4 — A RULE WHOSE HEAD BUILDS AN ENTITY THAT HAS FACTS TOO. A goal of the
//! entity is at one type, and it selects the facts and the rules by that type. A rule that writes
//! a requirement gets it from the goal, as a rule of any relation does.
//!
//! BACKED OUT 2027-01-01, each part alone (the results are at the tests):
//!
//! * [pass] a goal of an entity passes its rules nothing (`relation_goal_callee`);
//! * [type] the parameters that a goal of an entity fixes are not read off its type
//!   (`entity_params_at_goal`);
//! * [inside] a rule is filed at the types of its head's own variables only, and not of those inside an
//!   argument (`at_the_types_of_vars`);
//! * [call] a call in a head is read as a sort of its operation's name (`value_type_term_d`).

use crate::common::{load_errors_of, load_kb_with, shown_pattern_rows};

/// One fact of `Cell[Int64]`, the line `inside` in the sort, and the lines `outside`.
fn cells(inside: &str, outside: &str) -> String {
    format!(
        "namespace krbx3n
  import anthill.prelude.{{Int64, String, Option}}
  import anthill.prelude.Option.{{some, none}}
  import anthill.reflect.SortDomain
  sort Cell[E]
    entity cell(v: Option[E], id: Int64)
    operation same(x: E) -> E = x
    {inside}
  end
  import krbx3n.Cell.{{cell, same}}
  fact cell(some(3), 6)
  {outside}
end
"
    )
}

const OF_SIX: &str = "rule cell(some(?x), 5) :- SortDomain[E], cell(some(?x), 6)";

fn answers(source: &str, query: &str) -> Vec<(String, bool)> {
    shown_pattern_rows(&mut load_kb_with(source), query)
}

fn one(value: &str) -> Vec<(String, bool)> {
    vec![(value.to_string(), true)]
}

/// The rule takes `SortDomain[E]` from a query, from a rule of the sort, and from rules outside it with
/// a type argument, with a typed argument, and with a type parameter of their own. Fails with [pass]:
/// the rule of the sort has the answer with a condition; and with [type]: the query has none.
/// CONTROL: at `String` there is no answer.
#[test]
fn a_rule_of_an_entity_gets_its_requirement_from_the_goal() {
    let of_sort = format!("{OF_SIX}\n    rule at(?v: Option[E]) :- SortDomain[E], cell(?v, 5)");
    let outside = "rule written(?v: Option[Int64]) :- Cell[Int64].cell(?v, 5)
  rule typed(?v: Option[Int64]) :- cell(?v, 5)
  rule own[B](?v: Option[B]) :- SortDomain[B], cell(?v, 5)
  rule ints(?v: Option[Int64]) :- own(?v)";
    let program = cells(&of_sort, outside);
    for goal in [
        "Cell[anthill.prelude.Int64].cell(?v, 5)",
        "Cell[anthill.prelude.Int64].at(?v)",
        "written(?v)",
        "typed(?v)",
        "ints(?v)",
    ] {
        assert_eq!(answers(&program, &format!("krbx3n.{goal}")), one("some(value: 3)"), "{goal}");
    }
    assert_eq!(answers(&program, "krbx3n.Cell[anthill.prelude.String].cell(?v, 5)"), []);
}

/// A rule that writes no requirement passes none, and is refused at load. Fails with [pass]: it loads.
/// CONTROL: `at` of the test above, which writes it.
#[test]
fn a_rule_that_passes_no_requirement_to_an_entity_is_refused() {
    let errors = load_errors_of(&cells(&format!("{OF_SIX}\n    rule at(?v: Option[E]) :- cell(?v, 5)"), ""));
    assert!(errors.iter().any(|e| e.contains("requirement of `SortDomain`")), "{errors:?}");
}

/// A rule outside the sort gives a `Cell[Int64]`, for `?x` is an `Int64`, and so it answers no goal at
/// `Cell[String]`. Fails with [inside]: `some(3)` is an answer there. CONTROL: the goal at `Int64`.
#[test]
fn a_rule_of_an_entity_answers_at_the_type_that_it_gives() {
    let program = cells("", "rule cell(some(?x), 5) :- cell(some(?x), 6), ?x <=> 3");
    assert_eq!(answers(&program, "krbx3n.Cell[anthill.prelude.Int64].cell(?v, 5)"), one("some(value: 3)"));
    assert_eq!(answers(&program, "krbx3n.Cell[anthill.prelude.String].cell(?v, 5)"), []);
}

/// A call in the head is a value of the type that its operation gives. Fails with [call]: there is no
/// answer; and with [pass], as the first test. CONTROL: the same call in the body.
#[test]
fn a_call_in_the_head_of_a_rule_of_an_entity_is_no_type() {
    for (head, body, value) in [
        ("same(?x)", "", "some(value: same(3))"),
        ("?y", ", ?y <=> same(?x)", "some(value: 3)"),
    ] {
        let rule = format!("rule cell(some({head}), 5) :- SortDomain[E], cell(some(?x), 6){body}");
        let query = "krbx3n.Cell[anthill.prelude.Int64].cell(?v, 5)";
        assert_eq!(answers(&cells(&rule, ""), query), one(value), "{head}");
    }
}
