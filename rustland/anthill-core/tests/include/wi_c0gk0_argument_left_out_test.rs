//! WI-20261225-C0GK0 stage 5, proposal 077.1 §5: A `SortDomain` GOAL THAT LEAVES A TYPE ARGUMENT
//! OUT IS AT THE TYPE OF ITS VALUE. A rule has only the type parameters of its head, so
//! `SortDomain[List].check(?l)` and `SortDomainFill[List].fill(?l)` take the argument of `List`
//! from the type that the rule gives `?l`, and the load refuses the goal where the rule gives none.
//! Before the stage each such goal was at a list of elements of any type.
//!
//! BACK-OUTS, measured 2026-12-30, each a temporary change of `typing/block_members.rs`:
//!
//! | the change | the tests it fails |
//! |---|---|
//! | [L] no goal is asked for its value's type (`goal_at_its_values_type` answers `None`) | `a_type_that_does_not_give_the_argument_is_refused`, `a_goal_whose_value_has_no_type_is_refused`, `a_query_is_held_to_the_same_rule`; and `a_goal_at_a_sort_with_no_type_argument_takes_it_from_its_value` of `wi_v69ps_s4_one_table_test` |
//! | [D] a goal that the load wrote is refused as a program's is (`of_the_load` is `false`) | none here; `a_field_type_that_leaves_a_parameter_unwritten_is_read` of `wi_v69ps_s4_one_table_test` |
//! | [Q] a query's goal is not asked (`lower_query_member_goals`) | `a_query_is_held_to_the_same_rule` |

use crate::common::{load_errors_of, load_kb_with, query_pattern_refusals, shown_pattern_rows};

const LEAVES_OUT: &str = "gives in full the type argument that `List` leaves out";

fn program(body: &str) -> String {
    format!(
        "namespace c0gk0.left\n  import anthill.prelude.{{Bool, Int64, List}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill}}\n{body}\nend\n"
    )
}

fn unconditional(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

/// THE ARGUMENT COMES FROM THE TYPE OF THE VALUE, written in the rule head (`listed`) or given by
/// another goal (`viaTyped`): each `fill` gives the lists of booleans, with a value in each element.
/// Before, the elements had none. `isBools` holds: `[true]` is a `List[Bool]`.
#[test]
fn the_argument_is_that_of_the_values_type() {
    let mut kb = load_kb_with(&program(
        "  rule listed(?l: List[Bool]) :- SortDomainFill[List].fill(?l)\n  \
           rule short(?l: List[Bool]) :- ?l <=> [?a]\n  \
           rule viaTyped(?l) :- short(?l), SortDomainFill[List].fill(?l)\n  \
           rule isBools(?n) :- ?n <=> 1, SortDomain[List].check([true])",
    ));
    assert_eq!(shown_pattern_rows(&mut kb, "c0gk0.left.viaTyped(?l)"), unconditional(&["[true]", "[false]"]));
    assert_eq!(shown_pattern_rows(&mut kb, "c0gk0.left.isBools(?n)"), unconditional(&["1"]));
    let first = crate::common::first_pattern_unary(&mut kb, "c0gk0.left.listed(?l)", 3);
    assert!(first.iter().all(|(_, unconditional)| *unconditional), "each element has a value: {first:?}");
}

/// A GOAL WHOSE VALUE HAS NO TYPE IS REFUSED, `check` and `fill` alike: the facts of `cand` hold
/// lists of two types, and the variable of `anyList` has none. THE CONTROL writes the argument.
#[test]
fn a_goal_whose_value_has_no_type_is_refused() {
    let facts = "  fact cand(1, [true])\n  fact cand(2, [3, 4])\n";
    for goal in [
        "  rule holdsList(?n) :- cand(?n, ?l), SortDomain[List].check(?l)",
        "  rule anyList(?l) :- SortDomainFill[List].fill(?l)",
        "  rule notList(?n) :- cand(?n, ?l), not(SortDomain[List].check(?l))",
    ] {
        let errs = load_errors_of(&program(&format!("{facts}{goal}")));
        assert_eq!(errs.len(), 1, "{goal}: {errs:#?}");
        assert!(errs[0].contains(LEAVES_OUT) && errs[0].contains("the rule gives no type"), "{goal}: {errs:#?}");
    }
    let mut kb = load_kb_with(&program(&format!(
        "{facts}  rule holdsList(?n) :- cand(?n, ?l), SortDomain[List[Bool]].check(?l)"
    )));
    assert_eq!(shown_pattern_rows(&mut kb, "c0gk0.left.holdsList(?n)"), unconditional(&["1"]));
}

/// A value of another sort gives no argument of `List`, and neither does one whose own type leaves
/// it out: the field `l: List` of `bag`. Each refusal says the type of the value.
#[test]
fn a_type_that_does_not_give_the_argument_is_refused() {
    for (rule, ty) in [
        ("  rule five(?n) :- ?n <=> 1, SortDomain[List].check(5)", "`Int64`"),
        (
            "  sort Bag\n    entity bag(l: List)\n  end\n  rule inBag(bag(?l)) :- SortDomainFill[List].fill(?l)",
            "`List`",
        ),
    ] {
        let errs = load_errors_of(&program(rule));
        assert_eq!(errs.len(), 1, "{rule}: {errs:#?}");
        assert!(errs[0].contains(LEAVES_OUT), "{rule}: {errs:#?}");
        assert!(errs[0].contains(&format!("got a value of the type {ty}")), "{rule}: {errs:#?}");
    }
}

/// A FIELD THAT LEAVES AN ARGUMENT OUT KEEPS ITS MEANING (kernel-language §5.2): `bag(l: List)`
/// holds a list of elements of any type, so one list holds bags of two kinds, and `anyBag(?b)`
/// waits, one conditional answer. The compiler's rule for `Bag` holds the goal that a program's
/// rule may not write.
#[test]
fn a_field_that_leaves_an_argument_out_keeps_its_meaning() {
    let mut kb = load_kb_with(&program(
        "  sort Bag\n    entity bag(l: List)\n  end\n  rule bags(?bs: List[Bag]) :- true\n  \
           rule twoKinds(?n) :- ?n <=> 1, bags([bag([true]), bag([3])])\n  rule anyBag(?b: Bag) :- true\n  \
           sort Two\n    entity two(first: Bool, l: List)\n  end\n  rule anyTwo(?t: Two) :- true",
    ));
    assert_eq!(shown_pattern_rows(&mut kb, "c0gk0.left.twoKinds(?n)"), unconditional(&["1"]));
    for goal in ["c0gk0.left.anyBag(?b)", "c0gk0.left.anyTwo(?t)"] {
        let rows = shown_pattern_rows(&mut kb, goal);
        assert!(!rows.is_empty() && rows.iter().all(|(_, unconditional)| !unconditional), "{goal}: {rows:?}");
    }
}

/// A QUERY'S GOAL IS HELD TO THE SAME RULE. THE CONTROL writes the argument.
#[test]
fn a_query_is_held_to_the_same_rule() {
    let mut kb = load_kb_with(&program("  fact one(1)"));
    let refused = query_pattern_refusals(&mut kb, "anthill.reflect.SortDomain[anthill.prelude.List].check(?l)");
    assert_eq!(refused.len(), 1, "{refused:#?}");
    assert!(refused[0].contains(LEAVES_OUT), "{refused:#?}");
    let full = "anthill.reflect.SortDomain[anthill.prelude.List[anthill.prelude.Bool]].check([true])";
    assert_eq!(query_pattern_refusals(&mut kb, full), Vec::<String>::new());
}
