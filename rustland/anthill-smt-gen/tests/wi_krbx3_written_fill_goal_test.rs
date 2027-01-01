//! WI-20261221-KRBX3 — A `fill` GOAL THAT A PROGRAM WRITES, in a rule the prover reads. Proposal
//! 060 has a rule name the type of a new variable so: `SortDomainFill[Float].fill(?w)`. At a type
//! that has an SMT sort it says that `?w` is a value of the type and nothing more, as a typed
//! variable of the head does. Every test here but the last FAILS with `Emitter::scalar_fill` left
//! out: the goal is "unhandled body goal functor".

use super::common::load_kb_with;
use anthill_smt_gen::emit_satisfiability_check;

const SOURCE: &str = r#"
namespace test.krbx3.fill
  import anthill.prelude.{Bool, Float, String}
  import anthill.prelude.PartialOrd.{gte}
  import anthill.reflect.{SortDomainFill}

  rule written: gte(?b, 1.0) :- SortDomainFill[Float].fill(?b), gte(?b, 1.0)
  rule plain: gte(?b, 1.0) :- gte(?b, 1.0)

  rule sameBool: ?a <=> ?b :- SortDomainFill[Bool].fill(?a), ?b <=> ?a
  rule sameFloat: ?a <=> ?b :- SortDomainFill[Float].fill(?a), ?b <=> ?a

  sort Scope[T]
    requires anthill.prelude.PartialOrd[T]
    rule atParameter: gte(?x: T, ?x) :- SortDomainFill[T].fill(?b), ?c <=> ?b
  end

  rule unread: gte(?b, 1.0) :- SortDomainFill[String].fill(?s), gte(?b, 1.0)
end
"#;

fn document(rule: &str) -> Result<String, String> {
    emit_satisfiability_check(&load_kb_with(SOURCE), &format!("test.krbx3.fill.{rule}")).map_err(|e| e.message)
}

/// The assertions of a document, without the lines that name the rule.
fn assertions(rule: &str) -> Vec<String> {
    let text = document(rule).expect(rule);
    text.lines().filter(|line| line.contains("(assert")).map(str::to_owned).collect()
}

/// THE GOAL ADDS NO ASSERTION. The control is `plain`, the same rule without the goal.
#[test]
fn a_written_fill_goal_adds_no_assertion() {
    let written = assertions("written");
    assert!(!written.is_empty());
    assert_eq!(written, assertions("plain"));
}

/// THE GOAL GIVES ITS VARIABLE THE SORT. No other goal of `sameBool` names a type. The control is
/// `sameFloat`, the same rule at another type.
#[test]
fn a_written_fill_goal_gives_its_variable_the_sort() {
    let sorts = |rule: &str| -> Vec<String> {
        let text = document(rule).expect(rule);
        text.lines()
            .filter(|line| line.starts_with("(declare-const var_"))
            .map(|line| line.rsplit(' ').next().unwrap().trim_end_matches(')').to_owned())
            .collect()
    };
    // `<=>` makes the two variables one.
    assert_eq!(sorts("sameBool"), ["Bool"]);
    assert_eq!(sorts("sameFloat"), ["Real"]);
}

/// AT A TYPE PARAMETER of the enclosing sort the variable is of the parameter's own sort, as `?x: T`
/// is. FAILS with `Emitter::seed_bounds` not reading the goal: nothing gives `?b` a sort, and the
/// goal is "unhandled".
#[test]
fn a_written_fill_goal_at_a_type_parameter_gives_the_parameters_sort() {
    let text = document("Scope.atParameter").expect("the goal is read");
    let sorts: Vec<&str> = text.lines().filter(|line| line.starts_with("(declare-const var_")).collect();
    assert!(!sorts.is_empty(), "{text}");
    assert!(sorts.iter().all(|line| line.ends_with(" test.krbx3.fill.Scope.T)")), "{text}");
}

/// A type with no SMT sort is not left out in silence.
#[test]
fn a_fill_goal_at_a_type_with_no_smt_sort_is_an_error() {
    let message = document("unread").expect_err("`String` has no SMT sort");
    assert!(message.contains("unhandled body goal functor"), "{message}");
}
