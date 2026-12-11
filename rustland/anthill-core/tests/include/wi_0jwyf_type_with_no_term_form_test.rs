//! WI-20261030-0JWYF — A TYPE WITH NO TERM FORM IS AN ERROR, NOT A DROPPED VALUE. Every site
//! that lowered a type (or a value in one) to a term and could not, dropped it or put a
//! placeholder in its place: a `⊥` under a `debug_assert!` (silent in release), a fresh
//! variable, a `false`, the type returned as it was. Now a reader whose question can be asked
//! of a value reads through the view, and one whose destination holds a term `expect`s it,
//! with what it read named (`value_to_term`'s doc has the argument and the measurement).
//!
//! The one place a program wrote a type with no term form was a `domain(?x, T)` goal's `T`
//! in a clause — `lambda () -> 1`, an `if` — which the grammar admits because the goal's
//! operands are terms. The clause typing narrowed nothing from it and the goal held of
//! nothing, so `domain(?v, lambda () -> 1)` loaded and answered no rows, and
//! `not(domain(?v, lambda () -> 1))` held. It was refused at the `T`, wherever the goal stood.
//!
//! 077 S3b step 2 (user, 2026-12-10) took the written `domain` goal out of the language: the
//! kernel's own type test is refused wherever a program writes it, at the goal, and the refusal
//! names its repair, `SortDomain[T = X].check(?x)`, where `X` is a type with no variable or the
//! enclosing sort's parameter (`refuse_written_type_test`). A `T` with no term form is one it
//! names no repair for, saying the `T` "is no type"; so is a `T` that holds a variable ("Refused,
//! no repair"). Each row below keeps its program and asserts that refusal, at the goal's place.
//!
//! ## Back-out
//!
//! The refusal is measured in `wi_v69ps_s3b2_written_type_test_test`'s table; with it backed out
//! (`refuse_written_type_test` returns `false`), every `…_is_refused` row here fails: the goal
//! loads. Measured 2026-10-30, before step 2, for the lowering below:
//!
//! | put back | fails |
//! |---|---|
//! | a type's part with no term form lowered to `⊥` (`type_node_to_term`) | `a_type_holding_an_if_has_no_term`, `a_type_applied_to_an_if_has_no_term` (a debug-build panic) |
//!
//! The controls — [`a_check_over_a_type_answers`] and
//! [`a_type_holding_a_literal_lowers_either_way`] — pass under every one by design.

use std::rc::Rc;

use crate::common::{load_errors_of, load_kb_with, query_unary};
use anthill_core::eval::Value;
use anthill_core::kb::node_occurrence::{value_to_term, Expr, NodeOccurrence, TypeChild};
use anthill_core::kb::term::{Literal, Term};
use anthill_core::span::{SourceId, SourceSpan};

/// The errors of `src`, asserted to hold one refusal of a written `domain` goal at `line:col`
/// — the location an embedded source's error starts with — naming no repair, because its type
/// `ty` `why` ("is no type", "holds a variable").
fn assert_domain_goal_refused(src: &str, ty: &str, why: &str, at: &str) {
    let errors = load_errors_of(src);
    let expected = format!(
        "type mismatch in domain.goal (type-test): expected the type test a program writes, \
         `SortDomain[T = X].check(…)`, its `X` the enclosing sort's parameter or a type with no \
         variable that a `SortDomain` provision answers, got `anthill.kernel.domain`, the kernel's \
         own test, which a program does not write, at `{ty}`, which {why}"
    );
    let at = format!("{at} ");
    assert!(
        errors.iter().any(|e| e.starts_with(&at) && e.contains(&expected)),
        "`{expected}` at {at}, got {errors:#?}"
    );
}

const HEAD: &str = r#"
namespace test.jwyf.domain
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}
  import anthill.kernel.{domain, or}
  fact one(1)
"#;

fn program(body: &str) -> String {
    format!("{HEAD}{body}\nend\n")
}

#[test]
fn a_domain_goal_whose_type_is_a_lambda_is_refused() {
    assert_domain_goal_refused(
        &program("  rule r(?v) :- ?v <=> 1, domain(?v, lambda () -> 1)"),
        "lambda () -> 1",
        "is no type",
        "7:27:",
    );
}

#[test]
fn a_domain_goal_whose_type_is_an_if_is_refused() {
    assert_domain_goal_refused(
        &program("  rule r(?v) :- ?v <=> 1, domain(?v, if true then Int64 else String)"),
        "if true then Int64 else String",
        "is no type",
        "7:27:",
    );
}

#[test]
fn a_domain_goal_under_a_negation_whose_type_is_a_lambda_is_refused() {
    assert_domain_goal_refused(
        &program("  rule r(?v) :- ?v <=> 1, not(domain(?v, lambda () -> 1))"),
        "lambda () -> 1",
        "is no type",
        "7:31:",
    );
}

#[test]
fn a_domain_goal_in_a_disjunction_whose_type_is_a_lambda_is_refused() {
    assert_domain_goal_refused(
        &program("  rule r(?v) :- ?v <=> 1, or(domain(?v, lambda () -> 1), domain(?v, Int64))"),
        "lambda () -> 1",
        "is no type",
        "7:30:",
    );
}

#[test]
fn a_domain_goal_under_a_discharge_whose_type_is_an_if_is_refused() {
    assert_domain_goal_refused(
        &program(
            "  rule r(?v) :- ?v <=> 1, (forall(?w), one(?w) -: domain(?w, if true then Int64 else String))",
        ),
        "if true then Int64 else String",
        "is no type",
        "7:51:",
    );
}

/// A constraint's body is a written goal as a rule's is.
#[test]
fn a_domain_goal_in_a_constraint_whose_type_is_a_lambda_is_refused() {
    assert_domain_goal_refused(
        &program("  constraint c: no ?x: one(?x) -: domain(?x, lambda () -> 1)"),
        "lambda () -> 1",
        "is no type",
        "7:35:",
    );
}

/// A `domain` goal over a variable, which loaded before step 2 and was the run's to decide
/// (class (d) of the design doc's C6, "Refused, no repair").
#[test]
fn a_domain_goal_over_a_variable_is_refused() {
    assert_domain_goal_refused(
        &program("  rule r(?v, ?t) :- ?v <=> 1, ?t <=> Int64, domain(?v, ?t)"),
        "?t",
        "holds a variable",
        "7:45:",
    );
}

/// CONTROL — the test a program writes, `check` over a type, loads and holds where the value is
/// one, as `domain(?v, Int64)` did before step 2.
#[test]
fn a_check_over_a_type_answers() {
    let mut kb = load_kb_with(&program("  rule r(?v) :- ?v <=> 1, SortDomain[T = Int64].check(?v)"));
    let answers = query_unary(&mut kb, "test.jwyf.domain.r");
    assert!(
        matches!(answers.as_slice(), [(Value::Int(1), true)]),
        "r(?v) answers 1, got {answers:?}"
    );
}

// ── the lowering itself: a type whose part has no term form has none ─────────────────────

fn span() -> SourceSpan {
    SourceSpan::new(SourceId::from_raw(0), 0, 0)
}

fn expr(e: Expr) -> Rc<NodeOccurrence> {
    NodeOccurrence::new_expr(e, span(), None)
}

/// `if true then 1 else 2`, as a clause or a body holds it.
fn an_if() -> Rc<NodeOccurrence> {
    expr(Expr::If {
        condition: expr(Expr::Const(Literal::Bool(true))),
        then_branch: expr(Expr::Const(Literal::Int(1))),
        else_branch: expr(Expr::Const(Literal::Int(2))),
    })
}

/// A value in a type that is an `if` has no term form, so the type has none: `Err`, which
/// its reader decides on. It was a `⊥` standing in that part, behind a `debug_assert!`.
#[test]
fn a_type_holding_an_if_has_no_term() {
    let mut kb = load_kb_with(&program(""));
    let denoted = kb.make_denoted_occ(an_if(), span(), None);
    assert!(
        value_to_term(&mut kb, &Value::Node(denoted)).is_err(),
        "a denoted `if` has no term form"
    );
}

/// …and so has a type applied to one: the part's `None` is the whole type's.
#[test]
fn a_type_applied_to_an_if_has_no_term() {
    let mut kb = load_kb_with(&program(""));
    let denoted = kb.make_denoted_occ(an_if(), span(), None);
    let list = kb.make_sort_ref_by_name("anthill.prelude.List");
    let t = kb.intern("T");
    let applied =
        kb.make_parameterized_occ(TypeChild::Interned(list), vec![(t, TypeChild::Node(denoted))], span(), None);
    assert!(
        value_to_term(&mut kb, &Value::Node(applied)).is_err(),
        "`List[T = denoted(if …)]` has no term form"
    );
}

/// CONTROL — a literal in a type lowers, as it always did: `denoted(3)`.
#[test]
fn a_type_holding_a_literal_lowers_either_way() {
    let mut kb = load_kb_with(&program(""));
    let denoted = kb.make_denoted_occ(expr(Expr::Const(Literal::Int(3))), span(), None);
    let t = value_to_term(&mut kb, &Value::Node(denoted)).expect("a denoted literal lowers");
    let Term::Fn { named_args, .. } = kb.get_term(t).clone() else {
        panic!("`denoted(3)` is an application, got {:?}", kb.get_term(t))
    };
    assert!(
        named_args
            .iter()
            .any(|(_, a)| matches!(kb.get_term(*a), Term::Const(Literal::Int(3)))),
        "the literal is the denoted value, got {named_args:?}"
    );
}
