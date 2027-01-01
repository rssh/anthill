//! WI-20261030-0JWYF — A TYPE WITH NO TERM FORM IS AN ERROR, NOT A DROPPED VALUE. Every site
//! that lowered a type (or a value in one) to a term and could not, dropped it or put a
//! placeholder in its place: a `⊥` under a `debug_assert!` (silent in release), a fresh
//! variable, a `false`, the type returned as it was. Now a reader whose question can be asked
//! of a value reads through the view, and one whose destination holds a term `expect`s it,
//! with what it read named (`value_to_term`'s doc has the argument and the measurement).
//!
//! The one place a program wrote a type with no term form was a `domain(?x, T)` goal's `T`. The
//! kernel has no such goal any more (077 S3b step 2, and 2027-01-01).
//!
//! ## Back-out
//!
//! Measured 2026-10-30:
//!
//! | put back | fails |
//! |---|---|
//! | a type's part with no term form lowered to `⊥` (`type_node_to_term`) | `a_type_holding_an_if_has_no_term`, `a_type_applied_to_an_if_has_no_term` (a debug-build panic) |
//!
//! The controls — [`a_check_over_a_type_answers`] and
//! [`a_type_holding_a_literal_lowers_either_way`] — pass under every one by design.

use std::rc::Rc;

use crate::common::{load_kb_with, query_unary};
use anthill_core::eval::Value;
use anthill_core::kb::node_occurrence::{value_to_term, Expr, NodeOccurrence, TypeChild};
use anthill_core::kb::term::{Literal, Term};
use anthill_core::span::{SourceId, SourceSpan};

const HEAD: &str = r#"
namespace test.jwyf.domain
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}
  fact one(1)
"#;

fn program(body: &str) -> String {
    format!("{HEAD}{body}\nend\n")
}

/// CONTROL — the test a program writes, `check` over a type, loads and holds where the value is
/// one.
#[test]
fn a_check_over_a_type_answers() {
    let mut kb = load_kb_with(&program("  rule r(?v) :- ?v <=> 1, SortDomain[T = Int64].check(?v, [], ?)"));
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
