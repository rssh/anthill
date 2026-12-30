//! AN OPERATION'S BODY IS ITS ONE DEFINITION (kernel-language §2; the design,
//! `docs/design/abstract-interpreter-and-rules.md` §3.4). The loader stores no equation of it: what
//! a proof needs is derived from the typed body when the proof asks.
//!
//! It stored one until 2026-12-28, `op(?p1, …) = body` for every operation with a body, made of a
//! second conversion of the body, to a term. MEASURED before it was removed, with none stored, over
//! the whole workspace: 9 of 14 036 tests failed, each a test that read the stored equation itself,
//! and no goal and no proof answered otherwise. The resolver drops an unconditional equation from
//! the candidates of a goal, one with no `@[simp]` rewrites nothing, and no name reaches its label.
//! Of 501 operations of the library and the examples, 298 stored another expression than the
//! typed body: a `match`, `let`, `if` or `lambda` with its parts by position, where `reflect`
//! names them, and `not` as the resolver's, where the body has `Bool`'s.
//!
//! A LAW THAT A PROGRAM WRITES IS ANOTHER THING, and is stored as before: of an operation with no
//! body it is all a proof has (`a_proof_over_abstract_operations_test` of `anthill-cli`).

use anthill_core::eval::Value;
use anthill_core::intern::Symbol;
use anthill_core::kb::node_occurrence::Expr;
use anthill_core::kb::term::Term;
use anthill_core::kb::{KnowledgeBase, RuleId};

use crate::common::load_kb_with as load_with;

const SRC: &str = r#"
namespace test.op_eq
  import anthill.prelude.{Int64}
  import anthill.prelude.Numeric.{add}
  operation double(x: Int64) -> Int64 = add(x, x)
  sort Spec
    sort T = ?
    operation size(x: T) -> Int64
    operation grow(x: T) -> T
    operation plain(x: T) -> Int64
    rule size_grow: Spec.size(Spec.grow(?x)) <=> add(Spec.size(?x), 1)
  end
end
"#;

/// Every clause the KB holds whose head is an equation of `op`: `op(…) = …`, `op(…) <=> …`.
fn equations_of(kb: &KnowledgeBase, op: Symbol) -> Vec<RuleId> {
    let connectives = ["anthill.prelude.PartialEq.eq", "anthill.kernel.unify"]
        .map(|name| kb.try_resolve_symbol(name).expect("the connective"));
    kb.live_rule_ids_iter()
        .filter(|&rid| {
            let Value::Term { id: head, .. } = kb.rule_head_value(rid) else {
                return false;
            };
            let Term::Fn {
                functor, pos_args, ..
            } = kb.get_term(*head)
            else {
                return false;
            };
            connectives.contains(functor)
                && pos_args.first().is_some_and(|&subject| {
                    matches!(kb.get_term(subject), Term::Fn { functor, .. } if *functor == op)
                })
        })
        .collect()
}

/// FAILS with the stored equation back. CONTROL, either way: the law written of a body-less
/// operation is a clause, so the walk finds one where there is one.
#[test]
fn an_operation_with_a_body_stores_no_equation() {
    let kb = load_with(SRC);
    let double = kb.resolve_symbol("test.op_eq.double");
    assert!(kb.op_body_node(double).is_some(), "it has its body");
    assert_eq!(equations_of(&kb, double), []);
    let size = kb.resolve_symbol("test.op_eq.Spec.size");
    assert_eq!(equations_of(&kb, size).len(), 1, "CONTROL: the written law");
}

/// What a proof reads: the equation, derived from the body when it is asked for.
#[test]
fn its_definition_is_derived_from_the_body() {
    let mut kb = load_with(SRC);
    let double = kb.resolve_symbol("test.op_eq.double");
    let equations = kb
        .op_defining_equations(double)
        .expect("a pure body with no `match`");
    assert_eq!(equations.len(), 1);
    assert!(equations[0].guards.is_empty());
    let Some(Expr::Apply { functor, .. }) = equations[0].result.as_expr() else {
        panic!("`add(x, x)` is a call");
    };
    assert_eq!(kb.local_name_of(*functor), "add");
}

/// An operation with no body and no law has no equation, and nothing derives one.
#[test]
fn an_operation_with_no_body_and_no_law_has_no_equation() {
    let mut kb = load_with(SRC);
    let plain = kb.resolve_symbol("test.op_eq.Spec.plain");
    assert_eq!(equations_of(&kb, plain), []);
    assert!(kb.op_defining_equations(plain).is_none());
}
