//! WI-20260926-QCJ0B — the INTERIM for a set literal in a value slot: it is a construction
//! through `Set` naming none of its providers, so it is UNREDUCED, as `Set.insert(Set.empty(),
//! 1)` is (068 §2.3), and a comparison over it is undecided, never false.
//!
//! Before it a rule-body literal was compared AS WRITTEN: `{1, 2} = {2, 1}` answered no
//! solutions, `not({1, 2} = {2, 1})` held — a falsehood NAF proved — and an operation body's
//! `{1, 2} = {2, 1}` evaluated to `false` (measured on 0441d9975). `Set`'s own `eq` rules match
//! `insert` / `empty` chains, never a literal. WI-20261130-DYA44 replaces this with the ladder
//! decided with the user 2026-11-30: typing builds the literal through `HashSet` where the
//! element type provides `Hash`, else `SortedSet` where it provides `Ord`, else refuses it at
//! load; these rows then answer their truth.
//!
//! The goal it is asked of is a call of one of `Set`'s operations — `=` and `neq` reach `Set.eq`
//! by sub-resolution, an operation body through the bridge, `Set.contains({1, 2}, 1)` as itself
//! — and not every literal a value slot holds: the same `{…}` spells an effect row and a
//! reflected form, which are data (seven `wi_tests` rows measured that when it was asked of
//! every literal; they are this file's wider control).
//!
//! BACK-OUT (`is_set_operation_over_a_literal` answering `false`, `kb/resolve/evaluate.rs`;
//! measured on a binary of this file alone): five rows FAIL, each with the answer it had
//! before — `equality_over_a_literal_is_undecided` (0, 0), `not_over_a_literal_comparison_is_
//! undecided` (1, 1), `a_literal_inside_a_value_is_undecided_too` (0, 0), `a_set_operation_over_
//! a_literal_is_undecided` (0, 0), `an_operation_body_comparison_is_refused_as_undecided`
//! (`false`). The four others are CONTROLS and pass either way by design: reflexivity answers
//! before `Set.eq` is reached (in a rule body and in an operation body), `===` compares as
//! written, a binding holds the literal as the term it is, a list and a tuple literal are values
//! the walk builds, and a fact's literal is data.

use anthill_core::eval::HostValue;
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

use crate::common::{interp_for, load_kb_with, pattern_answer_counts};

const SRC: &str = r#"
namespace test.qcj0b
  import anthill.prelude.{Set, Int64, Bool, Option}

  rule litEq(1) :- {1, 2} = {2, 1}
  rule litNot(1) :- not({1, 2} = {2, 1})
  rule litNeq(1) :- {1, 2} != {2, 1}
  rule litSame(1) :- {1, 2} = {1, 2}
  rule litNested(1) :- Option.some({1, 2}) = Option.some({2, 1})
  rule litStruct(1) :- {1, 2} === {2, 1}
  rule litContains(1) :- Set.contains({1, 2}, 1)
  rule litBoundContains(1) :- ?s <=> {1, 2}, Set.contains(?s, 1)
  rule litBind(?s) :- ?s <=> {1, 2}

  operation diff() -> Bool = {1, 2} = {2, 1}
  operation same() -> Bool = {1, 2} = {1, 2}
  rule viaOp(?b) :- ?b <=> diff()

  rule listEq(1) :- [1, 2] = [1, 2]
  rule listNe(1) :- [1, 2] = [2, 1]
  rule tupleEq(1) :- (1, 2) = (1, 2)
  rule tupleNe(1) :- (1, 2) = (2, 1)

  fact held({1, 2})
  rule heldAsData(?s) :- held(?s)
end
"#;

/// `(0, 1)`: no definite answer, one undecided.
const UNDECIDED: (usize, usize) = (0, 1);
/// `(1, 1)`: one definite answer.
const HOLDS: (usize, usize) = (1, 1);
/// `(0, 0)`: no answer at all — a definite refutation.
const REFUTED: (usize, usize) = (0, 0);

fn counts(kb: &mut KnowledgeBase, rule: &str) -> (usize, usize) {
    pattern_answer_counts(kb, &format!("test.qcj0b.{rule}(?r)"))
}

// ── a comparison over a rule-body literal is undecided ────────────────────

#[test]
fn equality_over_a_literal_is_undecided() {
    let mut kb = load_kb_with(SRC);
    // Before: (0, 0), refuted though the two are one set.
    assert_eq!(counts(&mut kb, "litEq"), UNDECIDED, "{{1, 2}} = {{2, 1}}");
}

#[test]
fn not_over_a_literal_comparison_is_undecided() {
    let mut kb = load_kb_with(SRC);
    // Before: (1, 1) — NAF proved `not({1, 2} = {2, 1})`, a falsehood.
    assert_eq!(counts(&mut kb, "litNot"), UNDECIDED, "not({{1, 2}} = {{2, 1}})");
    // Before: (1, 1), the same falsehood through `neq`.
    assert_eq!(counts(&mut kb, "litNeq"), UNDECIDED, "{{1, 2}} != {{2, 1}}");
}

#[test]
fn a_literal_inside_a_value_is_undecided_too() {
    let mut kb = load_kb_with(SRC);
    // Before: (0, 0) — the derived `Option` equality reached `Set`'s `eq` with two literals.
    assert_eq!(counts(&mut kb, "litNested"), UNDECIDED, "some({{1, 2}}) = some({{2, 1}})");
}

#[test]
fn a_set_operation_over_a_literal_is_undecided() {
    let mut kb = load_kb_with(SRC);
    // `Set`'s own `contains` rules match no literal.
    assert_eq!(counts(&mut kb, "litContains"), UNDECIDED, "Set.contains({{1, 2}}, 1)");
    // The literal reached through a binding is the same literal.
    assert_eq!(
        counts(&mut kb, "litBoundContains"),
        UNDECIDED,
        "?s <=> {{1, 2}}, Set.contains(?s, 1)",
    );
}

// ── an operation body's comparison ────────────────────────────────────────

#[test]
fn an_operation_body_comparison_is_refused_as_undecided() {
    let mut i = interp_for(SRC);
    // Before: Ok(false). The evaluator's `=` over two `Set`s reaches `Set.eq`, which only the
    // bridge runs, and the bridge's goal reads its arguments through the walk.
    match i.call("test.qcj0b.diff", &HostValue::all(&[])).map(|h| h.value) {
        Err(e) => assert!(
            format!("{e:?}").contains("could not be decided"),
            "diff(): an undecided comparison, not another error; got {e:?}",
        ),
        Ok(v) => panic!("diff(): must not decide {{1, 2}} = {{2, 1}}; got {v:?}"),
    }
    // And from a rule body, where the call it makes is undecided with it. Before: `?b = false`.
    let mut kb = load_kb_with(SRC);
    assert_eq!(counts(&mut kb, "viaOp"), UNDECIDED, "?b <=> diff()");
}

#[test]
fn an_operation_body_comparing_one_literal_with_itself_holds() {
    // Passes either way: the evaluator's reflexivity answers before any `eq` is reached,
    // `Set` providing `Eq`.
    let mut i = interp_for(SRC);
    let v = i
        .call("test.qcj0b.same", &HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("same(): {e:?}"));
    assert_eq!(v.literal_bool(i.kb()), Some(true), "same() = {v:?}");
}

// ── controls: nothing else moves ──────────────────────────────────────────

#[test]
fn reflexivity_structure_and_binding_read_the_literal_as_before() {
    let mut kb = load_kb_with(SRC);
    // `Set` provides `Eq`, whose law makes identical operands equal before `Set.eq` is asked.
    assert_eq!(counts(&mut kb, "litSame"), HOLDS, "{{1, 2}} = {{1, 2}}");
    // `===` compares as written, and these two are written apart.
    assert_eq!(counts(&mut kb, "litStruct"), REFUTED, "{{1, 2}} === {{2, 1}}");
    // `<=>` binds the literal; only a `Set` operation reading it is undecided.
    assert_eq!(counts(&mut kb, "litBind"), HOLDS, "?s <=> {{1, 2}}");
}

#[test]
fn list_and_tuple_literals_are_values_as_before() {
    let mut kb = load_kb_with(SRC);
    assert_eq!(counts(&mut kb, "listEq"), HOLDS, "[1, 2] = [1, 2]");
    assert_eq!(counts(&mut kb, "listNe"), REFUTED, "[1, 2] = [2, 1]");
    assert_eq!(counts(&mut kb, "tupleEq"), HOLDS, "(1, 2) = (1, 2)");
    assert_eq!(counts(&mut kb, "tupleNe"), REFUTED, "(1, 2) = (2, 1)");
}

#[test]
fn a_literal_held_as_data_is_matched_as_written() {
    // A head is data (068 §1.3): the fact's literal is not a value slot.
    let mut kb = load_kb_with(SRC);
    assert_eq!(counts(&mut kb, "heldAsData"), HOLDS, "held(?s)");
}
