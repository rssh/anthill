//! WI-20260926-QCJ0B — `Set` is a spec its providers implement (decided with the user
//! 2026-11-30): it has no implementation of its own, every operation but `empty` is dispatched
//! on its first argument, and the stdlib's provider is `HashSet`. A set literal that is a set's
//! value is built by the provider its element type selects — `HashSet` where it provides
//! `Hash`; no list-backed fallback — desugared by typing to `HashSet.insert(… HashSet.empty[T =
//! X]() …, e)`, in an operation body and in a rule's own term alike.
//!
//! Before it `Set`'s `eq` / `subset` / `contains` were relational rules over the unevaluated
//! `insert` / `empty` algebra: since proposal 068 they met no call, so every comparison over a
//! chain was undecided, and they met a literal never, so `{1, 2} = {2, 1}` answered no
//! solutions in a rule body and `not(...)` over it held (WI-20260926-QCJ0B's interim made that
//! undecided, 036b8e4da). Now each comparison answers its truth.
//!
//! What a rule body does not yet answer is pinned UNDECIDED, never false: a `Set` call a
//! provider's member answers, used as a `Set`, and a variable bound to a provider's value passed
//! at `Set` — a rule body pairs at load only an argument the call's text types
//! (WI-20261130-VB19N).
//!
//! BACK-OUTS, each measured on a binary of this file alone (the source restored and checked by
//! hash after each), stated at the rows they fail:
//!  1. The ladder off — `literal_is_a_set_value` answering `false`, so a literal is the
//!     `SetLiteral` term again: six rows fail; the controls, `set_empty_written_alone_is_refused`
//!     and the VB19N pins (undecided under the interim too) pass.
//!  2. A member's result read at its declaration — `member_result_at_call` returning the
//!     declared type: `SRC` is refused at load (`Set.intersection` / `union` / `difference`,
//!     "`Hash[T = HashSet.T]` beneath it does not hold"), so its five rows fail; the four over
//!     another fixture pass.

use anthill_core::eval::HostValue;
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

use crate::common::{interp_for, load_errors_of, load_kb_with, pattern_answer_counts};

const SRC: &str = r#"
namespace test.qcj0b
  import anthill.prelude.{Set, HashSet, Int64, Bool, Option}

  operation eq12() -> Bool = {1, 2} = {2, 1}
  operation eq13() -> Bool = {1, 2} = {1, 3}
  operation neq12() -> Bool = {1, 2} != {2, 1}
  operation has2() -> Bool = Set.contains({1, 2}, 2)
  operation has3() -> Bool = Set.contains({1, 2}, 3)
  operation inter() -> Bool = Set.intersection({1, 2}, {2}) = {2}
  operation uni() -> Bool = Set.union({1}, {2}) = {1, 2}
  operation diff() -> Bool = Set.difference({1, 2}, {2}) = {1}
  operation sub() -> Bool = Set.subset({1}, {1, 2})
  operation nested() -> Bool = Option.some({1, 2}) = Option.some({2, 1})
  operation typed() -> Set[T = Int64] = {3, 4}
  operation viaTyped() -> Bool = Set.contains(typed(), 4)
  operation none() -> Set[T = Int64] = {}
  operation inNone() -> Bool = Set.contains(none(), 1)
  operation same(a: Set[T = Int64], b: Set[T = Int64]) -> Bool = a = b
  operation sameAtSet() -> Bool = same({1, 2}, {2, 1})
  operation apartAtSet() -> Bool = same({1, 2}, {3})
  operation emptyAtHashSet() -> HashSet[T = Int64] = {}
  operation inEmptyHashSet() -> Bool = HashSet.contains(emptyAtHashSet(), 1)
  operation letAtHashSet() -> Bool =
    let s: HashSet[T = Int64] = {1, 2}
    HashSet.contains(s, 2)

  rule rEq(1) :- {1, 2} = {2, 1}
  rule rEq13(1) :- {1, 2} = {1, 3}
  rule rNot(1) :- not({1, 2} = {2, 1})
  rule rNeq(1) :- {1, 2} != {2, 1}
  rule rHas(1) :- Set.contains({1, 2}, 2)
  rule rHasNot(1) :- Set.contains({1, 2}, 3)
  rule rNested(1) :- Option.some({1, 2}) = Option.some({2, 1})

  rule rInter(1) :- Set.intersection({1, 2}, {2}) = {2}
  rule rBound(1) :- ?s <=> {1, 2}, Set.contains(?s, 1)
end
"#;

/// `HashSet`'s own operations over literals, a fixture of its own: a literal passed where a
/// `HashSet` is expected loads only where the literal is one.
const OWN_SRC: &str = r#"
namespace test.qcj0b
  import anthill.prelude.{Set, HashSet, Int64, Bool}
  rule rOwn(?r) :- ?r <=> HashSet.contains(HashSet.intersection({1, 2}, {2}), 2)
end
"#;

/// A set literal a fact holds is data (068 §1.3), the `SetLiteral` term it is written as, and
/// names no provider of `Set`; a goal that hands it to a `Set` operation is undecided.
const HELD_SRC: &str = r#"
namespace test.qcj0b
  import anthill.prelude.{Set, Int64}
  rule held(?s: Set[Int64]) :- ?s <=> {1, 2}
  rule hHas(1) :- held(?s), Set.contains(?s, 1)
  rule hEq(1) :- held(?s), ?s = {2, 1}
end
"#;

/// The controls' fixture, which holds no set.
const CONTROL_SRC: &str = r#"
namespace test.qcj0b
  import anthill.prelude.{Int64, Bool}
  rule listEq(1) :- [1, 2] = [1, 2]
  rule listNe(1) :- [1, 2] = [2, 1]
  rule tupleNe(1) :- (1, 2) = (2, 1)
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

fn run_bool(i: &mut anthill_core::eval::Interpreter, op: &str) -> bool {
    let v = i
        .call(&format!("test.qcj0b.{op}"), &HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("{op}(): {e:?}"));
    v.literal_bool(i.kb()).unwrap_or_else(|| panic!("{op}(): not a Bool: {v:?}"))
}

// ── an operation body ─────────────────────────────────────────────────────

/// Each literal is a `HashSet`, and each `Set` call reaches its member. BACK-OUT 1: `eq12()`
/// raises "a value at the abstract type `Set` holds no instance", the literal reaching `Set`
/// unpaired. BACK-OUT 2: refused at load.
#[test]
fn an_operation_body_answers_each_comparison() {
    let mut i = interp_for(SRC);
    for (op, want) in [
        ("eq12", true),
        ("eq13", false),
        ("neq12", false),
        ("has2", true),
        ("has3", false),
        ("nested", true),
        ("viaTyped", true),
        ("inNone", false),
    ] {
        assert_eq!(run_bool(&mut i, op), want, "{op}()");
    }
}

/// A `Set` call a provider's member answers returns a `HashSet` converted to the spec's `Set`,
/// read at the call. BACK-OUT 2: refused at load, "`Hash[T = HashSet.T]` beneath it does not
/// hold". BACK-OUT 1: `inter()` raises, its literal unpaired.
#[test]
fn the_two_set_operations_answer() {
    let mut i = interp_for(SRC);
    for (op, want) in [("inter", true), ("uni", true), ("diff", true), ("sub", true)] {
        assert_eq!(run_bool(&mut i, op), want, "{op}()");
    }
}

/// `=` between two values typed only `Set` is `Set.sameElements`, dispatched on the first.
/// Fails under both back-outs.
#[test]
fn equality_at_the_spec_compares_elements() {
    let mut i = interp_for(SRC);
    assert!(run_bool(&mut i, "sameAtSet"), "same({{1, 2}}, {{2, 1}})");
    assert!(!run_bool(&mut i, "apartAtSet"), "same({{1, 2}}, {{3}})");
}

/// A literal expected at a provider's own type is built by that provider, and an empty one
/// takes its element type from it (found by /code-review: `{}` at `HashSet[T = Int64]` was
/// refused as an element type nothing fixes).
#[test]
fn a_literal_at_a_providers_type_is_built_by_it() {
    let mut i = interp_for(SRC);
    assert!(!run_bool(&mut i, "inEmptyHashSet"), "1 in `{{}}` at HashSet[T = Int64]");
    assert!(run_bool(&mut i, "letAtHashSet"), "2 in `{{1, 2}}` let at HashSet[T = Int64]");
}

// ── a rule body ───────────────────────────────────────────────────────────

/// A rule's own-term literal is built as an operation body's is, and evaluated whole.
/// BACK-OUT 1: `rEq` is undecided again, `(0, 1)` — the interim's answer. BACK-OUT 2: refused
/// at load.
#[test]
fn a_rule_body_answers_each_comparison() {
    let mut kb = load_kb_with(SRC);
    assert_eq!(counts(&mut kb, "rEq"), HOLDS, "{{1, 2}} = {{2, 1}}");
    assert_eq!(counts(&mut kb, "rEq13"), REFUTED, "{{1, 2}} = {{1, 3}}");
    assert_eq!(counts(&mut kb, "rNot"), REFUTED, "not({{1, 2}} = {{2, 1}})");
    assert_eq!(counts(&mut kb, "rNeq"), REFUTED, "{{1, 2}} != {{2, 1}}");
    assert_eq!(counts(&mut kb, "rHas"), HOLDS, "Set.contains({{1, 2}}, 2)");
    assert_eq!(counts(&mut kb, "rHasNot"), REFUTED, "Set.contains({{1, 2}}, 3)");
    assert_eq!(counts(&mut kb, "rNested"), HOLDS, "some({{1, 2}}) = some({{2, 1}})");
}

/// `HashSet`'s own operations run in a rule body, the literals built through it. BACK-OUT 1:
/// refused at load, the literal a `Set` where a `HashSet` is expected.
#[test]
fn a_rule_body_runs_hash_sets_own_operations() {
    let mut kb = load_kb_with(OWN_SRC);
    let goal = crate::common::query_pattern_term(&mut kb, "test.qcj0b.rOwn(?r)");
    let sols = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    assert_eq!(sols.len(), 1, "rOwn: one answer");
    assert!(sols[0].is_definite(), "rOwn: decided");
}

/// WI-20261130-VB19N's two shapes, UNDECIDED and never false: the `HashSet` a provider's member
/// returns for `Set.intersection` reaches `=` at `Set` unpaired, and so does a variable bound to
/// a literal's set. These rows move to their truth with that ticket. Undecided under back-out
/// 1 too; refused at load under back-out 2.
#[test]
fn what_a_rule_body_does_not_pair_is_undecided() {
    let mut kb = load_kb_with(SRC);
    assert_eq!(counts(&mut kb, "rInter"), UNDECIDED, "Set.intersection({{1, 2}}, {{2}}) = {{2}}");
    assert_eq!(counts(&mut kb, "rBound"), UNDECIDED, "?s <=> {{1, 2}}, Set.contains(?s, 1)");
}

/// A fact's literal is data, no provider's set: a `Set` operation over it, and `=` at it, are
/// undecided, never false. PASSES EITHER WAY of the interim's check (036b8e4da), measured and
/// then removed: with `Set`'s own rules gone nothing answers such a goal false, and no provider
/// is named, so it is unreduced.
#[test]
fn a_set_operation_over_a_facts_literal_is_undecided() {
    let mut kb = load_kb_with(HELD_SRC);
    assert_eq!(counts(&mut kb, "hHas"), UNDECIDED, "held(?s), Set.contains(?s, 1)");
    assert_eq!(counts(&mut kb, "hEq"), UNDECIDED, "held(?s), ?s = {{2, 1}}");
}

// ── refused at load ───────────────────────────────────────────────────────

/// `Set.empty()` written alone in a RULE BODY names no provider, in either spelling: the
/// rule body reads the call as written, and nothing there fixes `T` where `Set.empty()` is
/// typed. Passes under both back-outs.
///
/// MOVED BY WI-20261204-41GH9 (proposal 078 S1): the operation-body spelling, `operation f() ->
/// Set[T = Int64] = Set.empty()`, was refused too (decided with the user 2026-11-30, the
/// result-only member answered by a generic provision); the ladder answers it now — the
/// result's type fixes `T`, and the preference fact gives `HashSet` — and it loads, which the
/// last half asserts.
#[test]
fn set_empty_written_alone_is_refused() {
    for (what, body) in [
        ("qualified, rule body", "rule r(1) :- Set.contains(Set.empty(), 1)"),
        ("imported, rule body", "rule r(1) :- Set.contains(empty(), 1)"),
    ] {
        let errs = load_errors_of(&format!(
            "namespace test.qcj0b.e\n  import anthill.prelude.{{Set, Int64, Bool}}\n  \
             import anthill.prelude.Set.{{empty}}\n  {body}\nend\n"
        ));
        assert!(
            errs.iter().any(|e| e.contains("anthill.prelude.Set.empty")),
            "{what}: refused naming `Set.empty`; got {errs:?}",
        );
    }
    assert_eq!(
        crate::common::run_int64(
            "namespace test.qcj0b.op\n  import anthill.prelude.{Set, Int64, Bool, List}\n  \
             operation f() -> Set[T = Int64] = Set.empty()\n  \
             operation g() -> Int64 = List.length(Set.elements(Set.insert(Set.insert(f(), 7), 7)))\nend\n",
            "test.qcj0b.op.g",
        ),
        Ok(1),
        "operation body: the ladder answers it, and the set holds 7 once",
    );
}

/// A literal whose element type provides no `Hash` has no provider to be built by: refused at
/// load, naming the type and the rung (user, 2026-11-30: no list-backed fallback). `Pt` writes
/// its own `eq` and no `hash`, so it is no key. BACK-OUT 1: loads.
#[test]
fn a_literal_of_an_element_with_no_hash_is_refused() {
    let errs = load_errors_of(
        "namespace test.qcj0b.h\n  import anthill.prelude.{Set, Int64, Bool, Eq, PartialEq}\n  \
         sort Pt\n    entity pt(x: Int64, y: Int64)\n    provides PartialEq[T = Pt]\n    \
         provides Eq[T = Pt]\n    operation eq(a: Pt, b: Pt) -> Bool = a.x = b.x\n  end\n  \
         operation f() -> Bool = Set.contains({pt(1, 2)}, pt(1, 9))\nend\n",
    );
    assert!(
        errs.iter().any(|e| e.contains("no provider of `Set` to build it")
            && e.contains("anthill.prelude.HashSet")
            && e.contains("anthill.prelude.Hash")),
        "refused naming the ladder; got {errs:?}",
    );
}

// ── controls: nothing else moves ──────────────────────────────────────────

/// Passes either way by design: a list and a tuple literal are values the walk builds.
#[test]
fn list_and_tuple_literals_are_values_as_before() {
    let mut kb = load_kb_with(CONTROL_SRC);
    assert_eq!(counts(&mut kb, "listEq"), HOLDS, "[1, 2] = [1, 2]");
    assert_eq!(counts(&mut kb, "listNe"), REFUTED, "[1, 2] = [2, 1]");
    assert_eq!(counts(&mut kb, "tupleNe"), REFUTED, "(1, 2) = (2, 1)");
}
