//! A CALL NOTHING RUNS DERIVES NO DICTIONARY (WI-20261105-CBRD2; proposal 073 §1). A spec's
//! operations with no body, no host mapping and no provider — `Bag`'s here, `Set`'s until
//! WI-20260926-QCJ0B gave it `HashSet` — make an unreduced call (`Bag.add(Bag[T =
//! Int64].empty(), 1)`, kernel-language §8.3), and a comparison over one is undecided. The
//! resolver's bridge still built each such call's dictionaries from its argument values first —
//! the spec's `requires Eq[T]` at the element the values carry (`typing::resolve_bridge_requirements`,
//! `resolve::bridge_derivations_by_this_thread`) — and only then found nothing to enter: 84 of
//! the gate's 100 derivations (wi616, wi625, wi939, vpewk, wi880, k4jgc).
//!
//! A call whose operation runs nothing of its own, of a sort nothing provides
//! (`typing::no_call_of_it_runs`), ends where its dispatch would, `OperationBodyMissing`, before
//! anything is derived (`Interpreter::call_op_bridged`). The verdicts are the ones the run gave:
//! undecided, and a failing sibling still refutes.
//!
//! So does a call of a spec operation no provider of which supplies a member this interpreter
//! runs: `Shape.area(sq(n: 2))`, `Sq.area` a mapping in cpp only. The bridge found `Sq.area` from
//! the value (`resolve::value_dispatches_by_this_thread`; `wi_c6gk8`'s two) and then could not
//! run it; undecided either way.
//!
//! ## What fails with the change backed out
//!
//! Measured with a temporary switch, then removed. The control is the switch unset: every row
//! passes.
//!
//! * The early answer off: [`a_call_nothing_runs_derives_nothing`] fails, 5 derivations;
//!   its verdicts stand.
//! * A provider's member counted as run whatever runs it: [`a_member_only_another_language_implements_is_not_looked_up`]
//!   fails on the dispatches; its verdicts stand.
//! * [`a_call_something_runs_still_answers`] passes either way: the control, a call the early
//!   answer must not take.

use anthill_core::eval::Value;
use anthill_core::kb::resolve::{bridge_derivations_by_this_thread, value_dispatches_by_this_thread};

use crate::common::{load_kb_with, load_stdlib_kb, query_unary};

/// `f`'s result and the derivations from argument values during it, the shared base loaded
/// first.
fn counting<R>(f: impl FnOnce() -> R) -> (R, usize) {
    drop(load_stdlib_kb());
    let before = bridge_derivations_by_this_thread();
    let r = f();
    (r, bridge_derivations_by_this_thread() - before)
}

/// Each row's answers, as (the value printed, definite).
fn rows(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str) -> Vec<(String, bool)> {
    query_unary(kb, qn)
        .into_iter()
        .map(|(v, definite)| {
            let shown = match v {
                Value::Int(n) => n.to_string(),
                other => format!("{other:?}"),
            };
            (shown, definite)
        })
        .collect()
}

/// A comparison over `Bag` calls is undecided — one conditional answer — and one beside a
/// failing goal has none; nothing is derived from the values for any of them.
#[test]
fn a_call_nothing_runs_derives_nothing() {
    let src = r#"
namespace test.cbrd2.unrun
  import anthill.prelude.{Int64, Bool, Eq, PartialEq}
  -- A spec nothing provides, as `Set` was until WI-20260926-QCJ0B gave it `HashSet`.
  sort Bag
    sort T = ?
    requires Eq[T]
    provides PartialEq[T = Self, eq = sameBag]
    operation empty() -> Self
    operation add(b: Self, x: T) -> Self
    operation both(a: Self, b: Self) -> Self
    operation sameBag(a: Self, b: Self) -> Bool
  end
  rule same(1) :- Bag.add(Bag[T = Int64].empty(), 1) = Bag.add(Bag[T = Int64].empty(), 1)
  rule cut(1) :- Bag.both(Bag.add(Bag[T = Int64].empty(), 1), Bag.add(Bag[T = Int64].empty(), 2)) = Bag.add(Bag[T = Int64].empty(), 2)
  rule refuted(1) :- Bag.add(Bag[T = Int64].empty(), 1) = Bag.add(Bag[T = Int64].empty(), 2), 1 = 2
end
"#;
    let mut kb = load_kb_with(src);
    let ((same, cut, refuted), derivations) = counting(|| {
        (
            rows(&mut kb, "test.cbrd2.unrun.same"),
            rows(&mut kb, "test.cbrd2.unrun.cut"),
            rows(&mut kb, "test.cbrd2.unrun.refuted"),
        )
    });
    assert_eq!(same, vec![("1".to_string(), false)], "undecided over an unreduced `add`");
    assert_eq!(cut, vec![("1".to_string(), false)], "undecided over an unreduced `both`");
    assert_eq!(refuted, Vec::<(String, bool)>::new(), "a failing sibling refutes the clause");
    assert_eq!(derivations, 0, "a dictionary derived for a call nothing runs");
}

/// A call something runs is not taken by the early answer: `List.contains`, which has a body,
/// and a body-less `Shape.area` that `Sq` provides, each answer definitely. Passes either way.
#[test]
fn a_call_something_runs_still_answers() {
    let src = r#"
namespace test.cbrd2.run
  import anthill.prelude.{Int64, Bool, List}
  sort Shape
    operation area(s: Self) -> Int64
  end
  sort Sq
    entity sq(n: Int64)
    provides Shape
    operation area(s: Sq) -> Int64 = match s case sq(n) -> n * n
  end
  rule has(1) :- List.contains(["z"], "z") = true
  rule four(1) :- Shape.area(sq(n: 2)) = 4
end
"#;
    let mut kb = load_kb_with(src);
    assert_eq!(rows(&mut kb, "test.cbrd2.run.has"), vec![("1".to_string(), true)]);
    assert_eq!(rows(&mut kb, "test.cbrd2.run.four"), vec![("1".to_string(), true)]);
}

/// `Shape.area(sq(n: 2), 4)` and its negation, `Sq.area` implemented in cpp only, are each
/// undecided, and nothing is looked up from the value for a member this interpreter cannot run.
#[test]
fn a_member_only_another_language_implements_is_not_looked_up() {
    let src = r#"
namespace test.cbrd2.cpp
  import anthill.prelude.{Int64}
  sort Shape
    sort C = ?
    operation area(c: C) -> Int64
  end
  sort Sq
    import test.cbrd2.cpp.Shape
    entity sq(n: Int64)
    provides Shape[C = Sq]
    operation area(s: Sq) -> Int64 @[host_implemented]
  end
  fact item(1)
  rule noArea(?x) :- item(?x), not(Shape.area(sq(n: 2), 4))
  rule hasArea(?x) :- item(?x), Shape.area(sq(n: 2), 4)
end
namespace test.cbrd2.cpp
  provides Sq language cpp
    operation_map {
      area: "($1.n * $1.n)"
    }
  end
end
"#;
    let mut kb = load_kb_with(src);
    drop(load_stdlib_kb());
    for qn in ["test.cbrd2.cpp.hasArea", "test.cbrd2.cpp.noArea"] {
        let before = value_dispatches_by_this_thread();
        let answers = rows(&mut kb, qn);
        assert_eq!(answers, vec![("1".to_string(), false)], "{qn}: undecided");
        assert_eq!(value_dispatches_by_this_thread() - before, 0, "{qn}: a member looked up from the value");
    }
}
