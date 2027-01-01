//! WI-205 — Cell sort + Modifiable marker. Verifies the Cell builtins
//! (new, get, set), the cell_arena lifecycle (refcount-driven slot
//! reclamation), and that the Modifiable facts for stdlib resources
//! resolve. Per `docs/design/cell-runtime.md`: each `Cell.new` returns
//! a fresh handle (opaque-handle identity), Cell.set is O(1), and
//! cycle prevention is the typer's job.
//!
//! WI-1059: the fixtures below write `c: Cell[V = Int64]`, not a bare `c: Cell`. An
//! unwritten sort parameter is universally quantified over the operation, so a body that
//! reads the cell AS an `Int64` may not leave `V` unwritten — `read(c: Cell) -> Int64 =
//! Cell.get(c)` claims any element type and then assumes one. Writing the element is the
//! author saying what they meant; nothing about the Cell runtime changed.

use crate::common::interp_for;
use anthill_core::eval::Value;
use anthill_core::kb::term_view::TermView;

#[test]
fn cell_new_then_get_round_trip() {
    let src = r#"
namespace test.wi205_round_trip
  import anthill.prelude.{Int64, Cell}

  operation make_and_read(n: Int64) -> Int64 =
    Cell.get(Cell.new(n))
end
"#;
    let mut interp = interp_for(src);

    let r = interp
        .call("test.wi205_round_trip.make_and_read", &anthill_core::eval::HostValue::all(&[Value::Int(42)])).map(|h| h.value)
        .expect("make_and_read");
    assert_eq!(r.literal_int64(interp.kb()), Some(42));
}

#[test]
fn cell_set_overwrites_value() {
    let src = r#"
namespace test.wi205_overwrite
  import anthill.prelude.{Int64, Cell, Unit}

  operation make(n: Int64) -> Cell effects Modify[result] = Cell.new(n)
  operation overwrite(c: Cell[V = Int64], n: Int64) -> Unit effects Modify[c] = Cell.set(c, n)
  operation read(c: Cell[V = Int64]) -> Int64 = Cell.get(c)
end
"#;
    let mut interp = interp_for(src);

    let cell = interp
        .call("test.wi205_overwrite.make", &anthill_core::eval::HostValue::all(&[Value::Int(1)])).map(|h| h.value)
        .expect("make");
    interp
        .call(
            "test.wi205_overwrite.overwrite",
            &anthill_core::eval::HostValue::all(&[cell.clone(), Value::Int(99)]),
        ).map(|h| h.value)
        .expect("overwrite");
    let r = interp
        .call("test.wi205_overwrite.read", &anthill_core::eval::HostValue::all(&[cell])).map(|h| h.value)
        .expect("read");
    assert_eq!(r.literal_int64(interp.kb()), Some(99));
}

#[test]
fn cell_new_returns_distinct_handles() {
    // Two Cell.new calls with the same initial value must yield distinct
    // cells — opaque-handle identity, not value-keyed. Setting one must
    // not perturb the other.
    let src = r#"
namespace test.wi205_distinct
  import anthill.prelude.{Int64, Cell, Unit}

  operation make(n: Int64) -> Cell effects Modify[result] = Cell.new(n)
  operation set_value(c: Cell[V = Int64], n: Int64) -> Unit effects Modify[c] = Cell.set(c, n)
  operation read(c: Cell[V = Int64]) -> Int64 = Cell.get(c)
end
"#;
    let mut interp = interp_for(src);

    let a = interp
        .call("test.wi205_distinct.make", &anthill_core::eval::HostValue::all(&[Value::Int(1)])).map(|h| h.value)
        .expect("make a");
    let b = interp
        .call("test.wi205_distinct.make", &anthill_core::eval::HostValue::all(&[Value::Int(2)])).map(|h| h.value)
        .expect("make b");

    interp
        .call(
            "test.wi205_distinct.set_value",
            &anthill_core::eval::HostValue::all(&[a.clone(), Value::Int(100)]),
        ).map(|h| h.value)
        .expect("set a");

    let read_a = interp
        .call("test.wi205_distinct.read", &anthill_core::eval::HostValue::all(&[a])).map(|h| h.value)
        .expect("read a");
    let read_b = interp
        .call("test.wi205_distinct.read", &anthill_core::eval::HostValue::all(&[b])).map(|h| h.value)
        .expect("read b");
    assert_eq!(
        read_a.literal_int64(interp.kb()),
        Some(100),
        "a's update should land in a"
    );
    assert_eq!(
        read_b.literal_int64(interp.kb()),
        Some(2),
        "b should be untouched"
    );
}

#[test]
fn cell_handle_drop_reclaims_slot() {
    // Refcount lifecycle: drop the only handle, the arena's slot count
    // must drop. Mirrors the closure_arena / map_arena reclamation tests.
    let src = r#"
namespace test.wi205_refcount
  import anthill.prelude.{Int64, Cell}
  operation make(n: Int64) -> Cell effects Modify[result] = Cell.new(n)
end
"#;
    let mut interp = interp_for(src);

    let before = interp.cell_arena_live_count();
    let cell = interp
        .call("test.wi205_refcount.make", &anthill_core::eval::HostValue::all(&[Value::Int(7)])).map(|h| h.value)
        .expect("make");
    assert_eq!(
        interp.cell_arena_live_count(),
        before + 1,
        "alloc should bump the live count"
    );
    drop(cell);
    assert_eq!(
        interp.cell_arena_live_count(),
        before,
        "drop of last handle should reclaim the slot"
    );
}

#[test]
fn cell_handle_clone_keeps_slot_alive() {
    // Cloning bumps refcount; both handles must keep the slot live;
    // both must drop before reclamation.
    let src = r#"
namespace test.wi205_clone
  import anthill.prelude.{Int64, Cell}
  operation make(n: Int64) -> Cell effects Modify[result] = Cell.new(n)
end
"#;
    let mut interp = interp_for(src);

    let before = interp.cell_arena_live_count();
    let h1 = interp
        .call("test.wi205_clone.make", &anthill_core::eval::HostValue::all(&[Value::Int(0)])).map(|h| h.value)
        .expect("make");
    let h2 = h1.clone();
    drop(h1);
    assert_eq!(
        interp.cell_arena_live_count(),
        before + 1,
        "h2 still references the slot"
    );
    drop(h2);
    assert_eq!(
        interp.cell_arena_live_count(),
        before,
        "no live handle remains; slot reclaimed"
    );
}

#[test]
fn cell_recursive_allocation_no_aliasing() {
    // Each nested Cell.new call must see its own cell at unwind.
    let src = r#"
namespace test.wi205_recursive
  import anthill.prelude.{Int64, Cell, Bool}

  -- Each frame contributes Cell.get(c) - n to the sum. If no
  -- aliasing, the contribution is 0 per frame and the total is 0.
  -- With aliasing, an inner call would have overwritten our cell to
  -- a smaller n, so Cell.get(c) - n would be negative on at least
  -- one frame and the total drifts away from 0.
  operation chain(n: Int64) -> Int64 =
    if n < 1 then 0
    else
      let c = Cell.new(n)
      let rec = chain(n - 1)
      Cell.get(c) - n + rec
end
"#;
    let mut interp = interp_for(src);

    // Each frame contributes Cell.get(c) - n; if no aliasing, this is 0
    // for every frame, so the sum is 0. With aliasing, the inner call
    // overwrites our cell with a smaller n; Cell.get(c) - n becomes
    // negative on at least some frames and the sum is strictly < 0.
    let r = interp
        .call("test.wi205_recursive.chain", &anthill_core::eval::HostValue::all(&[Value::Int(100)])).map(|h| h.value)
        .expect("chain");
    assert_eq!(
        r.literal_int64(interp.kb()),
        Some(0),
        "each recursion frame must read back its own cell value"
    );
}

/// `Modifiable` is declared, and the stdlib's resources CLAIM it.
///
/// READ OFF THE PROVISION RELATION, not off `rules_by_functor` (WI-20260917-S8JYF).
/// The claims were `fact Modifiable[T = Cell]` and so entered the RULE index, which is
/// what this asked; they are `provides Modifiable[T = …]` now — written in the sort's
/// own body, or in a `namespace <Store>` secondary entry beside a free-standing entity
/// — and a provision is not a clause. Asking the old question after the migration got
/// the answer this test is here to refuse: zero, from a tree where every claim is
/// present. `region.rs` made the same move at the same time, and for the same reason
/// (its claim reader is `region_sorts` now, over the keyed provider index).
#[test]
fn modifiable_claims_for_stdlib_resources_resolve() {
    let interp = interp_for(
        r#"
namespace test.wi205_modifiable
  -- empty namespace just to drive the load.
end
"#,
    );
    let kb = interp.kb();
    assert!(
        kb.try_resolve_symbol("anthill.prelude.Modifiable")
            .is_some(),
        "Modifiable sort must be declared",
    );
    let carriers: Vec<String> = crate::common::sort_provisions(kb)
        .into_iter()
        .filter(|(_, spec)| spec == "anthill.prelude.Modifiable")
        .map(|(carrier, _)| carrier)
        .collect();
    assert!(
        carriers.iter().any(|c| c == "anthill.prelude.Cell"),
        "expected `Cell` among the Modifiable carriers (FileStore etc. too); got {carriers:?}",
    );
}

/// A name the KB does not declare is an error, not a handler left out: over a KB loaded
/// without the standard library the first of the five is named. Skipped, a misspelled entry
/// passed every row and failed only where a program performed it, as `Modify`'s short name
/// did while the standard handlers had a `Modify` entry (retired with `ModifyRuntime`,
/// WI-200).
///
/// BACK-OUT: the skip of an `UnknownOperation` put back, and this fails (`Ok`).
#[test]
fn the_standard_handlers_refuse_an_undeclared_effect() {
    let mut interp =
        anthill_core::eval::Interpreter::new(anthill_core::kb::KnowledgeBase::new());
    match interp.register_standard_effect_handlers() {
        Err(anthill_core::eval::EvalError::UnknownOperation { name }) => {
            assert_eq!(name, "anthill.prelude.Console.ConsoleOutput")
        }
        other => panic!("an undeclared effect is an error, got {other:?}"),
    }
}

/// A RULE BODY RUNS A CALLEE THAT WRITES A CELL IT KEEPS TO ITSELF: `localCell`'s row is pure
/// (the cell never leaves it, so the typer drops its `Modify`), and its `Cell.set` is a host
/// function over the arena, which every interpreter has, the bridge's scratch one included.
/// It answers 9.
///
/// Its twin through `ModifyRuntime.set` was declined here, since that write asked the `Modify`
/// handler and a rule body's run has none; it went with `ModifyRuntime` (WI-200). The report
/// that a pure row asked a handler is pinned with `Clock`
/// (`wi_9wvt7_clock_handler_test`). This row passes with or without WI-200, by design.
#[test]
fn a_rule_body_runs_a_callees_own_cell() {
    let src = r#"
namespace test.wi205_rulebody
  import anthill.prelude.{Int64, Cell}

  operation localCell(n: Int64) -> Int64 =
    let c = Cell.new(n)
    let _ = Cell.set(c, n + 6)
    Cell.get(c)

  rule viaCell(?r: Int64) :- localCell(3, ?r)
end
"#;
    let mut kb = crate::common::load_kb_with(src);
    let rows = crate::common::query_unary(&mut kb, "test.wi205_rulebody.viaCell");
    assert!(
        matches!(rows.as_slice(), [(v, true)] if v.literal_int64(&kb) == Some(9)),
        "localCell(3) answers 9 from a rule body: {rows:?}"
    );
}
