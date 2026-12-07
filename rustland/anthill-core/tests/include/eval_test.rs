//! Merged integration tests for the expression evaluator (WI-042 milestones M1–M5).
//!
//! Previously split into eval_m{1..5}_test.rs + eval_m5_modify_test.rs (6 binaries).
//! Consolidated to amortize stdlib-load and macOS test-binary-launch costs.
//! Test names retain the `m1_` / `m2_` / ... prefixes for filtering.

use crate::common::{
    buffered_console, interp_for, load_kb_with, scalar_bool, scalar_int,
    scalar_str, scripted_console_input,
};
use anthill_core::eval::stream::StreamSource;
use anthill_core::eval::{EvalError, Interpreter, Value};
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

/// WI-20260827-14EV6: the read is CARRIER-NEUTRAL, so these assert which value the
/// evaluator produced rather than which `Value` variant it happened to carry it on.
/// That is why they need a `kb`: a hash-consed `Value::Term` can only be read through
/// the term store. `expect_float` below stays a variant match on purpose — see its doc.
fn expect_int(v: Value, kb: &KnowledgeBase) -> i64 {
    scalar_int(kb, &v).unwrap_or_else(|| panic!("expected Int64, got {v:?}"))
}

fn expect_bool(v: Value, kb: &KnowledgeBase) -> bool {
    scalar_bool(kb, &v).unwrap_or_else(|| panic!("expected Bool, got {v:?}"))
}

fn expect_float(v: Value) -> f64 {
    if let Value::Float(f) = v {
        f
    } else {
        panic!("expected Float, got {v:?}")
    }
}

// ─── from eval_m1_test.rs ───
#[test]
fn m1_literal_return() {
    let src = r#"
namespace test.m1_lit
  operation main() -> Int64
    = 42
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m1_lit.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 42);
}

#[test]
fn m1_if_true_then_else() {
    let src_true = r#"
namespace test.m1_if_true
  operation main() -> Int64
    = if true then 1 else 2
end
"#;
    let kb = load_kb_with(src_true);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m1_if_true.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 1);
}

#[test]
fn m1_if_false_then_else() {
    let src = r#"
namespace test.m1_if_false
  operation main() -> Int64
    = if false then 1 else 2
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m1_if_false.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 2);
}

#[test]
fn m1_let_binds_local() {
    // Block-style let: `let x = value <newline> body` (no `in` keyword).
    let src = r#"
namespace test.m1_let
  operation main() -> Int64
    = let x = 7
      x
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m1_let.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 7);
}

#[test]
fn m1_operation_call() {
    // `main` calls a zero-arg helper that returns a literal.
    let src = r#"
namespace test.m1_call
  operation helper() -> Int64
    = 11
  operation main() -> Int64
    = helper()
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m1_call.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 11);
}

#[test]
fn m1_operation_call_with_arg() {
    // Identity operation exercises param binding + arg plumbing.
    let src = r#"
namespace test.m1_arg
  operation id(x: Int64) -> Int64
    = x
  operation main() -> Int64
    = id(99)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m1_arg.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 99);
}

#[test]
fn m1_non_tail_recursion_hits_depth_cap() {
    // Non-tail recursion (the recursive call wrapped in a `let` makes this
    // frame non-trivially "waiting"): each call genuinely adds an activation
    // frame and the cap catches runaway recursion. Tail infinite recursion
    // would instead loop forever under TCO — see `m1_tail_recursion_deep`.
    let src = r#"
namespace test.m1_non_tail
  operation f() -> Int64 =
    let _ = f()
    0
  operation main() -> Int64 = f()
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    interp.set_stack_depth_cap(64);
    let err = interp.call("test.m1_non_tail.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        EvalError::DepthExceeded { cap } => assert_eq!(cap, 64),
        other => panic!("expected DepthExceeded, got {other:?}"),
    }
}

#[test]
fn m1_infinite_tail_loop_hits_step_cap() {
    // TCO makes `loop() = loop()` run in O(1) stack. Without a step cap
    // that's an infinite time loop — `depth_cap` can't catch it because
    // the stack doesn't grow. `step_cap` is the orthogonal limit designed
    // for this: it bounds wall-time work, not memory. Together the two
    // caps cover the full recursion failure-mode matrix.
    let src = r#"
namespace test.m1_loop
  operation loop() -> Int64 = loop()
  operation main() -> Int64 = loop()
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::with_config(
        kb,
        anthill_core::eval::EvalConfig {
            depth_cap: None,
            step_cap: Some(1_000),
            ..Default::default()
        },
    );
    let err = interp.call("test.m1_loop.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        EvalError::StepsExhausted { cap, chain } => {
            assert_eq!(cap, 1_000);
            // The recent-dispatch ring (maintained because step_cap is set)
            // names the looping op — the diagnostic that locates the source.
            assert!(
                chain.iter().any(|op| op.ends_with("loop")),
                "StepsExhausted chain should name the looping op `loop`, got {chain:?}"
            );
        }
        other => panic!("expected StepsExhausted, got {other:?}"),
    }
}

#[test]
fn m1_opref_denotes_its_operation_not_a_caller_local() {
    // WI-455. `f` is bound to op `double`, so `f(1)` is 2. It stays 2 even though
    // the CALLER has a local (the second param) whose name happens to be `double`.
    //
    // An `OpRef` carries an already-resolved operation Symbol. Dispatch used to
    // re-resolve that Symbol's SHORT NAME against the caller's locals — and an
    // OpRef hop pushes no frame, so "the caller's locals" were still on top. The
    // param named `double` (holding `OpRef(triple)`) therefore HIJACKED the call
    // and `apply_it` returned 3. Silently: no error, no crash, just the wrong
    // operation. A resolved reference is not a name, and is not subject to scope.
    let src = r#"
namespace test.wi455.capture
  import anthill.prelude.{Int64, Function}

  operation double(x: Int64) -> Int64 = x + x
  operation triple(x: Int64) -> Int64 = x + x + x

  -- second param deliberately NAMED `double`, shadowing the op of that name
  operation apply_it(f: Function[Int64, Int64], double: Function[Int64, Int64]) -> Int64 = f(1)

  operation main() -> Int64 = apply_it(double, triple)
end
"#;
    let mut interp = interp_for(src);
    let v = interp
        .call("test.wi455.capture.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("should evaluate");
    assert_eq!(
        expect_int(v, interp.kb()),
        2,
        "`f` denotes op `double`; a caller-local merely NAMED `double` must not hijack it",
    );
}

#[test]
fn m1_mutually_shadowing_opref_params_do_not_cycle() {
    // The pathological case of the same capture, and the reason WI-455 was filed
    // as a crash. `cyc(b, a)` binds local `a` to `OpRef(op b)` and local `b` to
    // `OpRef(op a)`. When dispatch re-resolved an OpRef's target name against the
    // caller's locals, `a` -> op `b` -> local `b` -> op `a` -> local `a` -> ...
    // cycled forever WITHOUT pushing a frame or producing a value. It was a native
    // tail call, so it never returned to `run()`, `step_count` never ticked, and
    // neither `step_cap` nor `depth_cap` could fire: the host Rust stack overflowed
    // and the process ABORTED (SIGABRT) — uncatchable.
    //
    // Resolved dispatch ends it at the root: `a` denotes op `b`, full stop. One
    // hop, no chain, so there is nothing to grow. `b(1)` == 101 also proves the
    // hop landed on op `b` itself rather than back on op `a` (which would be 11).
    //
    // The step_cap is the teeth: a surviving cycle can no longer overflow the
    // stack, but it would spin, so an unbounded run would hang instead of fail.
    let src = r#"
namespace test.wi455.cycle
  import anthill.prelude.{Int64, Function}

  operation a(x: Int64) -> Int64 = x + 10
  operation b(x: Int64) -> Int64 = x + 100

  operation cyc(a: Function[Int64, Int64], b: Function[Int64, Int64]) -> Int64 = a(1)

  operation main() -> Int64 = cyc(b, a)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::with_config(
        kb,
        anthill_core::eval::EvalConfig {
            depth_cap: None,
            step_cap: Some(1_000),
            ..Default::default()
        },
    );
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let v = interp
        .call("test.wi455.cycle.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("mutually-shadowing OpRef params must resolve, not cycle");
    assert_eq!(
        expect_int(v, interp.kb()),
        101,
        "`a` denotes op `b`, so `a(1)` is `b(1)` == 101"
    );
}

#[test]
fn m1_steps_exhausted_chain_names_an_op_reached_through_an_opref() {
    // The `StepsExhausted` ring is the only diagnostic that locates a runaway
    // loop, so it must see ops reached through an `OpRef` — i.e. every HOF call.
    // `spin` has no base case; each turn applies `f`, which is an OpRef to
    // `bump`. `bump` is reached ONLY via that OpRef (nothing calls it by name),
    // so it lands in the ring only if the OpRef dispatch notes it — which the
    // resolved-dispatch path must do explicitly, having skipped the wrapper that
    // notes source-level targets.
    let src = r#"
namespace test.wi455.ring
  import anthill.prelude.{Int64, Function}

  operation bump(x: Int64) -> Int64 = x + 1

  operation spin(f: Function[Int64, Int64], x: Int64) -> Int64 = spin(f, f(x))

  operation main() -> Int64 = spin(bump, 0)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::with_config(
        kb,
        anthill_core::eval::EvalConfig {
            depth_cap: None,
            step_cap: Some(1_000),
            ..Default::default()
        },
    );
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let err = interp.call("test.wi455.ring.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        EvalError::StepsExhausted { chain, .. } => {
            assert!(
                chain.iter().any(|d| d.ends_with("bump")),
                "ring must name `bump`, reached only through an OpRef; got {chain:?}"
            );
            assert!(
                chain.iter().any(|d| d.ends_with("spin")),
                "ring must still name the source-dispatched `spin`; got {chain:?}"
            );
        }
        other => panic!("expected StepsExhausted, got {other:?}"),
    }
}

#[test]
fn m1_steps_exhausted_chain_names_a_carrier_override_impl() {
    // Same requirement as the OpRef case, for the other dispatch that resolves a
    // DIFFERENT op than the one it was called as: the WI-444 carrier override.
    //
    // `Describable.describe` has a default body; `Widget` overrides it. `via_spec`
    // holds its receiver at the ABSTRACT spec type, so the typer cannot PinNow the
    // call and eval must resolve the override from the receiver VALUE each turn.
    // `Widget.describe` bounces back through `via_spec`, so the loop re-enters that
    // runtime override forever.
    //
    // The dispatch wrapper only ever noted the spec op it was called as. The impl
    // that actually runs — and does the looping — reaches the ring only if the
    // override arm notes `impl_target` itself.
    let src = r#"
namespace test.wi455.override
  import anthill.prelude.{Int64}

  sort Describable
    sort T = ?
    operation describe(x: Self) -> Int64 = 0
  end

  sort Widget
    import anthill.prelude.{Int64}
    entity widget(n: Int64)
    provides Describable[T = Int64]
    operation describe(x: Widget) -> Int64 = via_spec(x)
  end

  operation via_spec(d: Describable) -> Int64 = Describable.describe(d)
  operation main() -> Int64 = via_spec(widget(1))
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::with_config(
        kb,
        anthill_core::eval::EvalConfig {
            depth_cap: None,
            step_cap: Some(1_000),
            ..Default::default()
        },
    );
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let err = interp.call("test.wi455.override.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        EvalError::StepsExhausted { chain, .. } => {
            // The ring reads as the actual cycle:
            //   Describable.describe -> Widget.describe -> via_spec -> ...
            assert!(
                chain.iter().any(|d| d.ends_with("Widget.describe")),
                "ring must name the carrier override that is actually looping; got {chain:?}"
            );
        }
        other => panic!("expected StepsExhausted, got {other:?}"),
    }
}

#[test]
fn m1_recursive_operation_multi_level() {
    // Multi-level recursive operation using only M1 primitives (no
    // arithmetic, no pattern matching). The recursion is terminated by a
    // Bool-threaded state machine: each call tightens the args toward the
    // base case `(true, true) -> 42`, taking 3 tail calls from the initial
    // `(false, false)`. Proves operation-call recursion works at M1 and
    // that TCO keeps all three calls in a constant-depth stack — cap=2
    // would suffice; we use 4 to keep headroom for the test driver.
    let src = r#"
namespace test.m1_rec
  operation go(a: Bool, b: Bool) -> Int64 =
    if a then
      if b then 42
      else go(true, true)
    else go(true, false)
  operation main() -> Int64 = go(false, false)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    interp.set_stack_depth_cap(4);
    let result = interp.call("test.m1_rec.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 42);
}

// ─── from eval_m2_test.rs ───
#[test]
fn m2_match_wildcard() {
    let src = r#"
namespace test.m2_match_wild
  operation main() -> Int64 =
    match 7
      case _ -> 1
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m2_match_wild.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 1);
}

#[test]
fn m2_match_var_binds_scrutinee() {
    let src = r#"
namespace test.m2_match_var
  operation main() -> Int64 =
    match 42
      case x -> x
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m2_match_var.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 42);
}

#[test]
fn m2_match_literal_picks_arm() {
    let src = r#"
namespace test.m2_match_lit
  operation choose(n: Int64) -> Int64 =
    match n
      case 1 -> 10
      case 2 -> 20
      case _ -> 99
  operation main() -> Int64 = choose(2)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m2_match_lit.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 20);
}

#[test]
fn m2_match_failed_raises_error() {
    // No wildcard, no matching literal → routed through Error[MatchFailed]
    // (WI-610). Unhandled, it surfaces as Raised carrying a
    // match_failed(occurrence, scrutinee) payload whose scrutinee is the value
    // that didn't match (3), not the old bespoke EvalError::MatchFailed.
    let src = r#"
namespace test.m2_match_fail
  operation choose(n: Int64) -> Int64 =
    match n
      case 1 -> 10
      case 2 -> 20
  operation main() -> Int64 = choose(3)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let err = interp.call("test.m2_match_fail.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        EvalError::Raised { payload, .. } => match &payload {
            Value::Entity { functor, named, .. } => {
                assert_eq!(
                    interp.kb().qualified_name_of(*functor),
                    "anthill.prelude.MatchFailed.match_failed",
                    "payload functor is the real sort constructor",
                );
                let scrutinee = named
                    .iter()
                    .find(|(s, _)| interp.kb().local_name_of(*s) == "scrutinee")
                    .map(|(_, v)| v);
                assert_eq!(
                    scrutinee.and_then(|v| v.literal_int64(interp.kb())),
                    Some(3),
                    "scrutinee payload is the failing value; got {payload:?}",
                );
            }
            other => panic!("expected a match_failed entity payload, got {other:?}"),
        },
        other => panic!("expected Raised, got {other:?}"),
    }
}

#[test]
fn wi610_match_failure_routes_through_error_handler() {
    // WI-610: a match failure is routed through the installed Error handler
    // (interp.raise_error), so a handler actually observes it — the old
    // bespoke EvalError::MatchFailed bypassed every handler.
    use anthill_core::eval::effects::HandlerAction;
    use std::cell::RefCell;
    use std::rc::Rc;
    let src = r#"
namespace test.wi610_catch
  operation choose(n: Int64) -> Int64 =
    match n
      case 1 -> 10
  operation main() -> Int64 = choose(7)
end
"#;
    let mut interp = interp_for(src);
    let seen: Rc<RefCell<Option<Value>>> = Rc::new(RefCell::new(None));
    let seen_h = seen.clone();
    interp
        .register_effect_handler(
            "anthill.prelude.Error",
            Box::new(move |i, _op, args| {
                *seen_h.borrow_mut() = args.first().cloned();
                // A re-raise: the payload, at the type value it was handed.
                let type_value = anthill_core::eval::dictionary::Dictionary::from_value(i.kb(), &args[1])
                    .expect("the handler is handed the raise's type value");
                Ok(HandlerAction::Throw(args[0].clone(), type_value))
            }),
        )
        .expect("register Error handler");

    let err = interp.call("test.wi610_catch.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    assert!(
        matches!(err, EvalError::Raised { .. }),
        "raise is non-resumable, so a Throwing handler still aborts as Raised; got {err:?}",
    );
    let payload = seen
        .borrow()
        .clone()
        .expect("the Error handler was consulted for the match failure");
    match &payload {
        Value::Entity { functor, named, .. } => {
            assert_eq!(
                interp.kb().qualified_name_of(*functor),
                "anthill.prelude.MatchFailed.match_failed",
            );
            // occurrence field rides as a Value::Node (the reflect NodeOccurrence
            // carrier); scrutinee is the failing value (7).
            let has_occurrence = named.iter().any(|(s, v)| {
                interp.kb().local_name_of(*s) == "occurrence" && matches!(v, Value::Node(_))
            });
            assert!(
                has_occurrence,
                "occurrence rides as Value::Node; got {payload:?}"
            );
            let scrutinee = named
                .iter()
                .find(|(s, _)| interp.kb().local_name_of(*s) == "scrutinee")
                .and_then(|(_, v)| v.literal_int64(interp.kb()));
            assert_eq!(
                scrutinee,
                Some(7),
                "handler saw the failing scrutinee; got {payload:?}"
            );
        }
        other => panic!("expected a match_failed entity payload, got {other:?}"),
    }
}

#[test]
fn m2_lambda_identity() {
    let src = r#"
namespace test.m2_lambda
  operation main() -> Int64 =
    let f = lambda x -> x
    f(5)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m2_lambda.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 5);
}

#[test]
fn m2_lambda_closes_over_outer_binding() {
    let src = r#"
namespace test.m2_closure
  operation main() -> Int64 =
    let k = 7
    let f = lambda x -> k
    f(99)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m2_closure.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 7);
}

#[test]
fn m2_list_literal_builds_cons_chain() {
    // `cons(h, t)` is a positional pattern; at runtime the evaluator presents
    // entity named fields (head/tail) after positional, so positional patterns
    // still line up with the cons constructor shape.
    let src = r#"
namespace test.m2_list
  import anthill.prelude.{List}
  import anthill.prelude.List.{cons}

  operation first(xs: List[T = Int64]) -> Int64 =
    match xs
      case cons(h, t) -> h
      case _ -> 0
  operation main() -> Int64 = first([10, 20, 30])
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m2_list.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 10);
}

#[test]
fn m2_closure_arena_reclaims_on_drop() {
    // After the call completes, every closure allocated during evaluation
    // must be reclaimed — closures are only reachable through the returned
    // `Value`, and a scalar return drops them all. Guards WI-055's refcount
    // wiring: prior to it, the arena grew monotonically.
    let src = r#"
namespace test.m2_closure_gc
  operation main() -> Int64 =
    let f = lambda x -> x
    let g = lambda y -> y
    f(7)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m2_closure_gc.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 7);
    assert_eq!(
        interp.closure_arena_live_count(),
        0,
        "all closures should be reclaimed after the call returns",
    );
}

#[test]
fn m2_tuple_literal_and_pattern() {
    let src = r#"
namespace test.m2_tuple
  operation pair_first(p: (Int64, Int64)) -> Int64 =
    match p
      case (a, _) -> a
  operation main() -> Int64 = pair_first((3, 4))
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m2_tuple.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 3);
}

#[test]
fn m2_empty_list_matches_nil() {
    // `[]` builds a `nil`-constructor Value::Entity with no args. Pattern
    // `nil()` (zero-arg constructor pattern) must match it.
    let src = r#"
namespace test.m2_empty_list
  import anthill.prelude.{List}
  import anthill.prelude.List.{nil}

  operation is_empty(xs: List[T = Int64]) -> Int64 =
    match xs
      case nil() -> 1
      case _ -> 0
  operation main() -> Int64 = is_empty([])
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.m2_empty_list.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 1);
}

#[test]
fn m2_list_recursive_walk_with_tco() {
    // Walk a list to its end and return a constant — proves pattern match
    // on cons/nil plus operation recursion (TCO) compose cleanly. With
    // stack cap 4 the three-element walk would fail instantly if TCO
    // weren't collapsing the self-call's frame.
    let src = r#"
namespace test.m2_walk
  import anthill.prelude.{List}
  import anthill.prelude.List.{cons, nil}

  operation walk(xs: List[T = Int64]) -> Int64 =
    match xs
      case nil() -> 99
      case cons(_, t) -> walk(t)
  operation main() -> Int64 = walk([1, 2, 3])
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    interp.set_stack_depth_cap(4);
    let result = interp.call("test.m2_walk.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 99);
}

#[test]
fn m2_higher_order_lambda() {
    // Pass a lambda as an argument; the callee invokes it. Exercises that
    // Value::Closure threads correctly through apply's arg-collection and
    // through the callee's local lookup.
    let src = r#"
namespace test.m2_ho
  import anthill.prelude.{Function}

  operation apply_twice(f: Function[Int64, Int64], x: Int64) -> Int64 =
    f(f(x))
  operation main() -> Int64 =
    let g = lambda n -> n
    apply_twice(g, 5)
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp.call("test.m2_ho.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 5);
}

#[test]
fn m2_user_defined_reduce_on_list_and_set() {
    // `reduce` isn't in stdlib yet (WI-064 tracks that). Define it in test
    // code for a cons-spine list, and over a set through its elements (a set is
    // read through its operations since WI-20260926-QCJ0B; it was matched as a
    // positional `SetLiteral`). The
    // step function is a lambda that pattern-matches a pair tuple and
    // calls the `add` builtin — exercises the closure-calls-builtin path
    // called out in the WI-043 acceptance ("let f = λ(x) -> x+1 in f(2)").
    let src = r#"
namespace test.m2_reduce
  import anthill.prelude.{List, Set, Function, Int64}
  import anthill.prelude.List.{cons, nil}

  operation reduce_list(xs: List[T = Int64], acc: Int64, f: Function[(Int64, Int64), Int64]) -> Int64 =
    match xs
      case nil() -> acc
      case cons(h, t) -> reduce_list(t, f((acc, h)), f)

  operation reduce_set(s: Set[T = Int64], acc: Int64, f: Function[(Int64, Int64), Int64]) -> Int64 =
    reduce_list(Set.elements(s), acc, f)

  operation main() -> Int64 =
    let add_pair: Function[(Int64, Int64), Int64] = lambda (a, b) -> a + b
    let list_sum = reduce_list([1, 2, 3, 4], 0, add_pair)
    reduce_set({10, 20, 30}, list_sum, add_pair)
end
"#;
    let mut interp = crate::common::interp_for(src);
    // list_sum = 0+1+2+3+4 = 10; set_sum = 10+10+20+30 = 70.
    let result = interp.call("test.m2_reduce.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 70);
}

#[test]
fn m2_hof_inference_sort_and_map() {
    // WI-275: bidirectional inference for higher-order arguments. A
    // comparator-parameterized sort and a `map` are driven, the transform/
    // comparator supplied THREE ways the typer previously rejected at the call
    // site for want of a param type:
    //   * an inline tuple lambda      `lambda (a, b) -> a < b`
    //   * an inline single lambda     `lambda x -> x + 1`
    //   * a BARE named operation      `lt_int` / `inc` (eta-lifted to a value)
    // Each call site pushes the declared `Function[...]` param type into the
    // argument, so the lambda's params type and a bare op name becomes a
    // function value. The descending case proves the comparator is actually
    // applied (different comparator ⇒ different order), not ignored.
    let src = r#"
namespace test.m2_hof_inf
  import anthill.prelude.{List, Function, Int64, Bool}
  import anthill.prelude.PartialOrd.{lt}
  import anthill.prelude.List.{cons, nil}

  operation insert_by(x: Int64, xs: List[T = Int64], lt: Function[(Int64, Int64), Bool]) -> List[T = Int64] =
    match xs
      case nil() -> cons(x, nil())
      case cons(h, t) ->
        if lt((x, h))
        then cons(x, cons(h, t))
        else cons(h, insert_by(x, t, lt))

  operation sort_by(xs: List[T = Int64], lt: Function[(Int64, Int64), Bool]) -> List[T = Int64] =
    match xs
      case nil() -> nil()
      case cons(h, t) -> insert_by(h, sort_by(t, lt), lt)

  operation map_int(xs: List[T = Int64], f: Function[Int64, Int64]) -> List[T = Int64] =
    match xs
      case nil() -> nil()
      case cons(h, t) -> cons(f(h), map_int(t, f))

  operation encode3(xs: List[T = Int64]) -> Int64 =
    match xs
      case cons(a, cons(b, cons(c, _))) -> a * 100 + b * 10 + c
      case _ -> 0

  operation lt_int(a: Int64, b: Int64) -> Bool = a < b
  operation inc(n: Int64) -> Int64 = n + 1

  operation main_lambda() -> Int64 = encode3(sort_by([3, 1, 2], lambda (a, b) -> a < b))
  operation main_named() -> Int64 = encode3(sort_by([3, 1, 2], lt_int))
  operation main_desc() -> Int64 = encode3(sort_by([3, 1, 2], lambda (a, b) -> a > b))
  operation main_map_lambda() -> Int64 = encode3(map_int([1, 2, 3], lambda x -> x + 1))
  operation main_map_named() -> Int64 = encode3(map_int([1, 2, 3], inc))
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run = |interp: &mut Interpreter, op: &str| {
        expect_int(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    // Ascending sort of [3,1,2] ⇒ [1,2,3] ⇒ 123, both lambda and named comparator.
    assert_eq!(run(&mut interp, "test.m2_hof_inf.main_lambda"), 123);
    assert_eq!(run(&mut interp, "test.m2_hof_inf.main_named"), 123);
    // Descending comparator ⇒ [3,2,1] ⇒ 321 (proves the comparator is applied).
    assert_eq!(run(&mut interp, "test.m2_hof_inf.main_desc"), 321);
    // map (+1) over [1,2,3] ⇒ [2,3,4] ⇒ 234, both lambda and named transform.
    assert_eq!(run(&mut interp, "test.m2_hof_inf.main_map_lambda"), 234);
    assert_eq!(run(&mut interp, "test.m2_hof_inf.main_map_named"), 234);
}

/// WI-420 (sound path): the gate rejects passing a BARE requires-carrying op as
/// a function value, but a genuine LAMBDA that calls such an op is fine. Here a
/// lambda calling `List.contains` (List requires Eq[T]) is passed to a HOF with
/// NO requirement of its own and invoked there; it must evaluate correctly —
/// proving the gate did not affect closures and the lambda's requirement is
/// discharged regardless of the caller's (empty) requirement scope. (The
/// IR-level snapshot/restore guarantee for ABSTRACT requirements is pinned by
/// wi223_closure_requirements_test.)
#[test]
fn wi420_lambda_over_requires_op_passed_to_hof_evals() {
    let src = r#"
namespace test.wi420.lam
  import anthill.prelude.{List, Int64, Bool, Function}
  import anthill.prelude.List.{contains}

  operation use_pred(f: Function[A = Int64, B = Bool], v: Int64) -> Bool =
    f(v)

  operation found() -> Bool =
    use_pred(lambda e -> contains([1, 2, 3], e), 2)

  operation absent() -> Bool =
    use_pred(lambda e -> contains([1, 2, 3], e), 9)
end
"#;
    let mut interp = crate::common::interp_for(src);
    assert!(
        expect_bool(
            interp
                .call("test.wi420.lam.found", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("found runs"),
            interp.kb()
        ),
        "lambda calling a requires-op (member) must eval true for a present element",
    );
    assert!(
        !expect_bool(
            interp
                .call("test.wi420.lam.absent", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("absent runs"),
            interp.kb()
        ),
        "lambda calling a requires-op (member) must eval false for an absent element",
    );
}

/// WI-420 (full fix): a `requires`-carrying op (`List.contains`, since `List
/// requires Eq[T]`) passed BARE as a function value to a HOF with no
/// requirement of its own, applied to a concrete Int64 list. The `Value::OpRef`
/// captures the `Eq[Int64]` dispatch dict (resolved by the typer at the eta site,
/// where the expected arrow pins `List.T := Int64`) at mint, and installs it into
/// member's callee frame at apply — so member's `eq(head, x)` finds `__req_eq`
/// instead of crashing with "requirement param `__req_eq` not bound". This is
/// the exact crash WI-420 fixes.
#[test]
fn wi420_eta_concrete_member_evals() {
    let src = r#"
namespace test.wi420eta
  import anthill.prelude.{List, Int64, Bool, Function}
  import anthill.prelude.List.{contains}

  operation use_pair(f: Function[A = (List[T = Int64], Int64), B = Bool], x: Int64, xs: List[T = Int64]) -> Bool =
    f((xs, x))

  operation present() -> Bool = use_pair(contains, 2, [1, 2, 3])
  operation absent() -> Bool = use_pair(contains, 9, [1, 2, 3])
end
"#;
    let mut interp = crate::common::interp_for(src);
    assert!(
        expect_bool(
            interp
                .call("test.wi420eta.present", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("present runs"),
            interp.kb()
        ),
        "2 IS a member of [1,2,3] — member eta'd as a HOF arg must eval true (WI-420)",
    );
    assert!(
        !expect_bool(
            interp
                .call("test.wi420eta.absent", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("absent runs"),
            interp.kb()
        ),
        "9 is NOT a member of [1,2,3] — member eta'd as a HOF arg must eval false (WI-420)",
    );
}

/// WI-420 (same-sort eta): `S.check` eta-lifts its sibling `S.are_eq` (both on
/// `S requires Eq[T]`) into a HOF and applies it. A DIRECT same-sort call
/// inherits the enclosing frame at eval, but the eta'd `OpRef` ESCAPES to the
/// HOF's frame (which forwards an empty channel) — so the OpRef must capture
/// S's dispatching dict (the enclosing frame's `__req_self`) at mint, else
/// are_eq's `eq(a,b)` crashes on an unbound `__req_eq`. (Soundness hole found by
/// /code-review: the same-sort guard previously returned no dict.)
#[test]
fn wi420_eta_same_sort_captures_self_dict() {
    let src = r#"
namespace test.wi420ss
  import anthill.prelude.{Int64, Bool, Function, PartialEq}
  import anthill.prelude.PartialEq.{eq}
  sort S
    sort T = ?
    requires PartialEq[T]
    operation are_eq(a: T, b: T) -> Bool = eq(a, b)
    operation use_pred(f: Function[A = (T, T), B = Bool], x: T, y: T) -> Bool = f((x, y))
    operation check(x: T, y: T) -> Bool = use_pred(are_eq, x, y)
  end
  operation eq_t() -> Bool = S.check(1, 1)
  operation eq_f() -> Bool = S.check(1, 2)
end
"#;
    let mut interp = crate::common::interp_for(src);
    assert!(
        expect_bool(
            interp.call("test.wi420ss.eq_t", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("eq_t runs"),
            interp.kb()
        ),
        "same-sort eta: are_eq(1,1) must eval true — OpRef captured S's __req_self (WI-420)",
    );
    assert!(
        !expect_bool(
            interp.call("test.wi420ss.eq_f", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("eq_f runs"),
            interp.kb()
        ),
        "same-sort eta: are_eq(1,2) must eval false (WI-420)",
    );
}

/// WI-421 (resolution a2): an external, `requires`-carrying operation
/// (`List.contains`, since `List requires Eq[T]`) used as a higher-order argument
/// inside a sort body whose element type `T` is ABSTRACT — the case WI-420 left
/// "machinery-ready but unreachable" for BARE eta. The acceptance semantics
/// (abstract requires-op as a HOF arg, evaluating true/false) are met TODAY via
/// the lambda + qualified-dot idiom: `lambda e -> List.contains(xs, e)`. The
/// `Closure` snapshots `Box`'s dispatching dictionary (`__req_self`/`__req_eq`)
/// at construction and reinstalls it when applied (the sound requirement-capture
/// path WI-420's feedback contrasts against bare `OpRef`), so `member`'s
/// `eq(head, x)` resolves against the abstract `Eq[T]` evidence the enclosing
/// `Box requires Eq[T]` supplies. This pins that path: bare-op eta inside a sort
/// body (`use_pair(member, …)`) is deliberately NOT supported — it would be pure
/// sugar over this, and exposing it (or a first-class `summon`-style dictionary)
/// is left to a separate proposal, not WI-421.
#[test]
fn wi421_abstract_requires_op_via_lambda_idiom_evals() {
    let src = r#"
namespace test.wi421
  import anthill.prelude.{List, Int64, Bool, Function, Eq}
  sort Box
    sort T = ?
    requires Eq[T]
    operation use_pred(f: Function[A = T, B = Bool], x: T) -> Bool = f(x)
    -- `xs` is abstract-T-typed; `List.contains` needs `Eq[T]`, supplied by the
    -- enclosing `Box requires Eq[T]` and captured by the lambda's Closure.
    operation has(x: T, xs: List[T]) -> Bool =
      use_pred(lambda e -> List.contains(xs, e), x)
  end
  operation present() -> Bool = Box.has(2, [1, 2, 3])
  operation absent() -> Bool = Box.has(9, [1, 2, 3])
end
"#;
    let mut interp = crate::common::interp_for(src);
    assert!(
        expect_bool(
            interp
                .call("test.wi421.present", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("present runs"),
            interp.kb()
        ),
        "abstract cross-sort requires-op via lambda idiom: 2 IS in [1,2,3] (WI-421)",
    );
    assert!(
        !expect_bool(
            interp.call("test.wi421.absent", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("absent runs"),
            interp.kb()
        ),
        "abstract cross-sort requires-op via lambda idiom: 9 is NOT in [1,2,3] (WI-421)",
    );
}

/// WI-422 (loader/resolution): a selectively-imported operation referenced by
/// BARE short name inside a sort scope that declares `requires Spec[T]`. The
/// `requires Eq[T]` link opens a scope path (Box → Eq → prelude → <global>) that
/// bypasses the namespace's `contains → List.contains` import alias and used to
/// resurface the loader-internal global `member` *fact functor* as a phantom
/// second candidate — emitting `ambiguous symbol 'member'` and then cascading
/// into a hard `unknown functor` failure. WI-834 removes that schema-less
/// functor entirely in favour of `MemberInfo`, so bare `member` here resolves
/// unambiguously to `List.contains`. This pins both halves of the acceptance: the
/// file loads warning-clean AND the call evaluates (the
/// abstract `Eq[T]` evidence the enclosing `Box requires Eq[T]` supplies threads
/// through to `member`'s `eq(head, x)`, as in the WI-421 lambda idiom above —
/// here via a direct bare call instead of `lambda e -> List.contains(xs, e)`).
#[test]
fn wi422_bare_imported_op_in_requires_bearing_sort_resolves() {
    let src = r#"
namespace test.wi422
  import anthill.prelude.{List, Int64, Bool, Eq}
  import anthill.prelude.List.{contains}
  sort Box
    sort T = ?
    requires Eq[T]
    operation has(x: T, xs: List[T]) -> Bool = contains(xs, x)
  end
  operation present() -> Bool = Box.has(2, [1, 2, 3])
  operation absent() -> Bool = Box.has(9, [1, 2, 3])
end
"#;
    let mut interp = crate::common::interp_for(src);
    assert!(
        expect_bool(
            interp
                .call("test.wi422.present", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("present runs"),
            interp.kb()
        ),
        "bare imported `member` in a requires-bearing sort: 2 IS in [1,2,3] (WI-422)",
    );
    assert!(
        !expect_bool(
            interp.call("test.wi422.absent", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("absent runs"),
            interp.kb()
        ),
        "bare imported `member` in a requires-bearing sort: 9 is NOT in [1,2,3] (WI-422)",
    );
}

/// WI-423 (loader/resolution): the structural twin of WI-422 for kernel
/// META-SORTS. A user sort whose name collides with one of the 10 kernel
/// meta-sort names (`Sort`/`Entity`/`Fact`/`Member`/`Constraint`/… — here
/// `Member`) is referenced BARE as a type inside a `requires`-bearing sort. The
/// `requires Eq[T]` link opens a scope path (Box → Eq → prelude → <global>);
/// pre-fix the kernel meta-sort `Member` was a bare global *local*, so that path
/// bypassed the enclosing-chain view of the user's `Member` and resurfaced the
/// kernel one as a phantom rival → `ambiguous symbol 'Member'` (a non-blocking
/// `LoadError`, so the bare ref then interned a fresh UNRESOLVED `Member`,
/// divorced from the user sort — the "unresolved cascade"). The fix registers the
/// meta-sorts qualified-only (never a global local), mirroring WI-422's functor
/// fix. This pins both halves of the acceptance: the file loads error-free (no
/// ambiguity warning) AND the bare `Member` resolves to the USER sort — its
/// `mk(7)` / `.id` thread through `Box.idOf` to yield 7.
#[test]
fn wi423_user_sort_shadowing_kernel_meta_sort_resolves() {
    let src = r#"
namespace test.wi423
  import anthill.prelude.{List, Int64, Bool, Eq}
  -- user sort whose name collides with the kernel meta-sort `Member`
  sort Member
    entity mk(id: Int64)
  end
  sort Box
    sort T = ?
    requires Eq[T]
    -- `Member` (a kernel meta-sort name) referenced BARE as a type inside the
    -- requires-bearing sort: the WI-423 trigger.
    operation idOf(x: T, m: Member) -> Int64 = m.id
  end
  operation run() -> Int64 = Box.idOf(1, Member.mk(7))
end
"#;
    // No ambiguity / unresolved cascade: the whole file loads error-free.
    // (An `ambiguous symbol 'Member'` is a non-blocking LoadError, so `load_all`
    // still returns `Err` — `try_load_kb_with` surfaces it.)
    assert!(
        crate::common::try_load_kb_with(src).is_ok(),
        "bare `Member` (a kernel meta-sort name) in a requires-bearing sort must \
         resolve to the user sort, not raise `ambiguous symbol` (WI-423)",
    );
    // And it resolves to the USER `Member`: `Member.mk(7).id` threads through.
    let mut interp = crate::common::interp_for(src);
    assert_eq!(
        expect_int(
            interp.call("test.wi423.run", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("run evaluates"),
            interp.kb()
        ),
        7,
        "the user `Member.mk(7)` flows through `Box.idOf` to its `id` field (WI-423)",
    );
}

/// WI-435: dynamic spec-op dispatch must classify a HANDLE-valued receiver's
/// carrier, not just entity/term values. `Map` provides `Iterable`, but a Map
/// runtime value is a `Value::Map` handle with no constructor functor — so
/// `value_functor` returns `None` and, pre-fix, `carrier_of` could not name its
/// carrier. An Iterable combinator that Map does NOT override (`isEmpty`) runs
/// Iterable's default body → `iterator(c)` on the Map value, which died
/// `UnknownOperation { name: "iterator" }`. `runtime_carrier_sort` now maps
/// `Value::Map → Map` (and every other handle/scalar), so the call dispatches to
/// `Map.iterator`. The List control (an entity value) worked before and still
/// does — pinning the fix to the handle-value gap.
#[test]
fn wi435_iterable_op_on_map_handle_value_dispatches() {
    let src = r#"
namespace test.wi435
  import anthill.prelude.{Map, List, Iterable, Int64, String, Bool}
  import anthill.prelude.Map.{empty, put}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Iterable.{isEmpty}

  -- Map HANDLE value: isEmpty runs Iterable's default body -> iterator(map).
  operation fullMap() -> Bool = isEmpty(put(empty(), "a", 1))
  -- List ENTITY value: the control that worked pre-fix.
  operation fullList() -> Bool = isEmpty(cons(1, nil()))
end
"#;
    let mut interp = crate::common::interp_for(src);
    // The whole point of WI-435: this no longer dies UnknownOperation { iterator }.
    assert!(
        !expect_bool(
            interp
                .call("test.wi435.fullMap", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("fullMap runs"),
            interp.kb()
        ),
        "isEmpty on a non-empty Map HANDLE value must dispatch and be false (WI-435)",
    );
    assert!(
        !expect_bool(
            interp
                .call("test.wi435.fullList", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .expect("fullList runs"),
            interp.kb()
        ),
        "isEmpty on a non-empty List entity value is false (control)",
    );
}

#[test]
fn wi064_stdlib_combinators_fold_map_find() {
    // WI-064: the stdlib higher-order combinators run end-to-end on a List
    // (admissible as a Stream via `List provides Stream`). The transforms /
    // predicate are named ops (eta-lifted to function values, WI-275).
    //   * foldLeft / foldRight reduce a list to its sum (the acceptance);
    //   * map (the lazy `mapped` carrier that provides Stream) transforms each
    //     element — `collect`-ed back to a List;
    //   * find returns the first matching element.
    // `map` needs explicit `[Dst, Eff]` (the output element / effect are not
    // yet inferred from the transform / source — a WI-275-class refinement).
    let src = r#"
namespace test.wi064
  import anthill.prelude.{List, Int64, Stream, Bool, Option}
  import anthill.prelude.List.{nil, cons}
  import anthill.prelude.Option.{some, none}
  -- Phase C (WI-589): the eager consumers moved to FiniteCollection; `find`
  -- stays on Stream. The lazy `MappedStream.map` (→ Stream) is no longer
  -- consumable via `collect`/`fold`, so the finite `FiniteCollection.map`
  -- (→ FiniteStream, consumable) replaces it for a finite source.
  import anthill.prelude.FiniteCollection.{collect, foldLeft, foldRight, map}
  import anthill.prelude.Stream.{find}

  operation addp(a: Int64, b: Int64) -> Int64 = a + b
  operation subt(a: Int64, b: Int64) -> Int64 = a - b
  operation inc(n: Int64) -> Int64 = n + 1
  operation is_big(n: Int64) -> Bool = n > 2

  operation encode3(xs: List[T = Int64]) -> Int64 =
    match xs
      case cons(a, cons(b, cons(c, _))) -> a * 100 + b * 10 + c
      case _ -> 0

  operation sum() -> Int64 = foldLeft([1, 2, 3, 4], 0, addp)
  operation sumr() -> Int64 = foldRight([1, 2, 3, 4], 0, addp)
  -- Non-commutative `subt` separates the two folds (and would catch a swapped
  -- tuple order): foldLeft ((0-1)-2)-3 = -6; foldRight 1-(2-(3-0)) = 2.
  operation foldl_sub() -> Int64 = foldLeft([1, 2, 3], 0, subt)
  operation foldr_sub() -> Int64 = foldRight([1, 2, 3], 0, subt)
  -- finite map (+1) over [1,2,3] ⇒ [2,3,4]: collect ⇒ 234; folded ⇒ 9; empty ⇒ 0.
  operation mapped_inc() -> Int64 = encode3(collect(map[Dst = Int64, EffP = {}]([1, 2, 3], inc)))
  operation mapped_sum() -> Int64 = foldLeft(map[Dst = Int64, EffP = {}]([1, 2, 3], inc), 0, addp)
  operation mapped_empty() -> Int64 = foldLeft(map[Dst = Int64, EffP = {}]([], inc), 0, addp)
  -- find: first match mid-list, first match at head, and no match (none).
  operation found() -> Int64 = unwrap(find([1, 2, 3, 4], is_big))
  operation found_first() -> Int64 = unwrap(find([3, 1, 2], is_big))
  operation found_none() -> Int64 = unwrap(find([1, 2], is_big))
  operation unwrap(o: Option[T = Int64]) -> Int64 =
    match o
      case some(x) -> x
      case none() -> 0 - 1
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run = |interp: &mut Interpreter, op: &str| {
        expect_int(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    // foldLeft / foldRight sum: 1+2+3+4 = 10 (the reduce-to-sum acceptance).
    assert_eq!(run(&mut interp, "test.wi064.sum"), 10);
    assert_eq!(run(&mut interp, "test.wi064.sumr"), 10);
    // Direction-sensitive (non-commutative subtraction): left ≠ right.
    assert_eq!(run(&mut interp, "test.wi064.foldl_sub"), -6);
    assert_eq!(run(&mut interp, "test.wi064.foldr_sub"), 2);
    // map (+1): collect ⇒ [2,3,4] ⇒ 234; map then fold ⇒ 9; empty source ⇒ 0.
    assert_eq!(run(&mut interp, "test.wi064.mapped_inc"), 234);
    assert_eq!(run(&mut interp, "test.wi064.mapped_sum"), 9);
    assert_eq!(run(&mut interp, "test.wi064.mapped_empty"), 0);
    // find: first match (mid), first match (head), no match (⇒ none ⇒ -1).
    assert_eq!(run(&mut interp, "test.wi064.found"), 3);
    assert_eq!(run(&mut interp, "test.wi064.found_first"), 3);
    assert_eq!(run(&mut interp, "test.wi064.found_none"), -1);
}

#[test]
fn string_repeat_and_pad_right() {
    // `repeat` (builtin primitive) + `padRight` (anthill default body over
    // repeat: deficit computed once, one concat). Shapes checked via the
    // registered String builtins (length/startsWith/endsWith) to avoid
    // depending on Eq[String].
    let src = r#"
namespace test.strpad
  import anthill.prelude.{String, Int64, Bool}
  import anthill.prelude.String.{length, repeat, padRight, startsWith, endsWith}

  operation rep_len() -> Int64 = length(repeat("ab", 3))
  operation rep_zero_len() -> Int64 = length(repeat("ab", 0))
  operation pad_len() -> Int64 = length(padRight("ab", 5))
  operation pad_noop_len() -> Int64 = length(padRight("abcdef", 3))
  operation pad_shape() -> Int64 =
    if startsWith(padRight("ab", 5), "ab") then
      if endsWith(padRight("ab", 5), "   ") then 1 else 0
    else 0
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run = |interp: &mut Interpreter, op: &str| {
        expect_int(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    assert_eq!(run(&mut interp, "test.strpad.rep_len"), 6);
    assert_eq!(run(&mut interp, "test.strpad.rep_zero_len"), 0);
    assert_eq!(run(&mut interp, "test.strpad.pad_len"), 5);
    // Already wider than the target width: unchanged, NOT truncated.
    assert_eq!(run(&mut interp, "test.strpad.pad_noop_len"), 6);
    assert_eq!(run(&mut interp, "test.strpad.pad_shape"), 1);
}

#[test]
fn wi413_lazy_filter_skips_via_self_recursion() {
    // WI-413 / WI-410 / WI-599: the finite `FiniteCollection.filter` drops elements
    // end-to-end. WI-599 (thin design) makes `filter` return the `filtered` carrier,
    // for which the WI-590 witness supplies `FiniteCollection` — that `collect`
    // EAGERLY materializes the source then filters the List
    // (`filterElems(collect(source), pred)`), so a dropped
    // element is simply absent from the collected List (the eager successor to the old
    // lazy `splitFirst` skip-via-self-recursion). `foldLeft` is the FiniteCollection
    // default over that `collect`. The predicate is a named op (eta-lifted, WI-275);
    // the finite `filter[EffP]` infers the source/element from the carrier.
    let src = r#"
namespace test.wi413filter
  import anthill.prelude.{List, Int64, Stream, Bool, Option}
  import anthill.prelude.List.{cons}
  -- Phase C (WI-589) + WI-599: the eager consumers live on FiniteCollection. The
  -- finite `FiniteCollection.filter` (→ a `filtered` carrier the WI-590 witness
  -- gives FiniteCollection) replaces the lazy `FilteredStream.filter` (→ bare
  -- Stream, no longer collect/fold-able). Its `collect` EAGERLY filters the materialized source
  -- (`filterElems(collect(source), pred)`), so dropped elements are absent from the
  -- collected List — pinning the same drop behaviour on the finite carrier.
  import anthill.prelude.FiniteCollection.{collect, foldLeft, filter}

  operation addp(a: Int64, b: Int64) -> Int64 = a + b
  operation is_big(n: Int64) -> Bool = n > 2

  operation encode2(xs: List[T = Int64]) -> Int64 =
    match xs
      case cons(a, cons(b, _)) -> a * 10 + b
      case cons(a, _) -> a
      case _ -> 0

  -- filter (n > 2) over [1,2,3,4] ⇒ [3,4]: the leading 1 and 2 are SKIPPED by
  -- the self-recursion. collect ⇒ 34; sum ⇒ 7.
  operation kept_collect() -> Int64 = encode2(collect(filter[EffP = {}]([1, 2, 3, 4], is_big)))
  operation kept_sum() -> Int64 = foldLeft(filter[EffP = {}]([1, 2, 3, 4], is_big), 0, addp)
  -- A leading run of drops then a single keep: [1,2,3] ⇒ [3] ⇒ 3.
  operation kept_last() -> Int64 = foldLeft(filter[EffP = {}]([1, 2, 3], is_big), 0, addp)
  -- All dropped ⇒ empty ⇒ 0 (every element skipped via self-recursion to none).
  operation kept_none() -> Int64 = foldLeft(filter[EffP = {}]([1, 2], is_big), 0, addp)
  -- All kept ⇒ no skips: [3,4,5] ⇒ 12.
  operation kept_all() -> Int64 = foldLeft(filter[EffP = {}]([3, 4, 5], is_big), 0, addp)
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run = |interp: &mut Interpreter, op: &str| {
        expect_int(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    assert_eq!(run(&mut interp, "test.wi413filter.kept_collect"), 34);
    assert_eq!(run(&mut interp, "test.wi413filter.kept_sum"), 7);
    assert_eq!(run(&mut interp, "test.wi413filter.kept_last"), 3);
    assert_eq!(run(&mut interp, "test.wi413filter.kept_none"), 0);
    assert_eq!(run(&mut interp, "test.wi413filter.kept_all"), 12);
}

#[test]
fn wi414_nth_dispatches_concrete_eq() {
    // WI-414: `nth` uses `eq(i, 0)` (on a CONCRETE `Int64`) under List's sort-level
    // `requires Eq[T]`. That call must resolve to `fact Eq[Int64]` CONCRETELY rather
    // than defer to an unbound `__req_eq` — so `nth` is runtime-callable from an
    // external namespace (previously a compile-clean call that aborted with
    // `DeferToRequirement: __req_eq not bound`). The fix gates the defer-to-
    // requirement match: a concrete per-call value never defers to an OPEN-T
    // requirement entry. (`nth`'s body uses `if/then/else`, not the rule-only
    // `ite` op, so it is evaluable.)
    let src = r#"
namespace test.wi414
  import anthill.prelude.{List, Int64, Option}
  import anthill.prelude.List.{nth}
  import anthill.prelude.Option.{none, some}

  operation unwrap(o: Option[Int64]) -> Int64 =
    match o
      case some(x) -> x
      case none() -> 0 - 1
  operation at0() -> Int64 = unwrap(nth([10, 20, 30], 0))
  operation at1() -> Int64 = unwrap(nth([10, 20, 30], 1))
  operation at2() -> Int64 = unwrap(nth([10, 20, 30], 2))
  operation oob() -> Int64 = unwrap(nth([10, 20, 30], 5))
  -- WI-20260824-BFB9A: renamed off `neg`, which denotes `anthill.prelude.Additive.neg` and
  -- may not be re-declared free-standing. The name here was only ever a label.
  operation negidx() -> Int64 = unwrap(nth([10, 20, 30], 0 - 1))
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run = |interp: &mut Interpreter, op: &str| {
        expect_int(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    assert_eq!(run(&mut interp, "test.wi414.at0"), 10);
    assert_eq!(run(&mut interp, "test.wi414.at1"), 20);
    assert_eq!(run(&mut interp, "test.wi414.at2"), 30);
    assert_eq!(run(&mut interp, "test.wi414.oob"), -1);
    assert_eq!(run(&mut interp, "test.wi414.negidx"), -1);
}

/// WI-415: the CALL-SITE dual of WI-414. `member`'s `eq(head, x)` is genuinely
/// ABSTRACT (head : the element T), so it correctly DEFERS — but a call
/// `contains([1,2,3], 2)` from a namespace with no `requires` must CONSTRUCT the
/// `Eq[Int64]` requirement from `fact Eq[Int64]` and thread it into member's frame,
/// rather than leave `__req_eq` unbound. The typer builds the parent-bundle
/// dispatching dict at compile stage (where the call-site subst still pins
/// `List.T := Int64`, so `Eq[T]` substitutes to `Eq[Int64]`) and stores it on the
/// `ConcreteApplyWithin` classification; eval installs it into the callee's
/// frame via the same path an explicit `apply_within` dict takes.
#[test]
fn wi415_member_call_constructs_concrete_eq_requirement() {
    let src = r#"
namespace test.wi415
  import anthill.prelude.{List, Int64, Bool}
  import anthill.prelude.List.{contains}

  operation has2() -> Bool = contains([1, 2, 3], 2)
  operation has9() -> Bool = contains([1, 2, 3], 9)
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run_b = |interp: &mut Interpreter, op: &str| {
        expect_bool(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    assert_eq!(run_b(&mut interp, "test.wi415.has2"), true);
    assert_eq!(run_b(&mut interp, "test.wi415.has9"), false);
}

/// WI-418: the cross-sort ABSTRACT requirement-forwarding case — the third of
/// the WI-415 gaps (and reachable only after WI-416 fixed the typer overflow
/// this scenario used to hit).
///
/// `Coll requires Eq[T]` and its op `contains` delegates to `List.contains` on
/// its OWN abstract element `x : Coll.T`. The outer `Coll.contains([1,2,3], 2)`
/// is concrete (`Coll.T := Int64`), so WI-415 threads `Eq[Int64]` into `contains`'s
/// frame as `__req_eq`. The inner `contains(items, x)` is cross-sort (member's
/// parent is `List`, not `Coll`) AND abstract (`x : Coll.T`): WI-418 makes the
/// typer build a dispatching dict for it whose `Eq` slot is a Strategy-1
/// `var_ref(__req_eq)` — forwarding `contains`'s frame `__req_eq` onward to
/// `member`'s frame (`Coll`'s `requires Eq[T]` covers `member`'s `Eq[List.T]` at
/// `List.T = Coll.T`). Without it `member`'s deferred `eq(head, x)` aborted with
/// `DeferToRequirement: __req_eq not bound`.
#[test]
fn wi418_cross_sort_abstract_call_forwards_caller_requirement() {
    let src = r#"
namespace test.wi418
  import anthill.prelude.{List, Int64, Bool, Eq}
  sort Coll
    sort T = ?
    requires Eq[T]
    operation contains(items: List[T], x: T) -> Bool = List.contains(items, x)
  end
  operation has2() -> Bool = Coll.contains([1, 2, 3], 2)
  operation has9() -> Bool = Coll.contains([1, 2, 3], 9)
end
"#;
    let mut interp = crate::common::interp_for(src);
    let run_b = |interp: &mut Interpreter, op: &str| {
        expect_bool(
            interp
                .call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
                .unwrap_or_else(|e| panic!("call {op}: {e:?}")),
            interp.kb(),
        )
    };
    assert_eq!(run_b(&mut interp, "test.wi418.has2"), true);
    assert_eq!(run_b(&mut interp, "test.wi418.has9"), false);
}

#[test]
fn m2_set_literal_dedupes_duplicates() {
    // {10, 20, 20, 30} has four elements written; the set holds three. Read through its
    // elements: since WI-20260926-QCJ0B a set literal is a `HashSet`, which keeps each element
    // once (it was a `SetLiteral` entity deduplicated by the evaluator, matched by arity).
    let src = r#"
namespace test.m2_set_dedup
  import anthill.prelude.{Set, List, Int64}

  operation count(s: Set[T = Int64]) -> Int64 = List.length(Set.elements(s))
  operation main() -> Int64 = count({10, 20, 20, 30})
end
"#;
    let mut interp = crate::common::interp_for(src);
    let result = interp
        .call("test.m2_set_dedup.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 3);
}

#[test]
fn m2_set_literal_as_entity() {
    // `{1, 2, 3}` is a set, read through its operations: since WI-20260926-QCJ0B a set literal
    // is built by `Set`'s provider (`HashSet`), and a pattern over a set's value is refused at
    // load — `case anthill.reflect.SetLiteral(a, _, _)`, which took it apart as an entity, too.
    let src = r#"
namespace test.m2_set
  import anthill.prelude.{Set, Int64, Bool}

  operation has(s: Set[T = Int64], x: Int64) -> Bool = Set.contains(s, x)
  operation main() -> Bool = if has({10, 20, 30}, 10) then (if has({10, 20, 30}, 40) then false else true) else false
end
"#;
    let mut interp = crate::common::interp_for(src);
    let result = interp.call("test.m2_set.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert!(matches!(result, Value::Bool(true)), "10 in the set, 40 not: {result:?}");
    let errs = crate::common::load_errors_of(
        "namespace test.m2_set_pattern\n  import anthill.prelude.{Set, Int64}\n  \
         operation first_of_three(s: Set[T = Int64]) -> Int64 =\n    match s\n      \
         case anthill.reflect.SetLiteral(a, _, _) -> a\n      case _ -> 0\nend\n",
    );
    assert!(
        errs.iter().any(|e| e.contains("read only through its operations")),
        "a pattern over a set refused at load; got {errs:?}",
    );
}

// ─── from eval_m3_test.rs ───
#[test]
fn m3_arithmetic_via_infix() {
    let src = r#"
namespace test.m3_arith
  operation main() -> Int64 = 2 + 3 * 4
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(interp.call("test.m3_arith.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        14
    );
}

#[test]
fn m3_arithmetic_nested() {
    let src = r#"
namespace test.m3_nested
  operation double(n: Int64) -> Int64 = n + n
  operation main() -> Int64 = double(5) * 2 - 1
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(
            interp.call("test.m3_nested.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(),
            interp.kb()
        ),
        19
    );
}

#[test]
fn m3_comparison_gt() {
    let src = r#"
namespace test.m3_cmp
  import anthill.prelude.Ord.{gt}
  operation main() -> Bool = gt(7, 3)
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_bool(interp.call("test.m3_cmp.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        true
    );
}

#[test]
fn m3_comparison_via_infix() {
    let src = r#"
namespace test.m3_lt
  operation main() -> Bool = 1 < 2
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_bool(interp.call("test.m3_lt.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        true
    );
}

#[test]
fn m3_if_with_comparison() {
    let src = r#"
namespace test.m3_if_cmp
  operation max_of(a: Int64, b: Int64) -> Int64 =
    if a < b then b else a
  operation main() -> Int64 = max_of(4, 7)
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(
            interp.call("test.m3_if_cmp.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(),
            interp.kb()
        ),
        7
    );
}

#[test]
fn m3_bool_and_or_not() {
    let src = r#"
namespace test.m3_bool
  import anthill.prelude.Bool.{and, or, not}
  operation main() -> Bool = and(or(true, false), not(false))
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_bool(interp.call("test.m3_bool.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        true
    );
}

#[test]
fn m3_int_neg_abs() {
    let src = r#"
namespace test.m3_neg_abs
  import anthill.prelude.Int64.{neg, abs}
  operation main() -> Int64 = abs(neg(42))
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(
            interp.call("test.m3_neg_abs.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(),
            interp.kb()
        ),
        42
    );
}

#[test]
fn m3_int_mod() {
    let src = r#"
namespace test.m3_mod
  import anthill.prelude.Int64.{mod}
  import anthill.prelude.{Error, DivisionByZero}
  operation main() -> Int64 effects Error[DivisionByZero] = mod(17, 5)
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(interp.call("test.m3_mod.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        2
    );
}

#[test]
fn m3_eq_on_ints() {
    let src = r#"
namespace test.m3_eq
  operation main() -> Bool = 3 = 3
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_bool(interp.call("test.m3_eq.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(), interp.kb()),
        true
    );
}

#[test]
fn m3_non_tail_recursion_accumulates_frames() {
    // Non-tail recursion: `sumUntil(n-1) + 1` wraps the recursive call in
    // `add _ 1`, so each level leaves an ApplyArgs-waiting frame on the
    // stack. TCO eliminates the intermediate dispatch frames but not the
    // pending-add frames — expected O(n) stack, same as any CEK machine.
    //
    // With cap=16 and n=100, the stack should overflow. With cap=200,
    // same program succeeds and returns n.
    let src = r#"
namespace test.m3_nontail
  import anthill.prelude.Ord.{gt}
  operation sumUntil(n: Int64) -> Int64 =
    if gt(n, 0) then sumUntil(n - 1) + 1 else 0
  operation main(n: Int64) -> Int64 = sumUntil(n)
end
"#;

    // Small cap trips the DepthExceeded: non-tail recursion genuinely
    // needs ~n frames.
    let mut interp = crate::common::interp_for(src);
    interp.set_stack_depth_cap(16);
    let err = interp
        .call("test.m3_nontail.main", &anthill_core::eval::HostValue::all(&[Value::Int(100)])).map(|h| h.value)
        .unwrap_err();
    assert!(
        matches!(err, anthill_core::eval::EvalError::DepthExceeded { .. }),
        "expected DepthExceeded with tight cap; got {err:?}",
    );

    // With a generous cap the same program runs — confirming the limit is
    // memory, not a fundamental runtime flaw.
    let mut interp = crate::common::interp_for(src);
    interp.set_stack_depth_cap(1000);
    let result = interp
        .call("test.m3_nontail.main", &anthill_core::eval::HostValue::all(&[Value::Int(100)])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 100);
}

#[test]
fn m3_int_division() {
    // `/` desugars to `div`. Int64 import brings `Int64.div` into scope as a
    // truncated integer division. Verifies `7 / 2 == 3` (truncation).
    let src = r#"
namespace test.m3_div
  import anthill.prelude.Int64.{div}
  import anthill.prelude.{Error, DivisionByZero}
  operation main() -> Int64 effects Error[DivisionByZero] = 7 / 2
end
"#;
    let mut interp = interp_for(src);
    let result = interp.call("test.m3_div.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 3);
}

#[test]
fn m3_int_division_by_zero() {
    let src = r#"
namespace test.m3_div0
  import anthill.prelude.Int64.{div}
  import anthill.prelude.{Error, DivisionByZero}
  operation main() -> Int64 effects Error[DivisionByZero] = 10 / 0
end
"#;
    let mut interp = interp_for(src);
    let err = interp.call("test.m3_div0.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    // WI-467: an unhandled div-by-zero now surfaces as `Raised` carrying the
    // `division_by_zero(op:)` payload (was bespoke EvalError::DivisionByZero),
    // routed through the Error handler so an installed handler can catch it.
    match err {
        anthill_core::eval::EvalError::Raised { payload, .. } => {
            let op = match &payload {
                Value::Entity { named, .. } => {
                    named.iter().find_map(|(_, v)| scalar_str(interp.kb(), v))
                }
                _ => None,
            };
            assert_eq!(
                op.as_deref(),
                Some("Int64.div"),
                "payload names the failing op; got {payload:?}"
            );
        }
        other => panic!("expected Raised, got {other:?}"),
    }
}

#[test]
fn wi467_division_by_zero_routes_through_error_handler() {
    // WI-467: the whole point — a div-by-zero is routed through the installed
    // `Error` handler (`interp.raise_error`), so a handler actually observes
    // it. The old bespoke `EvalError::DivisionByZero` bypassed every handler,
    // making the declared `effects Error[DivisionByZero]` (WI-066) type-only.
    use anthill_core::eval::effects::HandlerAction;
    use std::cell::RefCell;
    use std::rc::Rc;
    let src = r#"
namespace test.wi467_catch
  import anthill.prelude.Int64.{div}
  import anthill.prelude.{Error, DivisionByZero}
  operation main() -> Int64 effects Error[DivisionByZero] = 10 / 0
end
"#;
    let mut interp = interp_for(src);
    let seen: Rc<RefCell<Option<Value>>> = Rc::new(RefCell::new(None));
    let seen_h = seen.clone();
    interp
        .register_effect_handler(
            "anthill.prelude.Error",
            Box::new(move |i, _op, args| {
                *seen_h.borrow_mut() = args.first().cloned();
                // A re-raise: the payload, at the type value it was handed.
                let type_value = anthill_core::eval::dictionary::Dictionary::from_value(i.kb(), &args[1])
                    .expect("the handler is handed the raise's type value");
                Ok(HandlerAction::Throw(args[0].clone(), type_value))
            }),
        )
        .expect("register Error handler");

    let err = interp.call("test.wi467_catch.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    assert!(
        matches!(err, anthill_core::eval::EvalError::Raised { .. }),
        "raise is non-resumable, so a Throwing handler still aborts as Raised; got {err:?}",
    );
    let payload = seen
        .borrow()
        .clone()
        .expect("the Error handler was consulted for the div-by-zero");
    match &payload {
        Value::Entity { functor, named, .. } => {
            // The functor is the REAL sort constructor (stdlib is loaded), so a
            // user handler could destructure `division_by_zero(op: ?)` by its
            // proper qualified symbol — not an interned same-name fallback.
            assert_eq!(
                interp.kb().qualified_name_of(*functor),
                "anthill.prelude.DivisionByZero.division_by_zero",
                "payload functor is the real sort constructor",
            );
            let op = named.iter().find_map(|(_, v)| scalar_str(interp.kb(), v));
            assert_eq!(
                op.as_deref(),
                Some("Int64.div"),
                "handler saw division_by_zero(op:); got {payload:?}"
            );
        }
        other => panic!("expected a division_by_zero entity payload, got {other:?}"),
    }
}

#[test]
fn m3_float_arithmetic() {
    // `Numeric.add/sub/mul` dispatch on arg variants: Float/Float → Float.
    let src = r#"
namespace test.m3_float_arith
  operation main() -> Float = 1.5 + 2.25 * 2.0
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_float_arith.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    let got = expect_float(result);
    assert!((got - 6.0).abs() < 1e-9, "expected ~6.0, got {got}");
}

#[test]
fn m3_float_division() {
    let src = r#"
namespace test.m3_float_div
  import anthill.prelude.Float.{div}
  operation main() -> Float = 10.0 / 4.0
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_float_div.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert!((expect_float(result) - 2.5).abs() < 1e-9);
}

#[test]
fn m3_float_nan_detection() {
    // IEEE: `0.0 / 0.0 = NaN`, and `NaN != NaN` — so users detect NaN
    // via `isNaN`, not equality. `1.0 / 0.0 = +Infinity`, detected via
    // `isInfinite`. `isFinite` is true only for real-number values.
    let src = r#"
namespace test.m3_float_nan
  import anthill.prelude.Float.{div, isNaN, isInfinite, isFinite}
  import anthill.prelude.Bool.{and}

  operation nan_of_zero_over_zero() -> Bool = isNaN(0.0 / 0.0)
  operation inf_of_one_over_zero() -> Bool = isInfinite(1.0 / 0.0)
  operation finite_of_sum() -> Bool = isFinite(1.5 + 2.25)
  operation main() -> Bool =
    and(and(nan_of_zero_over_zero(), inf_of_one_over_zero()), finite_of_sum())
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_float_nan.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(result.literal_bool(interp.kb()), Some(true));
}

#[test]
fn m3_float_division_by_zero_is_infinity() {
    // Float.div is IEEE-total: 1.0 / 0.0 = +Infinity, not an error. This
    // is the reason Float doesn't need the Error[DivisionByZero] effect
    // that Int64.div carries.
    let src = r#"
namespace test.m3_float_div0
  import anthill.prelude.Float.{div}
  operation main() -> Float = 1.0 / 0.0
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_float_div0.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert!(expect_float(result).is_infinite(), "expected infinity");
}

#[test]
fn m3_float_addition_loses_precision_at_scale() {
    // IEEE 754 f64 has 52 mantissa bits plus the implicit leading one, so
    // numbers past ~2^53 can't represent `+1` as a distinct value. Here
    // 1e20 + 1.0 == 1e20 — the `+1` is rounded away. The grammar's
    // float_literal regex `/-?[0-9]+\.[0-9]+/` has no scientific notation,
    // so the constant is written out in full.
    let src = r#"
namespace test.m3_float_precision
  operation main() -> Bool =
    let x = 100000000000000000000.0
    x + 1.0 = x
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_float_precision.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(result.literal_bool(interp.kb()), Some(true));
}

#[test]
fn m3_bigint_arithmetic() {
    // BigInt literals (the suffix `n`) parse as `Literal::BigInt`;
    // the evaluator unboxes them into `Value::BigInt`. Arithmetic uses
    // num_bigint — no overflow, arbitrary precision.
    let src = r#"
namespace test.m3_bigint
  import anthill.prelude.{BigInt}
  operation main() -> BigInt =
    100000000000000000000n + 100000000000000000000n
end
"#;
    let mut interp = interp_for(src);
    let result = interp.call("test.m3_bigint.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    match result {
        Value::BigInt(n) => {
            assert_eq!(n.to_string(), "200000000000000000000");
        }
        other => panic!("expected BigInt, got {other:?}"),
    }
}

#[test]
fn m3_bigint_comparison() {
    let src = r#"
namespace test.m3_bigint_cmp
  import anthill.prelude.{BigInt}
  import anthill.prelude.Ord.{gt}
  operation main() -> Bool =
    gt(200000000000000000000n, 100000000000000000000n)
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_bigint_cmp.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(result.literal_bool(interp.kb()), Some(true));
}

#[test]
fn m3_bigint_to_int_fits() {
    // Value that fits in i64 round-trips via to_int → Option.some.
    let src = r#"
namespace test.m3_bigint_to_int
  import anthill.prelude.{BigInt, Option, Int64}
  import anthill.prelude.BigInt.{to_bigint, to_int}
  import anthill.prelude.Option.{none, some}

  operation main() -> Int64 =
    match to_int(to_bigint(42))
      case some(x) -> x
      case none() -> 0
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_bigint_to_int.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 42);
}

#[test]
fn m3_int_to_float_and_bigint_to_float() {
    // Int64.to_float is exact for small values; BigInt.to_float rounds to
    // nearest representable double. 1e20 fits in Float as 1.0e20.
    let src = r#"
namespace test.m3_bigint_to_float
  import anthill.prelude.BigInt.{to_float, to_bigint}

  operation main() -> Float =
    to_float(to_bigint(42)) + to_float(100000000000000000000n)
end
"#;
    let mut interp = interp_for(src);
    let result = interp
        .call("test.m3_bigint_to_float.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call main");
    // 42 + 1e20 ≈ 1e20 (the 42 is below mantissa precision); match floats
    // are approximate — assert it's at least 1e20 in magnitude.
    let f = expect_float(result);
    assert!(f >= 1.0e20, "expected ≥ 1e20, got {f}");
}

#[test]
fn m3_int_add_overflow_errors() {
    // Int64 arithmetic is exact — unlike Float, there's no large x where
    // x + 1 == x. Instead, the interesting edge case is overflow: i64::MAX
    // + 1 can't fit. We use checked_add, so this surfaces as
    // EvalError::Overflow rather than silently wrapping to i64::MIN. The
    // test drives via a Rust-side arg rather than a source literal, since
    // the Int64 literal grammar handles signed i64 but we want to be exact
    // about the boundary.
    let src = r#"
namespace test.m3_int_overflow
  operation inc(n: Int64) -> Int64 = n + 1
  operation main() -> Int64 = inc(9223372036854775807)
end
"#;
    let mut interp = interp_for(src);
    let err = interp.call("test.m3_int_overflow.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap_err();
    match err {
        // WI-880 — `Int64.add`, not `Numeric.add`. `+` still MINTS `Additive.add`; what
        // changed is which implementation runs it. The host arithmetic used to be one
        // function registered on the SPEC op that told the three carriers apart by
        // testing its operands, so the only name it could put in this error was the
        // spec's. It is keyed per carrier now (`int_add`, from `Int64`'s binding block),
        // and the diagnostic names the operation that actually overflowed.
        anthill_core::eval::EvalError::Overflow { op } => assert_eq!(op, "Int64.add"),
        other => panic!("expected Overflow, got {other:?}"),
    }
}

/// WI-876 — `Float` comparison, on the surface `Float` actually PROVIDES.
///
/// This test used to read `WeakOrd.max(1.5, 2.75)` and answer `2.75`. It no longer
/// can, and that is the fix rather than a casualty of it: `Float` provides
/// `PartialOrd` and deliberately NOT `Ord` (WI-644 / proposal 004 — an IEEE order
/// is PARTIAL, `NaN` is unordered), and `max` is an `Ord` operation. The old
/// answer came from a builtin registered on the SPEC op, which served every carrier
/// whether or not it provided the spec — and served this one with `total_cmp`, under
/// which `NaN` ranks LARGEST, exactly the "same program, opposite answers by backend"
/// that `wi645_float_nan_ieee_test` exists to forbid. With the host implementations
/// keyed per carrier, `WeakOrd.max` reaches only carriers that provide `Ord`.
///
/// The second arm pins the refusal so the change is a decision and not a drift, and
/// the third keeps `max` covered on a carrier that IS `Ord`.
///
/// WI-1102 SPLIT THE FIXTURE, and the split is the point rather than plumbing. The
/// `totalMax` line used to sit in the same namespace as the `PartialOrd` calls because
/// the failure was an EVAL-time `Internal` — the program loaded, and only calling it
/// raised. It is now a LOAD refusal, which takes the whole file with it, so the
/// unsatisfiable call gets its own program.
///
/// AND THE MESSAGE IS NOW PINNED, which the paragraph this replaces explicitly refused
/// to do: "the diagnostic is poor (an `Internal` from the unfilled requirement slot
/// rather than a load-time 'Float does not provide Eq, which Ord requires') because no
/// use-site `requires Ord` check exists — WI-883. Pinning the message would pin the
/// defect."
///
/// WI-1102 made it a load refusal, and this arm then pinned "`Float` provides no `Eq`" —
/// which was the refusal being right FOR THE WRONG REASON. `WeakOrd requires Eq[T]`, so
/// the call failed on a requirement the spec happens to carry; a carrier that provides
/// `Eq` and `PartialOrd` but not `WeakOrd` loaded clean and died at eval on
/// `WeakOrd.compare`. WI-883 discharges the spec ITSELF at the call, so the sentence now
/// names `WeakOrd` — backing that check out restores the `Eq` wording and fails this arm.
#[test]
fn m3_float_comparison_and_max() {
    let src = r#"
namespace test.m3_float_cmp
  import anthill.prelude.PartialOrd.{gt, lt, gte, lte}
  import anthill.prelude.Ord.{max}
  import anthill.prelude.Float.{nan}
  operation bigger() -> Bool = gt(2.75, 1.5)
  operation smaller() -> Bool = lt(2.75, 1.5)
  operation atLeast() -> Bool = gte(1.5, 1.5)
  operation atMost() -> Bool = lte(1.5, 1.5)
  operation nanIsUnordered() -> Bool = gt(nan, 1.5)
  operation intMax() -> Int64 = max(1, 2)
end
"#;
    let mut interp = interp_for(src);
    for (op, want) in [
        ("bigger", true),
        ("smaller", false),
        ("atLeast", true),
        ("atMost", true),
        // IEEE: a NaN operand is UNORDERED, so the comparison is false — `Float`'s
        // OWN host implementation, named in its binding's `operation_map`, rather
        // than a NaN branch inside a comparison shared with the total carriers.
        ("nanIsUnordered", false),
    ] {
        let got = interp
            .call(&format!("test.m3_float_cmp.{op}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
            .unwrap_or_else(|e| panic!("call {op}: {e:?}"));
        assert_eq!(got.literal_bool(interp.kb()), Some(want), "{op}");
    }

    // A `Float` is not `WeakOrd`, so the total `max` has no implementation for it. The
    // call is refused AT LOAD, naming the carrier and the SPEC it is not an instance of
    // — not `Eq`, the requirement `WeakOrd` also carries (WI-883).
    let float_max = r#"
namespace test.m3_float_max
  import anthill.prelude.{Float}
  import anthill.prelude.Ord.{max}
  operation totalMax() -> Float = max(1.5, 2.75)
end
"#;
    let errs = crate::common::try_load_kb_with(float_max)
        .err()
        .expect("`WeakOrd.max` on a `Float` must not load — `Float` provides no `Ord`");
    let text = errs.join("\n");
    assert!(
        text.contains("anthill.prelude.WeakOrd.max")
            && text.contains("`anthill.prelude.Float` provides no `anthill.prelude.WeakOrd`"),
        "the refusal must name the call, the carrier, and the spec the carrier is not an \
         instance of — WI-883; got:\n{text}"
    );

    let mut interp = interp_for(src);
    match interp
        .call("test.m3_float_cmp.intMax", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call intMax")
    {
        Value::Int(n) => assert_eq!(n, 2, "`max` still works on a carrier that IS `Ord`"),
        other => panic!("intMax: {other:?}"),
    }
}

#[test]
fn m3_operator_precedence() {
    // `x + y * z + w` should parse as `(x + (y * z)) + w`. For x=1 y=2 z=3 w=4
    // the correct value is 1 + 6 + 4 = 11. Incorrect groupings give: 21
    // ((x+y)*(z+w)), 15 (x+y*(z+w)), 13 ((x+y)*z+w). Any of those would be
    // flagged by this assertion.
    let src = r#"
namespace test.m3_prec
  operation compute(x: Int64, y: Int64, z: Int64, w: Int64) -> Int64 =
    x + y * z + w
  operation main() -> Int64 = compute(1, 2, 3, 4)
end
"#;
    let mut interp = interp_for(src);
    let result = interp.call("test.m3_prec.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 11);
}

#[test]
fn m3_tco_10000_tail_calls() {
    // Classic tail-recursive countdown. Under TCO, the recursive call
    // replaces the current frame on dispatch, so activation-stack depth
    // stays at 1 regardless of N. With a cap of 16 we can still run 10000
    // iterations; if TCO were broken, push-per-call would overflow at
    // ~depth 16.
    let src = r#"
namespace test.m3_tco
  import anthill.prelude.Ord.{gt}
  operation loop(n: Int64) -> Int64 =
    if gt(n, 0) then loop(n - 1) else 0
  operation main() -> Int64 = loop(10000)
end
"#;
    let mut interp = interp_for(src);
    interp.set_stack_depth_cap(16);
    let result = interp.call("test.m3_tco.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("call main");
    assert_eq!(expect_int(result, interp.kb()), 0);
}

#[test]
fn m3_string_concat_and_length() {
    let src = r#"
namespace test.m3_string
  import anthill.prelude.String.{concat, length}
  import anthill.prelude.Option.{none}
  operation greeting() -> String = concat("hi ", "there")
  operation main() -> Int64 = length(greeting())
end
"#;
    let mut interp = interp_for(src);
    assert_eq!(
        expect_int(
            interp.call("test.m3_string.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).unwrap(),
            interp.kb()
        ),
        8
    );
}

// ─── from eval_m4_test.rs ───
#[test]
fn m4_empty_stream_yields_none() {
    // StreamSource::Empty — immediate exhaustion. Drives the Rust-side
    // pump directly, confirming the arena + Empty arm.
    let mut interp = interp_for("namespace test.m4_empty end\n");
    let h = interp.alloc_stream(StreamSource::Empty);
    assert!(interp.stream_split_first(&h).unwrap().is_none());
}

#[test]
fn m4_pure_stream_yields_once_then_empty() {
    // StreamSource::Pure(v) — single-shot stream. First pump yields the
    // value; second pump yields none. Confirms in-place mutation of the
    // arena slot from Pure → Empty.
    let mut interp = interp_for("namespace test.m4_pure end\n");
    let payload = Value::Int(42);
    let h = interp.alloc_stream(StreamSource::Pure(Some(payload.clone())));
    let (v, rest) = interp
        .stream_split_first(&h)
        .unwrap()
        .expect("first pump yields");
    assert_eq!(v.literal_int64(interp.kb()), Some(42));
    assert!(
        interp.stream_split_first(&rest).unwrap().is_none(),
        "second pump yields none"
    );
}

#[test]
fn m4_resolver_stream_iterates_ancestor_query() {
    // Acceptance test. Load a user KB with an `ancestor` relation, build
    // `pattern_query(ancestor(...))` from the Rust side, wrap the resulting
    // `SearchStream` as a `Value::Stream`, then drive it through
    // `splitFirst` from an anthill program.
    let source = r#"
namespace test.m4_ancestor
  import anthill.prelude.{LogicalStream}
  import anthill.prelude.{Type, Error, Int64}
  import anthill.reflect.{Solution, ResolveStreamFailure}
  -- The type a stream the host builds is handed over at: a handle says neither its
  -- element nor its row, and a host call is typed as a body's is (proposal 074 §1.4).
  operation streamType() -> Type = LogicalStream[T = Solution, E = {Error[T = ResolveStreamFailure]}]
  import anthill.prelude.LogicalStream.{splitFirst}
  import anthill.prelude.Pair.{pair}
  import anthill.prelude.Option.{none, some}

  sort Person
    entity alice
    entity bob
    entity carol
  end

  sort Family
    entity ancestor(parent: Person, child: Person)
  end
  fact ancestor(parent: alice, child: bob)
  fact ancestor(parent: bob, child: carol)

  operation drain(s: LogicalStream) -> Int64 effects s.E =
    match splitFirst(s)
      case some(pair(_, rest)) -> 1 + drain(rest)
      case none() -> 0
end
"#;
    let mut interp = interp_for(source);

    // Build the LogicalQuery from the Rust side. We query
    // `ancestor(parent: ?p, child: bob)` — expect one solution (p=alice).
    // Field names on an entity are scoped to the entity; resolve qualified
    // so the discrim tree sees the same Symbol the loader used.
    let kb = interp.kb_mut();
    let ancestor_sym = kb
        .try_resolve_symbol("test.m4_ancestor.Family.ancestor")
        .expect("ancestor symbol");
    let bob_sym = kb
        .try_resolve_symbol("test.m4_ancestor.Person.bob")
        .unwrap();
    let pattern_query_sym = kb
        .try_resolve_symbol("anthill.reflect.LogicalQuery.pattern_query")
        .expect("pattern_query");
    // The loader's `reintern` path (load.rs:1867) creates unqualified
    // short-name symbols for named-arg keys in a fact head, so the query
    // pattern must use the same short-name Symbol to hash-cons equal
    // to the stored fact. Using the qualified entity-field Symbol (from
    // scan_definitions) gives a *different* Symbol and the discrim tree
    // won't match.
    let parent_field = kb.intern("parent");
    let child_field = kb.intern("child");
    let term_field = kb.intern("term");
    let p_name = kb.intern("p");
    let vid = kb.fresh_var(p_name);
    use anthill_core::kb::term::{Term, Var};
    let var_p = kb.alloc(Term::Var(Var::Global(vid)));
    // Nullary constructors in fact position are stored as `Term::Ref`, not
    // `Term::Fn` with empty args — the loader resolves bare identifiers
    // to Refs when they're known symbols. Match that shape so the discrim
    // tree sees a structural match.
    let bob_term = kb.alloc(Term::Ref(bob_sym));

    // pattern_query( ancestor(parent: ?p, child: bob) )
    let ancestor_pattern = Value::Entity {
        functor: ancestor_sym,
        pos: Vec::new().into(),
        named: vec![
            (parent_field, Value::term(var_p)),
            (child_field, Value::term(bob_term)),
        ]
        .into(),
    };
    let query = Value::Entity {
        functor: pattern_query_sym,
        pos: Vec::new().into(),
        named: vec![(term_field, ancestor_pattern)].into(),
    };

    // Lower + wrap as a Value::Stream on the Rust side (since we can't
    // construct a `KB` value from anthill code cleanly yet).
    let search = interp
        .kb_mut()
        .execute_typed_logical_query(&query)
        .expect("execute lowered");
    let stream_handle = interp.alloc_stream(StreamSource::Resolver {
        search: Some(search),
        layer: None,
    });
    let stream_val = Value::Stream(stream_handle);

    let at = interp.call("test.m4_ancestor.streamType", &[]).expect("the stream's type").value;
    let count = interp
        .call("test.m4_ancestor.drain", &[anthill_core::eval::HostValue::typed(stream_val, at)]).map(|h| h.value)
        .expect("drain runs end-to-end");
    assert_eq!(
        count.literal_int64(interp.kb()),
        Some(1),
        "drain count for single-match query"
    );
}

#[test]
fn m4_resolver_stream_iterates_multiple_solutions() {
    // Same as the single-solution test but the query has an unbound
    // `child`, so both facts match — we expect 2 yields before none.
    let source = r#"
namespace test.m4_multi
  import anthill.prelude.{LogicalStream}
  import anthill.prelude.{Type, Error, Int64}
  import anthill.reflect.{Solution, ResolveStreamFailure}
  -- The type a stream the host builds is handed over at: a handle says neither its
  -- element nor its row, and a host call is typed as a body's is (proposal 074 §1.4).
  operation streamType() -> Type = LogicalStream[T = Solution, E = {Error[T = ResolveStreamFailure]}]
  import anthill.prelude.LogicalStream.{splitFirst}
  import anthill.prelude.Pair.{pair}
  import anthill.prelude.Option.{none, some}

  sort Person
    entity alice
    entity bob
    entity carol
  end

  sort Family
    entity ancestor(parent: Person, child: Person)
  end
  fact ancestor(parent: alice, child: bob)
  fact ancestor(parent: bob, child: carol)

  operation drain(s: LogicalStream) -> Int64 effects s.E =
    match splitFirst(s)
      case some(pair(_, rest)) -> 1 + drain(rest)
      case none() -> 0
end
"#;
    let mut interp = interp_for(source);

    let kb = interp.kb_mut();
    let ancestor_sym = kb
        .try_resolve_symbol("test.m4_multi.Family.ancestor")
        .unwrap();
    let pattern_query_sym = kb
        .try_resolve_symbol("anthill.reflect.LogicalQuery.pattern_query")
        .unwrap();
    let parent_field = kb.intern("parent");
    let child_field = kb.intern("child");
    let term_field = kb.intern("term");
    let p = kb.intern("p");
    let c = kb.intern("c");
    let vp = kb.fresh_var(p);
    let vc = kb.fresh_var(c);
    use anthill_core::kb::term::{Term, Var};
    let var_p = kb.alloc(Term::Var(Var::Global(vp)));
    let var_c = kb.alloc(Term::Var(Var::Global(vc)));

    let ancestor_pattern = Value::Entity {
        functor: ancestor_sym,
        pos: Vec::new().into(),
        named: vec![
            (parent_field, Value::term(var_p)),
            (child_field, Value::term(var_c)),
        ]
        .into(),
    };
    let query = Value::Entity {
        functor: pattern_query_sym,
        pos: Vec::new().into(),
        named: vec![(term_field, ancestor_pattern)].into(),
    };

    let search = interp
        .kb_mut()
        .execute_typed_logical_query(&query)
        .expect("execute lowered");
    let stream_handle = interp.alloc_stream(StreamSource::Resolver {
        search: Some(search),
        layer: None,
    });
    let stream_val = Value::Stream(stream_handle);

    let at = interp.call("test.m4_multi.streamType", &[]).expect("the stream's type").value;
    let count = interp
        .call("test.m4_multi.drain", &[anthill_core::eval::HostValue::typed(stream_val, at)]).map(|h| h.value)
        .expect("drain runs");
    // Exactly the two user facts. WI-515: the loader used to also assert a
    // synthetic per-entity "declaration fact" (`ancestor(parent: <Person
    // type>, child: <Person type>)` under sort Entity) that a fully-unbound
    // query structurally matched, inflating this count to 3.
    assert_eq!(
        count.literal_int64(interp.kb()),
        Some(2),
        "drain count for fully-unbound query"
    );
}

#[test]
fn m4_take_n_on_infinite_native_stream() {
    // Infinite producer (Native closure emits 1, 2, 3, …) paired with a
    // bounded consumer. Confirms:
    //   - splitFirst is pulled exactly N times (the closure's counter
    //     reports its final value),
    //   - takeN returns N on early termination,
    //   - the arena slot is reclaimed when the stream handle drops, even
    //     though the underlying producer could have kept emitting.
    let src = r#"
namespace test.m4_take
  import anthill.prelude.{LogicalStream}
  import anthill.prelude.{Type, Error, Int64}
  import anthill.reflect.{Solution, ResolveStreamFailure}
  -- The type a stream the host builds is handed over at: a handle says neither its
  -- element nor its row, and a host call is typed as a body's is (proposal 074 §1.4).
  operation streamType() -> Type = LogicalStream[T = Int64, E = {}]
  import anthill.prelude.LogicalStream.{splitFirst}
  import anthill.prelude.Pair.{pair}
  import anthill.prelude.Ord.{gt}
  import anthill.prelude.Option.{none, some}

  operation takeN(s: LogicalStream, n: Int64) -> Int64 effects s.E =
    if gt(n, 0) then
      match splitFirst(s)
        case some(pair(_, rest)) -> 1 + takeN(rest, n - 1)
        case none() -> 0
    else 0
end
"#;
    let mut interp = interp_for(src);

    // Counter captured by-move into the producer closure. Each pump bumps
    // the counter and yields it — unbounded source, no None return path.
    let pulls = std::rc::Rc::new(std::cell::Cell::new(0i64));
    let pulls_for_closure = pulls.clone();
    let producer = Box::new(move || {
        let n = pulls_for_closure.get() + 1;
        pulls_for_closure.set(n);
        Some(Value::Int(n))
    });
    let at = interp.call("test.m4_take.streamType", &[]).expect("the stream's type").value;
    let handle = interp.alloc_stream(StreamSource::Native(producer));
    assert_eq!(interp.stream_arena_live_count(), 1);

    let count = interp
        .call(
            "test.m4_take.takeN",
            &[
                anthill_core::eval::HostValue::typed(Value::Stream(handle), at),
                Value::Int(5).into(),
            ],
        ).map(|h| h.value)
        .expect("takeN runs");
    assert_eq!(count.literal_int64(interp.kb()), Some(5), "takeN returns 5");

    // Producer was pumped exactly 5 times — confirms laziness: we didn't
    // drain ahead of the consumer.
    assert_eq!(pulls.get(), 5, "producer was pulled once per solution");

    // The handle we passed into takeN was moved — takeN's locals dropped
    // on return. Arena slot must be reclaimed.
    assert_eq!(
        interp.stream_arena_live_count(),
        0,
        "slot reclaimed after early termination"
    );
}

#[test]
fn m4_mplus_finite_then_infinite() {
    // MPlus{finite, infinite}: the consumer first sees everything the
    // finite (left) side produces, then transitions to the infinite
    // (right) side. Pumping N > |finite| values confirms:
    //   - Ordering: left drains before right — left's element comes first.
    //   - Right is not pulled until left exhausts — infinite's counter
    //     shows only (N - |finite|) pulls.
    //   - After left exhausts, the continuation handle points at right
    //     directly (the MPlus wrapper is collapsed), so pulling more
    //     from that handle doesn't re-traverse the exhausted left.
    let mut interp = interp_for("namespace test.m4_mplus end\n");

    let left = interp.alloc_stream(StreamSource::Pure(Some(Value::Int(99))));

    let pulls = std::rc::Rc::new(std::cell::Cell::new(0i64));
    let pulls_for_closure = pulls.clone();
    let producer = Box::new(move || {
        let n = pulls_for_closure.get() + 1;
        pulls_for_closure.set(n);
        Some(Value::Int(n))
    });
    let right = interp.alloc_stream(StreamSource::Native(producer));

    let mut stream = interp.alloc_stream(StreamSource::MPlus { left, right });
    assert_eq!(interp.stream_arena_live_count(), 3);

    let mut values = Vec::new();
    for _ in 0..4 {
        let (v, rest) = interp.stream_split_first(&stream).unwrap().expect("more");
        values.push(v);
        stream = rest;
    }

    let ints: Vec<i64> = values
        .iter()
        .filter_map(|v| v.literal_int64(interp.kb()))
        .collect();
    assert_eq!(
        ints,
        vec![99, 1, 2, 3],
        "left drains before right, in order"
    );
    assert_eq!(
        pulls.get(),
        3,
        "infinite was pulled exactly (N - |finite|) times"
    );

    drop(stream);
    assert_eq!(
        interp.stream_arena_live_count(),
        0,
        "all arena slots reclaimed"
    );
}

#[test]
fn m4_mplus_finite_then_empty() {
    // MPlus{finite, empty}: consumer sees the left side's elements and
    // then `none` — the right-empty arm must terminate cleanly rather
    // than looping forever or producing a spurious extra yield.
    let mut interp = interp_for("namespace test.m4_mplus_fe end\n");
    let left = interp.alloc_stream(StreamSource::Pure(Some(Value::Int(42))));
    let right = interp.alloc_stream(StreamSource::Empty);
    let stream = interp.alloc_stream(StreamSource::MPlus { left, right });

    let (v, rest) = interp
        .stream_split_first(&stream)
        .unwrap()
        .expect("first yields");
    assert_eq!(v.literal_int64(interp.kb()), Some(42));
    assert!(
        interp.stream_split_first(&rest).unwrap().is_none(),
        "then exhausted"
    );

    drop(rest);
    drop(stream);
    assert_eq!(interp.stream_arena_live_count(), 0);
}

#[test]
fn m4_mplus_empty_then_finite() {
    // MPlus{empty, finite}: left yields none on the first pump, so the
    // resolver recurses into right immediately. The continuation handle
    // the caller gets back points at `right` directly — the MPlus
    // wrapper is effectively collapsed after left exhausts.
    let mut interp = interp_for("namespace test.m4_mplus_ef end\n");
    let left = interp.alloc_stream(StreamSource::Empty);
    let right = interp.alloc_stream(StreamSource::Pure(Some(Value::Int(7))));
    let stream = interp.alloc_stream(StreamSource::MPlus { left, right });

    let (v, rest) = interp
        .stream_split_first(&stream)
        .unwrap()
        .expect("first yields");
    assert_eq!(
        v.literal_int64(interp.kb()),
        Some(7),
        "right's element surfaces when left is empty"
    );
    assert!(interp.stream_split_first(&rest).unwrap().is_none());

    drop(rest);
    drop(stream);
    assert_eq!(interp.stream_arena_live_count(), 0);
}

#[test]
fn m4_stream_handle_reclaimed_after_exhaustion() {
    // Pump a Pure stream to exhaustion, drop all handles — the arena slot
    // must be reclaimed. Confirms refcount + Drop cascade.
    let mut interp = interp_for("namespace test.m4_rc end\n");
    let h = interp.alloc_stream(StreamSource::Pure(Some(Value::Int(1))));
    assert_eq!(interp.stream_arena_live_count(), 1);
    let _ = interp.stream_split_first(&h).unwrap();
    let _ = interp.stream_split_first(&h).unwrap();
    drop(h);
    assert_eq!(interp.stream_arena_live_count(), 0, "slot reclaimed");
}

// ─── from eval_m5_test.rs ───
#[test]
fn m5_println_captured_to_buffer() {
    let src = r#"
namespace test.m5_print
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, print, println, ConsoleOutput}

  operation greet(c: Console) -> Unit effects ConsoleOutput =
    println(c, "hello")
end
"#;
    let mut interp = interp_for(src);
    let (buf, handler) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", handler)
        .expect("register output handler");

    // Pass the Console entity as the argument.
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .expect("Console.console symbol");
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };

    interp
        .call("test.m5_print.greet", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("greet runs");
    assert_eq!(buf.borrow().as_str(), "hello\n");
}

#[test]
fn m5_print_no_newline() {
    let src = r#"
namespace test.m5_print2
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, print, ConsoleOutput}

  operation speak(c: Console) -> Unit effects ConsoleOutput = print(c, "hi")
end
"#;
    let mut interp = interp_for(src);
    let (buf, handler) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", handler)
        .unwrap();
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };
    interp
        .call("test.m5_print2.speak", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("speak runs");
    assert_eq!(buf.borrow().as_str(), "hi");
}

#[test]
fn m5_eprintln_goes_only_to_stderr_buffer() {
    let src = r#"
namespace test.m5_eprint
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, println, eprintln, ConsoleOutput, ConsoleError}

  operation diag(c: Console) -> Unit effects {ConsoleError, ConsoleOutput} =
    let _ = eprintln(c, "oops")
    println(c, "ok")
end
"#;
    let mut interp = interp_for(src);
    let (out_buf, out_handler) = buffered_console();
    let (err_buf, err_handler) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", out_handler)
        .unwrap();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleError", err_handler)
        .unwrap();
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };
    interp
        .call("test.m5_eprint.diag", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("diag runs");
    assert_eq!(out_buf.borrow().as_str(), "ok\n");
    assert_eq!(err_buf.borrow().as_str(), "oops\n");
}

#[test]
fn m5_read_line_returns_scripted_input() {
    let src = r#"
namespace test.m5_read
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, read_line, ConsoleInput}

  operation ask(c: Console) -> String effects ConsoleInput = read_line(c)
end
"#;
    let mut interp = interp_for(src);
    let (queue, handler) = scripted_console_input(&["ruslan", "ignored_second_line"]);
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleInput", handler)
        .unwrap();
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };

    let got = interp
        .call("test.m5_read.ask", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("ask runs");
    assert_eq!(scalar_str(interp.kb(), &got).as_deref(), Some("ruslan"));
    // One line remains in the queue — the second scripted line.
    assert_eq!(queue.borrow().len(), 1);
}

#[test]
fn m5_read_then_print_roundtrip() {
    let src = r#"
namespace test.m5_round
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, println, read_line, ConsoleInput, ConsoleOutput}

  operation echo(c: Console) -> Unit effects {ConsoleInput, ConsoleOutput} =
    let line = read_line(c)
    println(c, line)
end
"#;
    let mut interp = interp_for(src);
    let (buf, out_h) = buffered_console();
    let (_q, in_h) = scripted_console_input(&["alice"]);
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", out_h)
        .unwrap();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleInput", in_h)
        .unwrap();
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };
    interp
        .call("test.m5_round.echo", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("echo runs");
    assert_eq!(buf.borrow().as_str(), "alice\n");
}

#[test]
fn m5_unhandled_effect_errors_cleanly() {
    // No handler registered -> invoking Console.print should surface a
    // clean Internal error, not panic. This is the fallback if a user
    // forgets to register a handler (or registered only one side).
    let src = r#"
namespace test.m5_unhandled
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, println, ConsoleOutput}

  operation speak(c: Console) -> Unit effects ConsoleOutput = println(c, "x")
end
"#;
    let mut interp = interp_for(src);
    // Deliberately no register_effect_handler call.
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };
    let err = interp
        .call("test.m5_unhandled.speak", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .unwrap_err();
    // WI-20260911-0V0F7 — `UnhandledEffect`, not `Internal`. A missing handler is not
    // an evaluator-INVARIANT violation: the SLD→eval bridge's scratch interpreter has an
    // EMPTY effect registry by construction, so this is the ordinary outcome there —
    // while `bridge_op_to_eval` `debug_assert`s on `Internal`, which made a program that
    // merely instantiated a parametric effect row ABORT a debug build. The variant
    // existed with no producer; this is its producer.
    assert!(
        matches!(&err, anthill_core::eval::EvalError::UnhandledEffect { name, .. }
            if name == "anthill.prelude.Console.ConsoleOutput"),
        "expected UnhandledEffect for ConsoleOutput, got {err:?}",
    );
}

#[test]
fn m5_handler_replacement_works_mid_run() {
    // Register a handler, run, swap it, run again — verifies the
    // take/register round-trip actually replaces and doesn't just
    // stack underneath.
    let src = r#"
namespace test.m5_swap
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{console, println, ConsoleOutput}

  operation speak(c: Console, s: String) -> Unit effects ConsoleOutput = println(c, s)
end
"#;
    let mut interp = interp_for(src);
    let (buf1, h1) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", h1)
        .unwrap();
    let console_sym = interp
        .kb()
        .try_resolve_symbol("anthill.prelude.Console.console")
        .unwrap();
    let console_val = Value::Entity {
        functor: console_sym,
        pos: Vec::new().into(),
        named: Vec::new().into(),
    };
    interp
        .call(
            "test.m5_swap.speak",
            &anthill_core::eval::HostValue::all(&[console_val.clone(), Value::Str("first".into())]),
        ).map(|h| h.value)
        .unwrap();
    assert_eq!(buf1.borrow().as_str(), "first\n");

    let (buf2, h2) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", h2)
        .unwrap();
    interp
        .call(
            "test.m5_swap.speak",
            &anthill_core::eval::HostValue::all(&[console_val, Value::Str("second".into())]),
        ).map(|h| h.value)
        .unwrap();
    assert_eq!(buf2.borrow().as_str(), "second\n", "new handler captured");
    // The original buffer is untouched by the second call.
    assert_eq!(buf1.borrow().as_str(), "first\n", "old buffer unchanged");
}

// ─── from eval_m5_modify_test.rs ───
//
// WI-200 retired `ModifyRuntime` and the standard `Modify` handler it routed to (proposal 037
// §3.5, §4.1): a base sort's runtime is its own operations, and a sort with no operations of its
// own has nothing that writes it. The handler's own rows — a nullary resource written and read,
// a read before any write, two resources kept apart, a resource with fields refused, a
// self-reference refused as a cycle, a host round trip — went with it. The two rows below
// replace them: the program they ran is refused at load, and no standard handler answers
// `Modify`. The three after those are about the registry and use `Clock`.

/// THE M5 SHAPE IS REFUSED AT LOAD: `CounterState` has no operations of its own, so nothing
/// writes it, and the generic `get`/`set` it was written through name nothing.
///
/// BACK-OUT: `ModifyRuntime` and its binding block restored, and the program loads (measured
/// with the CLI built at the parent commit), so this fails.
#[test]
fn m5_modify_through_the_retired_runtime_is_refused_at_load() {
    let src = r#"
namespace test.m5_counter
  import anthill.prelude.{Int64, Unit, Modify, Modifiable}
  import ModifyRuntime.{get, set}

  sort CounterState
    provides Modifiable[T = Self]
    entity counter
  end

  operation write(c: CounterState, n: Int64) -> Unit effects Modify[c] = set(c, n)
  operation read(c: CounterState) -> Int64 = get(c)
end
"#;
    let errs = crate::common::load_errors_of(src);
    assert!(
        errs.iter().any(|e| e.contains("unresolved import 'ModifyRuntime'")),
        "`ModifyRuntime` names nothing: {errs:#?}"
    );
}

/// THE STANDARD HANDLERS ARE FIVE, AND NONE IS `Modify`'s: three `Console`, `Error` and
/// `Clock`. A program that prints and reads the clock runs under them, with the console
/// buffered.
///
/// BACK-OUT: a `Modify` entry put back in `register_standard_effect_handlers`, and the count
/// half fails (measured). The run half is a control and passes either way, by design.
#[test]
fn the_standard_handlers_are_five_and_none_is_modifys() {
    let src = r#"
namespace test.m5_standard
  import anthill.prelude.{Console, Unit, String}
  import anthill.prelude.Console.{println, ConsoleOutput}
  import anthill.prelude.Time.{now, Clock}

  operation stampLine(c: Console) -> Unit effects {ConsoleOutput, Clock} = println(c, now())
end
"#;
    let mut interp = interp_for(src);
    interp
        .register_standard_effect_handlers()
        .expect("register the standard effect handlers");
    let standard = [
        "anthill.prelude.Console.ConsoleOutput",
        "anthill.prelude.Console.ConsoleError",
        "anthill.prelude.Console.ConsoleInput",
        "anthill.prelude.Error",
        "anthill.prelude.Time.Clock",
    ];
    for name in standard {
        assert!(interp.take_effect_handler(name).is_some(), "{name} is registered");
    }
    assert!(
        interp.take_effect_handler("anthill.prelude.Modify").is_none(),
        "no handler answers `Modify`"
    );

    interp
        .register_standard_effect_handlers()
        .expect("register the standard effect handlers again");
    let (buf, h) = buffered_console();
    interp
        .register_effect_handler("anthill.prelude.Console.ConsoleOutput", h)
        .unwrap();
    let console_val = crate::common::symbol_term(&mut interp, "anthill.prelude.Console.console");
    interp
        .call("test.m5_standard.stampLine", &anthill_core::eval::HostValue::all(&[console_val])).map(|h| h.value)
        .expect("prints the clock");
    let line = buf.borrow().clone();
    assert!(
        line.len() == "2000-01-01T00:00:00Z\n".len() && line.ends_with("Z\n"),
        "a timestamp line: {line:?}"
    );
}

#[test]
fn m5_handler_taken_is_none() {
    // take_effect_handler pulls the handler out; subsequent invoke should
    // surface a clean "no handler" error rather than panicking. On `Clock`,
    // which a real operation (`Time.now`) dispatches to, since WI-200 retired
    // the `Modify` handler this row used.
    let mut interp = interp_for("namespace test.m5_take end\n");
    interp
        .register_effect_handler(
            "anthill.prelude.Time.Clock",
            anthill_core::eval::effects::system_clock_handler(),
        )
        .expect("register the Clock handler");
    let taken = interp.take_effect_handler("anthill.prelude.Time.Clock");
    assert!(
        taken.is_some(),
        "take returns the previously-registered handler"
    );

    let now_sym = interp.kb_mut().intern("now");
    let err = interp
        .invoke_effect_handler("anthill.prelude.Time.Clock", now_sym, &[])
        .unwrap_err();
    // WI-20260911-0V0F7 — `UnhandledEffect`, not `Internal`; see
    // `m5_unhandled_effect_errors_cleanly` for why the classification moved.
    assert!(
        matches!(&err, EvalError::UnhandledEffect { name, .. } if name == "anthill.prelude.Time.Clock"),
        "expected UnhandledEffect for Clock, got {err:?}",
    );
}

#[test]
fn wi389_throw_action_surfaces_as_raised() {
    // WI-389: a handler returning HandlerAction::Throw(payload, type_value) is
    // interpreted at the dispatch site as EvalError::Raised carrying the
    // same payload — the substrate WI-073's Error handler builds on. A host's
    // direct invocation runs no operation, so nothing narrows what it raises.
    // Error-ness lives in the channel (the Throw variant), not in the
    // value: the payload is an ordinary opaque Value, preserved verbatim.
    use anthill_core::eval::effects::HandlerAction;
    let mut interp = interp_for("namespace test.wi389 end\n");

    let payload = Value::Str("boom".into());
    let payload_for_handler = payload.clone();
    interp
        .register_effect_handler(
            "anthill.prelude.Time.Clock",
            Box::new(move |interp, _op_sym, _args| {
                let type_value = interp.type_value_of(&payload_for_handler)?;
                Ok(HandlerAction::Throw(payload_for_handler.clone(), type_value))
            }),
        )
        .expect("register throwing handler");

    let op_sym = interp.kb_mut().intern("raise");
    let err = interp
        .invoke_effect_handler("anthill.prelude.Time.Clock", op_sym, &[])
        .unwrap_err();
    match err {
        EvalError::Raised { payload: got, .. } => {
            assert_eq!(
                scalar_str(interp.kb(), &got).as_deref(),
                Some("boom"),
                "payload preserved through the channel"
            );
        }
        other => panic!("expected EvalError::Raised, got {other:?}"),
    }
}

#[test]
fn wi389_fail_action_surfaces_its_reason() {
    // WI-389: Fail carries a reason (the "why" of the branch abort). Until
    // the Branch substrate (WI-075) wires the real resolver-fail path, a
    // Fail reaching the dispatch site surfaces as a loud, structured
    // HandlerError (NotYetSupported) whose rendered message includes that reason.
    use anthill_core::eval::effects::HandlerAction;
    let mut interp = interp_for("namespace test.wi389_fail end\n");
    interp
        .register_effect_handler(
            "anthill.prelude.Time.Clock",
            Box::new(|_interp, _op_sym, _args| {
                Ok(HandlerAction::Fail(Value::Str(
                    "no candidate matched".into(),
                )))
            }),
        )
        .expect("register failing handler");

    let op_sym = interp.kb_mut().intern("fail");
    let err = interp
        .invoke_effect_handler("anthill.prelude.Time.Clock", op_sym, &[])
        .unwrap_err();
    match &err {
        EvalError::HandlerError {
            reason: anthill_core::eval::HandlerErrorReason::NotYetSupported { action, detail, .. },
            ..
        } => {
            assert_eq!(*action, "Fail");
            assert!(
                detail
                    .as_deref()
                    .unwrap_or("")
                    .contains("no candidate matched"),
                "the Fail reason should be carried, got {detail:?}",
            );
        }
        other => panic!("expected HandlerError NotYetSupported, got {other:?}"),
    }
    // The rendered message says both the reason and which substrate is missing.
    let rendered = err.to_string();
    assert!(
        rendered.contains("no candidate matched"),
        "rendered: {rendered}"
    );
    assert!(rendered.contains("WI-075"), "rendered: {rendered}");
}

#[test]
fn wi073_raise_surfaces_as_raised_with_payload() {
    // WI-073 (end-to-end): invoking the Error.raise operation routes through
    // the error_raise builtin to the default Error handler (installed by
    // register_standard_effect_handlers), which Throws the payload; the
    // dispatch site surfaces it as EvalError::Raised carrying that payload
    // verbatim. Chain: raise -> builtin -> Error handler -> Throw -> Raised.
    let mut interp = interp_for("namespace test.wi073 end\n");
    interp
        .register_standard_effect_handlers()
        .expect("register standard effect handlers");

    let err = interp
        .call(
            "anthill.prelude.Error.raise",
            &anthill_core::eval::HostValue::all(&[Value::Str("kaboom".into())]),
        ).map(|h| h.value)
        .unwrap_err();
    match err {
        EvalError::Raised { payload, .. } => {
            assert_eq!(
                scalar_str(interp.kb(), &payload).as_deref(),
                Some("kaboom"),
                "payload preserved verbatim"
            );
        }
        other => panic!("expected EvalError::Raised, got {other:?}"),
    }
}

#[test]
fn wi350_eval_resolves_abstract_spec_op_from_value_runtime_sort() {
    // WI-350 (eval leg): a body-less spec op (`Box.peek` — a self-receiver
    // spec, `peek(b: Box)`) called on a concrete value resolves the impl
    // from the value's OWN runtime sort. The typer leaves abstract-receiver
    // spec-op calls un-rewritten (the concrete impl is the value's concern,
    // not pinnable statically); the interpreter must then resolve
    // `Box.peek(lbox(7))` to `ListBox.peek` via the receiver value's functor
    // → parent sort → sort-ops table. Without the leg, dispatch raises
    // `UnknownOperation` on the body-less `Box.peek`.
    let src = r#"
namespace test.wi350_box
  sort Box
    sort T = ?
    operation peek(b: Self) -> Int64
  end
  sort ListBox
    entity lbox(item: Int64)
    provides Box[T = Int64]
    operation peek(b: ListBox) -> Int64 = match b case lbox(x) -> x
  end
  -- `b : Box` is an abstract spec value, so `Box.peek(b)` types through the
  -- interface and stays `Box.peek` (no static impl pinned). At runtime `b`
  -- is the concrete ListBox the caller threads in.
  operation use_box(b: Box) -> Int64 = Box.peek(b)
  operation main() -> Int64 = use_box(lbox(7))
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let result = interp
        .call("test.wi350_box.main", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("in-body Box.peek on a ListBox value resolves via the value's runtime sort");
    assert_eq!(expect_int(result, interp.kb()), 7);
}

#[test]
fn wi343_list_splitfirst_is_a_functional_stream_primitive() {
    // proposal library/002: List provides Stream, with `splitFirst` as the
    // primitive (not a hollow `fact Stream[T]`). `splitFirst(aList)` must
    // dispatch to List's impl (concrete carrier, WI-350) and decompose a
    // non-empty list to `some(pair(head, tail))`, so a List genuinely acts as
    // a Stream at runtime. (The element type does not thread through the
    // destructured `Pair` at the type level yet — a separate typer-inference
    // limitation — so this asserts the runtime `some(...)` decomposition
    // rather than extracting a typed element.)
    let src = r#"
namespace test.wi343_list_stream
  import anthill.prelude.{List, Bool}
  import anthill.prelude.List.{splitFirst}
  import anthill.prelude.Option.{some, none}

  operation nonempty_via_splitfirst() -> Bool =
    match splitFirst([1, 2])
      case some(_) -> true
      case none() -> false
end
"#;
    let kb = load_kb_with(src);
    let mut interp = Interpreter::new(kb);
    let nonempty = interp
        .call("test.wi343_list_stream.nonempty_via_splitfirst", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("splitFirst on a non-empty List must dispatch to List's Stream impl");
    assert_eq!(
        expect_bool(nonempty, interp.kb()),
        true,
        "splitFirst([1,2]) must be some(...)"
    );
}

/// WI-365 / WI-362 trip-wire. `collect` is a `Stream` spec op whose DEFAULT BODY
/// (over the primitive `splitFirst`) now typechecks on the abstract `Stream`
/// sort. Consuming a `List` as a `Stream`, `collect([1,2,3])` dispatches to that
/// default body; its inner `splitFirst` resolves to `List`'s impl, peeling the
/// list element by element back into a `List`. `length` of the result is 3 —
/// proving the default body is both typecheckable (WI-365) and executable end to
/// end (WI-362).
#[test]
fn wi362_collect_over_list_when_typer_grounds_effect_and_element() {
    let src = r#"
namespace test.wi362_collect
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{length}
  import anthill.prelude.FiniteCollection.{collect}

  operation collect_len() -> Int64 = length(collect([1, 2, 3]))
end
"#;
    // `interp_for` registers the standard eval builtins (`length`'s `add`,
    // etc.); the bare `Interpreter::new` would leave them unregistered.
    let mut interp = interp_for(src);
    let len = interp
        .call("test.wi362_collect.collect_len", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("collect over a List, dispatched through Stream's default body, must run");
    assert_eq!(
        expect_int(len, interp.kb()),
        3,
        "collect([1,2,3]) then length must be 3"
    );
}

/// `takeN` default body, executed end to end: `takeN([1,2,3,4,5], 2)` peels two
/// elements via `splitFirst`, short-circuiting at `n = 0` through the lazy `if`.
#[test]
fn wi362_take_n_over_list_executes() {
    let src = r#"
namespace test.wi362_taken
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{length}
  import anthill.prelude.Stream.{takeN}

  operation taken_len() -> Int64 = length(takeN([1, 2, 3, 4, 5], 2))
end
"#;
    // `interp_for` registers the standard eval builtins (`gt`/`sub` in takeN,
    // `add` in length); the bare `Interpreter::new` would leave them unregistered.
    let mut interp = interp_for(src);
    let len = interp
        .call("test.wi362_taken.taken_len", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("takeN over a List, dispatched through Stream's default body, must run");
    assert_eq!(
        expect_int(len, interp.kb()),
        2,
        "takeN([1,2,3,4,5], 2) then length must be 2"
    );
}

/// WI-362 Part 1: `Stream` provides `Iterable` (`iterator(s) = s`, proposal
/// library/002 "Relationship to Stream"). Asserts the provider fact
/// `SortProvidesInfo(sort_ref: Stream, spec: SortView(Iterable, …))` is
/// registered, so a value typed as a `Stream` is admissible wherever an
/// `Iterable` is required (the shared read interface). Loading the stdlib at all
/// already proves `stream.anthill` (incl. the `stream`↔`iterable` cyclic import
/// and `iterator(s: Stream) -> Stream = s`) typechecks; this pins the provision
/// itself rather than just clean load.
#[test]
fn wi362_stream_provides_iterable() {
    use anthill_core::kb::term::Term;
    let interp = interp_for("namespace test.wi362_iter\nend\n");
    let kb = interp.kb();
    let provides = kb
        .try_resolve_symbol("anthill.reflect.SortProvidesInfo")
        .expect("SortProvidesInfo sort must exist");
    // Functor qualified name of a name term (`Fn` / `Ref` / `Ident`).
    let functor_qn = |t| match kb.get_term(t) {
        Term::Fn { functor, .. } | Term::Ref(functor) | Term::Ident(functor) => {
            Some(kb.qualified_name_of(*functor).to_string())
        }
        _ => None,
    };
    let found = kb.rules_by_functor(provides).into_iter().any(|rid| {
        if !kb.is_fact(rid) {
            return false;
        }
        let Some(named) = kb.fact_head_named_args(rid) else {
            return false;
        };
        let get = |key: &str| {
            named
                .iter()
                .find(|(s, _)| kb.local_name_of(*s) == key)
                .map(|(_, t)| *t)
        };
        let (Some(sort_ref), Some(spec)) = (get("sort_ref"), get("spec")) else {
            return false;
        };
        // sort_ref base = Stream; spec = SortView(Iterable, …) → first positional
        // arg's functor = Iterable.
        let carrier_is_stream = functor_qn(sort_ref).as_deref() == Some("anthill.prelude.Stream");
        let spec_base = match kb.get_term(spec) {
            Term::Fn { pos_args, .. } => pos_args.first().copied().and_then(functor_qn),
            _ => None,
        };
        carrier_is_stream && spec_base.as_deref() == Some("anthill.prelude.Iterable")
    });
    assert!(
        found,
        "stream.anthill must register `fact Iterable[C = Stream]` \
         (SortProvidesInfo sort_ref=Stream, spec base=Iterable)",
    );
}
