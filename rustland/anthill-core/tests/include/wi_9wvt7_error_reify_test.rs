//! WI-20260908-9WVT7 / proposal 027.4 — `Error.reify` and `Result`: anthill code
//! CATCHING a raise, end to end.
//!
//! Before this, nothing in the language could catch anything — measured, no operation
//! anywhere in `stdlib/anthill/` reified an effect, so every operation declaring
//! `effects Error` was uncatchable from anthill. This file drives the whole layer:
//! `Error.reify(lambda () -> …)` runs a thunk behind a boundary frame, a raise inside it
//! aborts THERE and arrives as `err(payload)`, and the payload is read back AS A VALUE.
//!
//! WHY EVERY ROW HERE RUNS. `match` arms are not checked against the scrutinee's sort —
//! measured, `operation f(b: Boom) -> Int64 = match b case other(n) -> n`, where `other`
//! belongs to an unrelated sort, LOADS CLEAN. So an acceptance that only destructures the
//! recovered payload proves nothing at load time. Each test below calls the operation and
//! asserts the value that comes back.
//!
//! WHAT FAILS WHEN THE BOUNDARY IS BACKED OUT — MEASURED, by disabling the
//! `AwaitState::ReifyBoundary` dispatch arm in `dispatch_resolved_operation` so
//! `Error.reify` falls through to the ordinary routes: EVERY row that calls `reify` dies
//! `OperationBodyMissing { name: "anthill.prelude.Error.reify" }` — the declaration has no
//! body and no builtin, which is exactly why the boundary cannot be either. The two that
//! survive are named below.
//!
//! A COUNT IS NOT WRITTEN HERE ON PURPOSE. Tallies in this header drifted twice — one
//! said "8 failed, 2 passed" and one "3 failed, 12 passed" against a file that has had
//! 11, 12, 20 and now 21 rows — and a tally nobody can reproduce makes the next
//! re-measurement unable to tell a new regression from stale arithmetic. What a back-out
//! owes is the SET, which is what each row states at its own site.
//!
//! PASS EITHER WAY BY DESIGN, and each is here for a different reason:
//!
//!   * `a_row_without_error_is_still_refused` measures the TYPER — the discharge is in
//!     the SIGNATURE (WI-329) and needs no runtime. It is what stops a future change
//!     that catches at run time while quietly ceasing to discharge at load time.
//!   * `an_unreified_raise_still_escapes` measures that `reify` is the ONLY thing that
//!     catches: the layer must not have turned every raise into a value.
//!
//! `a_non_raised_error_is_not_caught` is a control of the third kind — it fails under
//! the back-out too (its `reify` call is gone with the rest), so it does not separate
//! the boundary from nothing. What it separates is the boundary from a WIDER one: it
//! goes red the moment recovery accepts anything but `EvalError::Raised`, which no
//! other row here would notice.
//!
//! THE NARROWING — "catch only the payload this boundary is typed at" — is measured
//! separately, by making the boundary's test answer `true` unconditionally (the old
//! carrier-only rule, "is this a raise"). The test was `payload_matches` and is
//! `Interpreter::boundary_admits` since WI-20261016-YM8HD, the boundary asking the
//! `TypePattern` it required, and `type_admits` of the `TypeValue` it requires since 077 S3b
//! (one `TypeValue`; not measured again). The rows that go red are exactly the ones about
//! a boundary NOT catching something:
//! `a_boundary_declines_a_payload_it_is_not_typed_at`,
//! `each_raise_reaches_the_boundary_typed_at_it`,
//! `a_host_raise_is_not_mistaken_for_the_declared_payload`,
//! `a_reify_at_an_operations_own_type_parameter_catches` (its declining third row) and
//! `a_declined_raise_leaves_the_interpreter_usable` (whose `expect_err` stops erring).
//! A boundary declining a raise whose type is not known — asked about as a type not known,
//! which only a pattern at `?` admits since proposal 071 stage (e) — is
//! `wi_5cdn5_raise_carries_its_type_test::a_host_raise_carries_the_type_its_caller_threads`
//! (`atBox`) now: a `Clock` handler's throw, its source here, is refused since
//! WI-20261027-WGJFN.
//! Every other row is about a boundary catching its OWN payload, which both rules agree
//! on.

use anthill_core::eval::{EvalError, Interpreter, Value};

/// The whole fixture. One program, driven by many entry points, so the tests share a
/// single stdlib load per `interp_for` rather than each paying for its own dialect of
/// the same three declarations.
const PROGRAM: &str = r#"
namespace test.reify
  import anthill.prelude.Result
  import anthill.prelude.Result.{ok, err}
  import anthill.prelude.{Int64, String, Error, Result, List, Time}
  import anthill.prelude.Time.{Clock}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{KB, LoadFailed}
  import anthill.reflect.{TypeValue}

  sort Boom
    entity boom(why: String)
  end

  -- The raiser. Its row DECLARES its payload, which is what lets a typed `reify`
  -- accept it: a body that does not say what it raises cannot be reified into a
  -- typed `Result` soundly (027.4 §"A bare label").
  operation mayFail(n: Int64) -> Int64 effects {Error[Boom]} =
    if n < 0 then Error.raise(boom("negative")) else n + 1

  -- THE ACCEPTANCE. `caught` declares NO effects: the label is discharged by the
  -- boundary, not passed to the caller.
  operation caught() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(0 - 1))

  -- Control (c) of the ticket: a body that does not raise returns the `ok` arm.
  -- Its row still MENTIONS `Error[Boom]` — statically it may raise, dynamically it
  -- does not — which is what the boundary is asked to tell apart.
  operation returned() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(41))

  -- The recovered value destructured IN ANTHILL, which is a different claim from
  -- reading the entity from Rust: it says the boundary built a value whose SHAPE IS
  -- ITS IDENTITY, matching what the constructor syntax builds (WI-20260827-T2470).
  operation describe(r: Result[E = Boom, T = Int64]) -> String =
    match r
      case ok(_)  -> "ok"
      case err(e) -> match e
                       case boom(w) -> w

  operation caughtWhy() -> String = describe(caught())
  operation returnedTag() -> String = describe(returned())

  -- Control (a): the same call OUTSIDE a boundary still raises. Note it must
  -- DECLARE the effect — which is the load-time half of the same control.
  operation uncaught() -> Int64 effects {Error[Boom]} = mayFail(0 - 1)

  -- NESTING. `innerRecovers` holds a boundary of its own, so while the outer thunk
  -- runs there are two on the stack. The inner one must win.
  operation innerRecovers() -> Int64 =
    match Error.reify(lambda () -> mayFail(0 - 1))
      case ok(v)  -> v
      case err(_) -> 7

  operation nestedInnerWins() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(innerRecovers()))

  operation nestedOuterCatches() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(0 - 1 - innerRecovers()))

  -- THE MONAD LAYER, which is what separates this from a try/catch: the caught
  -- value is data, so it maps. All three witnesses of the `provides` are driven —
  -- `map`, `flatMap` and `pure` — because a witness no test calls keeps passing
  -- when its body regresses to resolving at nothing.
  --
  -- `pure` is spelled `resultPure[P = Boom](…)` and not through a receiver, for the
  -- reason the `provides` names it explicitly: `Monad.pure` is RESULT-DETERMINED —
  -- it has no `Result` argument to dispatch on — so there is nothing to dot-dispatch
  -- from. `P` is written because it reaches no argument either, and the expected
  -- type does not propagate into a lambda's body; `Option`'s `optionPure[A](a: A)`
  -- never provokes it only because `Option` has one parameter, not two.
  operation mappedOk() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(41)).map(lambda (x: Int64) -> x * 2)

  operation mappedErr() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(0 - 1)).map(lambda (x: Int64) -> x * 2)

  operation flatMappedOk() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(41)).flatMap(lambda (x: Int64) -> Result.resultPure[P = Boom](x * 2))

  operation flatMappedErr() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(0 - 1)).flatMap(lambda (x: Int64) -> Result.resultPure[P = Boom](x * 2))

  -- THE ISOMORPHISM. `Result.reflect` puts the value back into the effect channel;
  -- reifying that again must return the same `err`.
  operation reifiedReflect() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> Result.reflect(caught()))

  -- THE DRIVER 027.4 NAMES. `KB.loaded` loads candidate source into a discardable
  -- layer and raises `load_failed(diagnostics)`; a checker's whole job is to catch
  -- that and report them. It is the reason the effect is worth having, and it is
  -- catchable only because its row was retyped from bare `Error` to
  -- `Error[LoadFailed]` — a typed `reify` refuses a body that does not say what it
  -- raises.
  --
  -- THE DIAGNOSTICS ARE THE ANSWER, WHICH IS WHY THIS CARRIES THE PROSE. Each one is
  -- already located and already names the CHECK that ran and what it wanted — that is
  -- what a repair loop feeds back to a model. A checker that answered a COUNT would
  -- prove a list of the right length arrived and nothing about its content, and a
  -- model reading "1" learns nothing about what to fix.
  operation firstDiagnostic(ds: List[T = String]) -> String =
    match ds
      case nil()      -> "load failed with no diagnostics"
      case cons(d, _) -> d

  operation checkSource(src: String) -> String =
    match Error.reify(lambda () -> KB.loaded(cons(src, nil)))
      case ok(_)  -> "loaded"
      case err(e) -> match e
                       case load_failed(ds) -> firstDiagnostic(ds)

  operation goodSource() -> String = checkSource("namespace ok.one end")
  operation unparsableSource() -> String = checkSource("namespace broken.")
  operation illTypedSource() -> String =
    checkSource("namespace u.x  operation f(n: Int64) -> String = n  end")

  -- TWO LABELS, ONE CHANNEL. `twoWays` raises `Boom` on one branch and `Other` on the
  -- other, and its row says both. A `reify` discharges the ONE it is typed at, so the
  -- other stays in the caller's row — which the typer enforces (a caller omitting it is
  -- refused, measured) and which the RUNTIME must honour too.
  sort Other
    entity other(n: Int64)
  end

  operation twoWays(n: Int64) -> Int64 effects {Error[Boom], Error[Other]} =
    if n < 0 then Error.raise(boom("negative")) else Error.raise(other(n))

  operation innerAtBoom(n: Int64) -> Result[E = Boom, T = Int64] effects {Error[Other]} =
    Error.reify[T1 = Boom](lambda () -> twoWays(n))

  -- NESTED AT DIFFERENT PAYLOADS. The inner boundary takes `Boom`, the outer takes the
  -- `Other` the inner declined. This is anthill's answer to a multi-catch: the row
  -- names the labels, and one `reify` per label composes as `Result` layers.
  operation nestedAtTwoPayloads(n: Int64)
      -> Result[E = Other, T = Result[E = Boom, T = Int64]] =
    Error.reify(lambda () -> innerAtBoom(n))

  operation boomGoesToInner() -> Result[E = Other, T = Result[E = Boom, T = Int64]] =
    nestedAtTwoPayloads(0 - 1)
  operation otherGoesToOuter() -> Result[E = Other, T = Result[E = Boom, T = Int64]] =
    nestedAtTwoPayloads(7)

  -- A LONE boundary at `Boom` around the same body: the `Other` branch has nowhere to
  -- go, so it must ESCAPE this operation carrying its own payload — which is what the
  -- declared `effects {Error[Other]}` on `innerAtBoom` already promises.
  operation declinedEscapes() -> Result[E = Boom, T = Int64] effects {Error[Other]} =
    innerAtBoom(7)

  -- A HOST raise — `Error[MatchFailed]` from a guard-exhaustible match — inside a
  -- boundary typed at `Boom`. Pattern coverage is total, so this LOADS; every guard
  -- can still decline at run time.
  operation guardExhaustible(n: Int64) -> Int64 effects {Error[Boom]} =
    match n
      case k | k > 0 -> k

  operation hostRaiseInsideBoundary() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> guardExhaustible(0 - 5))

  -- NAME CAPTURE. A parameter merely NAMED `reify`, holding something callable.
  -- `dispatch_call_with_requirements_inner`'s local lookup matches by SHORT NAME,
  -- so before the fix this parameter captured the qualified `Error.reify(...)`
  -- below and `runIt` ran in the boundary's place.
  operation runIt(t: () -> Int64 @ {Error[Boom]}) -> Result[E = Boom, T = Int64] = ok(999)

  operation shadowed(reify: (() -> Int64 @ {Error[Boom]}) -> Result[E = Boom, T = Int64])
      -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> mayFail(0 - 1))

  operation shadowTest() -> Result[E = Boom, T = Int64] = shadowed(runIt)

  -- Unbounded non-tail recursion, for the depth-cap control. `Error[Boom]` is in the
  -- row only so a `reify` will accept it as a body.
  operation deep(n: Int64) -> Int64 effects {Error[Boom]} =
    if n < 0 then Error.raise(boom("negative")) else deep(n + 1) + 1

  operation deepInsideBoundary() -> Result[E = Boom, T = Int64] =
    Error.reify(lambda () -> deep(0))

  -- A GENERIC boundary. `catchIt` reifies at ITS OWN type parameter, so at the reify
  -- call site `T1` is the skolem `P` and only the CALL to `catchIt` says what `P` is.
  -- Its `requires TypeValue[T = P]` is filled there, and forwarded to the reify.
  operation catchIt[P](body: () -> Int64 @ {Error[P]}) -> Result[E = P, T = Int64]
      requires TypeValue[T = P] =
    Error.reify(body)

  operation viaGeneric() -> Result[E = Boom, T = Int64] =
    catchIt(lambda () -> mayFail(0 - 1))

  operation viaGenericOk() -> Result[E = Boom, T = Int64] =
    catchIt(lambda () -> mayFail(41))

  -- A GENERIC boundary that must DECLINE. `catchItEsc` discharges its OWN `P` and leaves
  -- `Error[Other]` in its caller's row, so an `Other` raised inside it has to travel past
  -- it. This is the row that needs `P`'s evidence: a boundary typed wider than `P` would
  -- swallow the `Other`.
  operation catchItEsc[P](body: () -> Int64 @ {Error[P], Error[Other]})
      -> Result[E = P, T = Int64] effects {Error[Other]}
      requires TypeValue[T = P] =
    Error.reify[T1 = P](body)

  operation genericDeclines() -> Result[E = Boom, T = Int64] effects {Error[Other]} =
    catchItEsc(lambda () -> twoWays(7))

  operation genericDeclineOuter() -> Result[E = Other, T = Result[E = Boom, T = Int64]] =
    Error.reify(lambda () -> genericDeclines())

  -- A RAISE OF A KNOWN TYPE AND A HANDLER'S THROW. `clockInnerAtBoom` is WRITTEN at `Boom`
  -- around a body that raises a `Boom` or reads the clock, and its row leaves `Clock` to its
  -- caller. `Time.now` declares no `Error`, so a `Clock` handler that THROWS is refused.
  operation boomOrClock(n: Int64) -> String effects {Error[Boom], Clock} =
    if n < 0 then Error.raise(boom("neg")) else Time.now()

  operation clockInnerAtBoom(n: Int64) -> Result[E = Boom, T = String] effects {Clock} =
    Error.reify[T1 = Boom](lambda () -> boomOrClock(n))

  -- The generic boundary reached through a RULE BODY: `catchIt`'s `requires TypeValue[T = P]`
  -- is filled at the rule's call, `P` being the payload of the thunk's row.
  -- `viaPlainRule` is the same call at a concrete payload.
  rule viaGenericRule(?r: anthill.prelude.Result[Boom, anthill.prelude.Int64]) :- catchIt(lambda () -> mayFail(0 - 1), ?r)
  rule viaPlainRule(?r: anthill.prelude.Result[Boom, anthill.prelude.Int64]) :- caught(?r)

  -- SUBSUMPTION AT THE BOUNDARY. `Narrow` refines `Wide`, and `Error`'s payload is
  -- declared `Covariant`, so a body raising `Error[Narrow]` conforms to a boundary
  -- WRITTEN at `Wide` and the typer DISCHARGES the label — `wideCatch` declares no
  -- effects and the fixture loads. A runtime decline would then let the raise escape an
  -- operation already typed effect-free. `Wide` has no constructors: a sort with
  -- constructors is closed, and a `requires` naming one is refused (proposal 074 stage 5,
  -- WI-20261113-DY84V), so the refined payload is a marker, as an error family's root is.
  sort Wide
  end
  -- A provider of `Wide`: a `requires` searches for one (077 S3b.6b++, one search).
  sort WideProvider
    provides Wide
  end
  sort Narrow
    requires Wide
    entity narrow(n: Int64)
  end

  operation raisesNarrow() -> Int64 effects {Error[Narrow]} =
    Error.raise(narrow(3))

  -- `[T1 = Wide]` is what makes the boundary WIDER than the raiser. Left to inference,
  -- `T1` comes from the body's row and the boundary is at `Narrow` — which is the
  -- control below.
  operation wideCatch() -> Result[E = Wide, T = Int64] =
    Error.reify[T1 = Wide](lambda () -> raisesNarrow())

  operation narrowCatch() -> Result[E = Wide, T = Int64] =
    Error.reify(lambda () -> raisesNarrow())
end
"#;

fn interp() -> Interpreter {
    crate::common::interp_for(PROGRAM)
}

#[track_caller]
fn short_name(interp: &Interpreter, v: &Value) -> String {
    let sym = crate::common::entity_functor(interp.kb(), v)
        .unwrap_or_else(|| panic!("expected an entity, got {v:?}"));
    let qn = interp.kb().qualified_name_of(sym);
    qn.rsplit('.').next().unwrap_or(&qn).to_string()
}

#[track_caller]
fn field(interp: &Interpreter, v: &Value, name: &str, rank: usize) -> Value {
    crate::common::entity_field(interp.kb(), v, name, rank)
}

#[track_caller]
fn int_of(interp: &Interpreter, v: &Value) -> i64 {
    crate::common::scalar_int(interp.kb(), v)
        .unwrap_or_else(|| panic!("expected an Int64 leaf, got {v:?}"))
}

#[track_caller]
fn str_of(interp: &Interpreter, v: &Value) -> String {
    crate::common::scalar_str(interp.kb(), v)
        .unwrap_or_else(|| panic!("expected a String leaf, got {v:?}"))
}

/// The recovered payload's `why` — asserted through the `err` arm, so a test that
/// reads it has proved the boundary put the RAISED value there and not, say, a
/// same-shaped default.
#[track_caller]
fn err_why(interp: &Interpreter, result: &Value) -> String {
    assert_eq!(short_name(interp, result), "err", "expected the err arm");
    let payload = field(interp, result, "error", 0);
    assert_eq!(short_name(interp, &payload), "boom");
    str_of(interp, &field(interp, &payload, "why", 0))
}

#[track_caller]
fn ok_value(interp: &Interpreter, result: &Value) -> i64 {
    assert_eq!(short_name(interp, result), "ok", "expected the ok arm");
    int_of(interp, &field(interp, result, "value", 0))
}

/// THE ACCEPTANCE. A raise inside the boundary is caught there and arrives as
/// `err(boom("negative"))` — the payload the raiser built, read back as a value.
#[test]
fn a_raise_inside_the_boundary_becomes_the_err_arm() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.caught", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a raise inside a reify boundary is caught, not propagated");
    assert_eq!(err_why(&interp, &r), "negative");
}

/// Control (c). The same operation, the same declared row, no raise at run time:
/// the boundary must deliver `ok(42)` rather than treat "may raise" as "did".
#[test]
fn a_body_that_does_not_raise_becomes_the_ok_arm() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.returned", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a body that does not raise returns normally");
    assert_eq!(ok_value(&interp, &r), 42);
}

/// The boundary-built value is destructured BY ANTHILL, which reading it from Rust
/// does not establish: `case err(e)` matching means the boundary produced the same
/// canonical entity shape `err(x)` written in source produces — the positional→named
/// desugar plus declared-field canonicalization (WI-20260827-T2470). Build it by hand
/// instead of through `finish_constructor` and this row is where it shows.
#[test]
fn anthill_destructures_the_recovered_result() {
    let mut interp = interp();
    let why = interp
        .call("test.reify.caughtWhy", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the err arm destructures in anthill");
    assert_eq!(str_of(&interp, &why), "negative");

    let tag = interp
        .call("test.reify.returnedTag", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the ok arm destructures in anthill");
    assert_eq!(str_of(&interp, &tag), "ok");
}

/// Control (a). Outside a boundary the very same call still raises, and the payload
/// still reaches the host — so the boundary is what catches, not some new default.
///
/// PASSES EITHER WAY under a back-out of the boundary — MEASURED. It is the row that
/// says the layer did not turn every raise into a value.
#[test]
fn an_unreified_raise_still_escapes() {
    let mut interp = interp();
    let err = interp
        .call("test.reify.uncaught", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect_err("a raise outside every boundary propagates");
    match err {
        EvalError::Raised { payload, .. } => {
            assert_eq!(short_name(&interp, &payload), "boom");
            assert_eq!(str_of(&interp, &field(&interp, &payload, "why", 0)), "negative");
        }
        other => panic!("expected EvalError::Raised, got {other:?}"),
    }
}

/// Nesting, and the direction that separates "innermost" from "any": with two
/// boundaries live, the inner one catches. `innerRecovers` answers 7, so the outer
/// thunk computes `mayFail(7) = 8` and the outer boundary sees a normal return.
///
/// If the outer boundary caught instead, this would be `err(boom("negative"))` —
/// which is exactly the second row's expectation, so the two together pin the choice
/// rather than one of them passing by luck.
#[test]
fn the_innermost_boundary_catches() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.nestedInnerWins", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the inner boundary catches, the outer returns normally");
    assert_eq!(ok_value(&interp, &r), 8);
}

/// The other direction: a boundary that has already answered does not linger. The
/// inner `reify` completes (returning 7), and the raise that happens AFTER it must
/// find the outer boundary — not a stale inner one, and not nothing at all.
#[test]
fn a_completed_boundary_does_not_catch_a_later_raise() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.nestedOuterCatches", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the outer boundary catches what the inner one no longer can");
    assert_eq!(err_why(&interp, &r), "negative");
}

/// THE MONAD LAYER. `reify` hands back a `Result`, so the caught computation is
/// ordinary data: `map` runs on the `ok` arm and short-circuits on `err`, preserving
/// the payload. That is the difference between a monad layer and a try/catch, and it
/// is `Result`'s `provides Monad[M = Result[E = E], …]` dispatching on a
/// boundary-built receiver.
#[test]
fn the_reified_result_is_a_monad() {
    let mut interp = interp();
    let ok = interp
        .call("test.reify.mappedOk", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("map over a reified ok");
    assert_eq!(ok_value(&interp, &ok), 84);

    let bad = interp
        .call("test.reify.mappedErr", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("map over a reified err short-circuits");
    assert_eq!(err_why(&interp, &bad), "negative");

    // `flatMap` and `pure` — the other two witnesses of the same `provides`. Driven
    // here and nowhere else in the tree: without these two rows, a regression that
    // left `resultFlatMap` / `resultPure` resolving at nothing would keep the suite
    // green, since `map` alone is what the boundary tests exercise.
    let chained = interp
        .call("test.reify.flatMappedOk", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("flatMap over a reified ok, through pure");
    assert_eq!(ok_value(&interp, &chained), 84);

    let short = interp
        .call("test.reify.flatMappedErr", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("flatMap over a reified err short-circuits");
    assert_eq!(err_why(&interp, &short), "negative");
}

/// THE ISOMORPHISM (047 §3). `Result.reflect` injects a `Result` back into the effect
/// channel — `err(e)` becomes `Error.raise(e)` — so reifying a reflect returns the
/// value it started from. Round-tripping is what makes `raise`/`reify` a pair rather
/// than a one-way catch.
#[test]
fn reify_of_reflect_returns_the_same_result() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.reifiedReflect", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("reflect raises inside the boundary and is caught again");
    assert_eq!(err_why(&interp, &r), "negative");
}

/// THE DRIVER, END TO END, AND THE REASON THE LAYER EXISTS: a scoped load's
/// diagnostics caught IN ANTHILL. `anthill.reflect.KB.loaded` raises
/// `load_failed(diagnostics)`; before this, the guardians example's `LoadChecker.check`
/// was host-bound Rust for exactly one irreducible reason — its
/// `Err(e) => load_failure_to_rejected(interp, e)` arm — and this is that arm, written
/// in anthill.
///
/// It is also what the `KB.loaded` RETYPE bought. With the row left as a bare `Error`,
/// this program does not load at all: measured, "the lambda argument declares `Error`,
/// which the closed row does not admit" — a typed `reify` refuses a body that does not
/// say what it raises. So this row fails under a back-out of the retype at LOAD time,
/// not at run time, which is the whole point of the retype.
#[test]
fn a_scoped_loads_diagnostics_are_caught_in_anthill() {
    let mut interp = interp();
    let good = interp
        .call("test.reify.goodSource", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a source that loads takes the ok arm");
    assert_eq!(
        str_of(&interp, &good),
        "loaded",
        "a candidate that loads must reach `ok`, not `err`"
    );

    // A PARSE failure: located, and it says WHICH candidate — a checker handed several
    // sources needs that to attribute the failure, and a model needs it to find the line.
    let unparsable = interp
        .call("test.reify.unparsableSource", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a source that does NOT parse is caught, not propagated");
    let unparsable = str_of(&interp, &unparsable);
    for want in ["source 0", "1:1", "syntax error", "namespace broken."] {
        assert!(
            unparsable.contains(want),
            "the caught diagnostic must carry `{want}`, got: {unparsable}"
        );
    }

    // A TYPE failure, which is the shape that makes the payload worth catching: it names
    // the CHECK that ran (`f.return (op-return)`) and both sides of what it wanted. That
    // is a repair instruction, not a verdict — and it is what a COUNT would have thrown
    // away.
    let ill_typed = interp
        .call("test.reify.illTypedSource", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a source that does not TYPE is caught the same way");
    let ill_typed = str_of(&interp, &ill_typed);
    for want in ["f.return", "op-return", "expected String", "got Int64"] {
        assert!(
            ill_typed.contains(want),
            "the caught diagnostic must carry `{want}`, got: {ill_typed}"
        );
    }
}

/// THE BOUNDARY CATCHES WHAT IT IS TYPED AT, AND ONLY THAT — the rule the row already
/// states statically. `innerAtBoom` is `-> Result[E = Boom, T = Int64] effects
/// {Error[Other]}`: the typer discharged `Error[Boom]` and left `Error[Other]` for the
/// caller, and REFUSES a caller that omits it (measured: "undeclared effect: Error[T =
/// Other]"). So an `Other` raised inside that boundary must travel past it.
///
/// MEASURED BEFORE THE NARROWING, and this is why it is not a theoretical concern: the
/// boundary caught on the error's CARRIER — "is this a raise" — so it swallowed the
/// `Other` into a `Result[E = Boom]`, and the caller's `case boom(w)` then died
/// `match_failed(scrutinee: other(n: 7))` — a match failure on a value that could never
/// legally be there. Now it escapes as `Raised { other(n: 7) }`, recoverable and with
/// its real payload.
#[test]
fn a_boundary_declines_a_payload_it_is_not_typed_at() {
    let mut interp = interp();
    let err = interp
        .call("test.reify.declinedEscapes", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect_err("a payload the boundary is not typed at must travel past it");
    match err {
        EvalError::Raised { payload, .. } => {
            assert_eq!(
                short_name(&interp, &payload),
                "other",
                "the escaping raise must carry its OWN payload, not a coerced one"
            );
            assert_eq!(int_of(&interp, &field(&interp, &payload, "n", 0)), 7);
        }
        other => panic!("expected the declined raise to propagate, got {other:?}"),
    }
}

/// THE TWO-WAY CASE, which is what "handle only ours" buys: two boundaries at different
/// payloads, and each raise reaches the one typed at it. Anthill needs no multi-catch
/// form for this — the effect ROW is the list of labels, and one `reify` per label
/// composes as nested `Result`s.
///
/// The two rows pin the choice between them rather than either passing by luck: swap
/// the rule back to "innermost wins" and BOTH answer through the inner boundary, so the
/// second row reads `ok(err(other(…)))` instead of `err(other(…))`.
#[test]
fn each_raise_reaches_the_boundary_typed_at_it() {
    let mut interp = interp();

    // `Boom` — the INNER boundary's payload. The outer sees a normal return.
    let inner = interp
        .call("test.reify.boomGoesToInner", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a Boom is caught by the inner boundary");
    assert_eq!(
        short_name(&interp, &inner),
        "ok",
        "the outer boundary saw no raise"
    );
    let nested = field(&interp, &inner, "value", 0);
    assert_eq!(err_why(&interp, &nested), "negative");

    // `Other` — declined by the inner, caught by the OUTER.
    let outer = interp
        .call("test.reify.otherGoesToOuter", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("an Other travels past the inner boundary to the outer");
    assert_eq!(
        short_name(&interp, &outer),
        "err",
        "the outer boundary is the one typed at Other"
    );
    let payload = field(&interp, &outer, "error", 0);
    assert_eq!(short_name(&interp, &payload), "other");
    assert_eq!(int_of(&interp, &field(&interp, &payload, "n", 0)), 7);
}

/// A HOST RAISE IS NOT MISTAKEN FOR THE DECLARED PAYLOAD. `raise_match_failed` puts an
/// `Error[MatchFailed]` on the same channel, and nothing puts that label in the row —
/// so under the old carrier-only rule a boundary typed at `Boom` swallowed it, and the
/// caller's destructuring then failed on it. Measured before the narrowing, the
/// observable was a `match_failed` nested inside another `match_failed`; now the
/// original escapes with its real scrutinee.
///
/// This is the same repair as the two rows above rather than a second mechanism, which
/// is the point: "only ours" answers both the two-label case and the host-raise case.
#[test]
fn a_host_raise_is_not_mistaken_for_the_declared_payload() {
    let mut interp = interp();
    let err = interp
        .call("test.reify.hostRaiseInsideBoundary", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect_err("a MatchFailed is not a Boom, so the boundary must decline it");
    match err {
        EvalError::Raised { payload, .. } => assert_eq!(
            short_name(&interp, &payload),
            "match_failed",
            "the escaping raise must still be the MatchFailed, undisturbed"
        ),
        other => panic!("expected the host raise to propagate, got {other:?}"),
    }
}

/// A LOCAL NAMED `reify` DOES NOT CAPTURE `Error.reify`. The local lookup in
/// `dispatch_call_with_requirements_inner` matches by SHORT NAME, so a parameter
/// called `reify` that holds something callable used to win — and this is worse than
/// the wrong answer WI-455 describes, because the DISCHARGE was granted on the
/// resolved signature: `shadowed` declares NO effects, and with the local winning the
/// raise escapes an operation the typer certified effect-free.
///
/// `runIt` answers `ok(999)` without ever calling its thunk, so the two outcomes are
/// distinguishable as VALUES rather than by whether the process survives. MEASURED,
/// with the hoisted test disabled so only `dispatch_resolved_operation`'s copy runs:
/// `assertion left == right failed: expected the err arm / left: "ok" / right: "err"`.
#[test]
fn a_local_named_reify_does_not_capture_the_boundary() {
    let mut interp = interp();
    let r = interp
        .call("test.reify.shadowTest", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the qualified Error.reify is not captured by a same-named local");
    assert_eq!(err_why(&interp, &r), "negative");
}

/// A boundary is a handler for the `Error` EFFECT, not a catch-all for interpreter
/// faults. `DepthExceeded` arises inside `stack.push` — on the very path the recovery
/// hook sits on — so it is the one that measures the `Raised`-only guard rather than
/// bypassing it. (`StepsExhausted` would not: `run()` returns it before the trampoline
/// reaches a step at all.)
///
/// MEASURED: this row FAILS under a back-out of the boundary like every other caller
/// of `reify` (`OperationBodyMissing`), so it does not separate the boundary from
/// nothing. It separates it from a WIDER boundary — it goes red the moment recovery
/// accepts anything but `EvalError::Raised`, which is a regression no other row here
/// would catch.
#[test]
fn a_non_raised_error_is_not_caught() {
    // The cap goes in at CONSTRUCTION, not through `config_mut()`. `with_config`
    // sizes the `ActivationStack` from `config.depth_cap` once and the stack keeps
    // its own copy, so a later `config_mut().depth_cap = Some(64)` changes the
    // config and nothing else — measured, this test then ran to the 1,000,000-frame
    // default and took over 60 seconds to assert the same thing.
    let mut interp = anthill_core::eval::Interpreter::with_config(
        crate::common::load_kb_with(PROGRAM),
        anthill_core::eval::EvalConfig {
            depth_cap: Some(64),
            ..Default::default()
        },
    );
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let err = interp
        .call("test.reify.deepInsideBoundary", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect_err("a depth overflow is not an Error effect and must not be caught");
    assert!(
        matches!(err, EvalError::DepthExceeded { .. }),
        "expected DepthExceeded to pass through the boundary, got {err:?}"
    );
}

/// The load-time control (b) of the ticket, and the one row here that needs no
/// runtime: the label is discharged BY THE SIGNATURE. `caught` declares no effects
/// and loads; the same body without the boundary is refused as an undeclared effect.
///
/// PASSES EITHER WAY under a back-out of the boundary — MEASURED. This is the TYPER's
/// half, which WI-329 delivered and 027.4's fix (a) unblocked. It is here so that a
/// future change which makes `reify` catch at run time while quietly ceasing to
/// DISCHARGE at load time cannot pass.
#[test]
fn a_row_without_error_is_still_refused() {
    let unreified = PROGRAM.replace(
        "operation uncaught() -> Int64 effects {Error[Boom]} = mayFail(0 - 1)",
        "operation uncaught() -> Int64 = mayFail(0 - 1)",
    );
    assert_ne!(unreified, PROGRAM, "the fixture line must still be there");
    match crate::common::try_load_kb_with(&unreified) {
        Ok(_) => panic!("an undeclared, unreified `Error[Boom]` must not load"),
        Err(errs) => {
            let joined = errs.join("\n");
            assert!(
                joined.contains("undeclared effect") && joined.contains("Error"),
                "expected an undeclared-effect refusal, got:\n{joined}"
            );
        }
    }
}

/// A GENERIC BOUNDARY IS TYPED AT WHAT ITS CALLER PASSED — the case the narrowing could
/// not answer until the type-argument channel was closed.
///
/// `catchIt[P]` reifies at its own parameter, so the typer resolves `T1` to `P` at that
/// call site: correct, and useless to the runtime on its own, because what `P` stands for
/// is decided by the CALLER. `collect_closed_type_args` grounds it from the frame
/// (`P = Boom`) before the dispatch, so the boundary installs at a payload sort like any
/// other.
///
/// THE THIRD ROW IS THE ONE THAT DRIVES IT, and the first two say why it is needed:
/// `viaGeneric` and `viaGenericOk` pass at any boundary that catches a `Boom`, a wider one
/// too. Only a boundary that must DECLINE separates the two: `catchItEsc` discharges `P`
/// and leaves `Error[Other]` for its caller, so at `P = Boom` the `Other` travels out to
/// `genericDeclineOuter`, and a wider inner boundary would swallow the `Other` into a
/// `Result[E = Boom]`, the outer seeing `ok`.
#[test]
fn a_reify_at_an_operations_own_type_parameter_catches() {
    let mut interp = interp();

    let caught = interp
        .call("test.reify.viaGeneric", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a boundary typed at the enclosing operation's `P` catches a `Boom`");
    assert_eq!(short_name(&interp, &caught), "err");
    assert_eq!(err_why(&interp, &caught), "negative");

    let fine = interp
        .call("test.reify.viaGenericOk", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the same generic boundary still delivers `ok` when nothing raises");
    assert_eq!(short_name(&interp, &fine), "ok");
    assert_eq!(int_of(&interp, &field(&interp, &fine, "value", 0)), 42);

    let outer = interp
        .call("test.reify.genericDeclineOuter", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the label the generic boundary does not discharge reaches the outer one");
    assert_eq!(
        short_name(&interp, &outer),
        "err",
        "a generic boundary at `Boom` must DECLINE an `Other` — `ok` here means it \
         swallowed the label its own row left to its caller"
    );
    let payload = field(&interp, &outer, "error", 0);
    assert_eq!(short_name(&interp, &payload), "other");
    assert_eq!(int_of(&interp, &field(&interp, &payload, "n", 0)), 7);
}

/// A DECLINED RAISE LEAVES THE INTERPRETER USABLE — the boundary frames it walked past
/// do not stay on the stack.
///
/// `run()` drains to empty on the success path, but an `Err` return abandons whatever
/// frames were live, and until the narrowing nothing could error with a SUSPENDED frame
/// installed: any boundary beneath a raise absorbed it. A declined raise is now an
/// ordinary outcome, so the leftovers became reachable — `deliver` answers `Done` only on
/// an empty stack, so the NEXT call popped past its own base into the stale frame.
///
/// MEASURED before `truncate_to`: this second call answered
/// `Internal("deliver: parent frame had no awaiting state")` on an interpreter that
/// answered `ok(42)` when it was fresh. Every other test here builds its own `interp()`,
/// which is exactly why none of them would notice; the real caller that would is
/// `anthill-todo`'s remint loop, one `&mut Interpreter` across many calls.
///
/// The FRESH-interpreter row is the control: it passes either way, and its only job is to
/// say the second call is well-formed independently of what preceded it.
#[test]
fn a_declined_raise_leaves_the_interpreter_usable() {
    let fresh = interp().call("test.reify.returned", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value);
    assert!(
        fresh.is_ok(),
        "control: the call is fine on a fresh interpreter"
    );

    let mut interp = interp();
    interp
        .call("test.reify.declinedEscapes", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect_err("the Other is declined and escapes");
    let again = interp
        .call("test.reify.returned", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the same interpreter must still answer after a raise walked past a boundary");
    assert_eq!(short_name(&interp, &again), "ok");
    assert_eq!(int_of(&interp, &field(&interp, &again, "value", 0)), 42);
}

/// THE GENERIC BOUNDARY THROUGH A RULE BODY. `catchIt`'s `requires TypeValue[T = P]` is
/// filled at the rule's call, `P` being the payload of the thunk's row, so the boundary is
/// typed at `Boom` there as in an operation body.
///
/// MEASURED when the boundary read `T1` off a per-frame type-argument channel, which the
/// bridge left empty: a type parameter is registered as a `SymbolKind::Sort`, so taking the
/// head at face value narrowed the boundary to `catchIt.P` — a symbol no value can carry —
/// and `viaGenericRule` answered **no solutions**, silently, while `viaPlainRule` (the same
/// shape at a concrete payload) answered normally. Both rows are here for that reason: the
/// plain one passes either way and is the control.
///
/// `definite_unary`, not a solution COUNT: a floundered answer is a suspension — "I could
/// not decide this" — and must never read as success. The value is asserted too, because a
/// count would stay green with `?r` bound to anything at all, including a value proving the
/// boundary did not catch.
#[test]
fn a_generic_boundary_answers_through_a_rule_body() {
    let mut interp = interp();
    for (goal, why) in [
        ("test.reify.viaGenericRule", "the generic boundary"),
        ("test.reify.viaPlainRule", "the concrete control"),
    ] {
        let answers = crate::common::definite_unary(interp.kb_mut(), goal);
        assert_eq!(
            answers.len(),
            1,
            "{why} ({goal}) must answer definitely through the bridge; \
             an empty answer set is the silent-decline failure this pins"
        );
        assert_eq!(short_name(&interp, &answers[0]), "err", "{why}: caught");
        assert_eq!(
            err_why(&interp, &answers[0]),
            "negative",
            "{why}: the payload"
        );
    }
}

/// A `Clock` HANDLER'S THROW IS REFUSED: `Time.now` declares no `Error`, so a caller is typed
/// as catching nothing from it (WI-20261027-WGJFN, user 2026-10-27: a handler may raise only
/// what the raise point admits). `clockInnerAtBoom` is written `Error.reify[T1 = Boom]` around
/// a body that raises `Boom` or reads the clock, and its row leaves only `Clock` to its caller.
/// Thrown as a raise of the unknown type, the handler's value left the `Boom` boundary and the
/// call. Now the run stops with a `HandlerError` naming the operation, the value and its type,
/// and no raise.
///
/// That a boundary does not steal a raise of the unknown type is driven by
/// `wi_5cdn5_raise_carries_its_type_test::a_host_raise_carries_the_type_its_caller_threads`,
/// through a host operation whose row says only `Error`.
///
/// BACK-OUT: a handler's throw for an operation that declares no `Error` raised at the unknown
/// type (`HostRaiseType::NoErrorLabel` read as `Unknown`), and the call is `Err(Raised)`. The
/// `Boom` row is the control: the boundary's OWN payload answers through it either way.
#[test]
fn a_clock_handler_s_throw_is_refused_where_now_declares_no_error() {
    use anthill_core::eval::effects::HandlerAction;
    let mut interp = interp();
    interp
        .register_effect_handler(
            "anthill.prelude.Time.Clock",
            Box::new(|interp, _op, _args| {
                let tick = Value::Str("tick".into());
                let type_value = interp.type_value_of(&tick)?;
                Ok(HandlerAction::Throw(tick, type_value))
            }),
        )
        .expect("register a throwing Clock handler");

    match interp.call("test.reify.clockInnerAtBoom", &anthill_core::eval::HostValue::all(&[Value::Int(7)])).map(|h| h.value) {
        Err(err @ EvalError::HandlerError {
            reason: anthill_core::eval::HandlerErrorReason::ThrowNotAdmitted {
                raise_point: anthill_core::eval::RaisePoint::Row { label: None },
                ..
            },
            ..
        }) => {
            let text = err.to_string();
            assert!(
                text.contains("anthill.prelude.Time.now")
                    && text.contains("\"tick\"")
                    && text.contains("row declares no `Error`"),
                "{text}"
            );
        }
        other => panic!("the Clock handler's throw is refused; got {other:?}"),
    }

    // The control: the boundary's OWN payload still answers through it.
    let own = interp
        .call("test.reify.clockInnerAtBoom", &anthill_core::eval::HostValue::all(&[Value::Int(-1)])).map(|h| h.value)
        .expect("a Boom is the boundary's own payload");
    assert_eq!(short_name(&interp, &own), "err");
    assert_eq!(err_why(&interp, &own), "neg");
}

/// A BOUNDARY OVER A THUNK THAT RAISES NOTHING IS AT `?`, the type not known, at the host's call
/// as in an operation body (077 S3b, one `TypeValue`; decided with the user 2026-12-18, "All
/// answer ?"): `returned`'s row raises nothing, so nothing says `T1`, and `Error.reify(returned)`
/// answers `ok` holding `returned`'s own value, `ok(value: 42)`. The row is closed, so the
/// boundary at `?` has nothing to catch; over a row with a tail `T1` is left free and the call is
/// refused, as before (`open_types_a_type_value_needs`). Until 077 S3b the call was refused where
/// it is typed, naming `T1`, "expected a type for 'T1', got unconstrained" (this row at
/// e3415920c).
///
/// NO EVIDENCE IS STILL REFUSED where the boundary would be installed (`ReifyPayloadUnread`), and
/// never read as "cannot narrow": a boundary that catches every payload takes a label the
/// thunk's row leaves to the caller. MEASURED with the wide catch: `tupOp(7)` over a thunk raising
/// `{Error[(a: Int64, b: String)], Error[Other]}` answered `err(other(n: 7))`, an `Other`
/// delivered as the tuple's `err`. No entry reaches that refusal untyped now: the host's untyped
/// entry, refused by the boundary itself, is gone (WI-20261113-S4D63).
///
/// A WRITTEN ROW WAS THE OTHER ROUTE while the boundary required `ErrorTag`, which took one:
/// a `provides ErrorTag[…]` carried no `TypeValue`, and the boundary refused to run on it.
/// `TypeValue` takes none, and `ErrorTag` is gone (WI-20261016-YM8HD,
/// `wi_ym8hd_reify_type_pattern_test`).
///
/// FAILS with `open_types_a_type_value_needs` binding nothing: the call is refused, as it was,
/// "expected a type for 'T1', got unconstrained" (MEASURED).
#[test]
fn a_boundary_over_a_thunk_that_raises_nothing_answers_at_the_type_not_known() {
    let mut interp = interp();
    let op = interp
        .kb()
        .try_resolve_symbol("test.reify.returned")
        .expect("`returned` is declared");
    let thunk = Value::OpRef {
        op,
        dict: None,
        named: None,
        spread_labels: None,
        op_reqs: None,
    };
    let v = interp
        .call("anthill.prelude.Error.reify", &anthill_core::eval::HostValue::all(&[thunk]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("a boundary over a row that raises nothing answers, got {e:?}"));
    assert_eq!(short_name(&interp, &v), "ok");
    let inner = field(&interp, &v, "value", 0);
    assert_eq!(short_name(&interp, &inner), "ok");
    assert_eq!(int_of(&interp, &field(&interp, &inner, "value", 0)), 42);
    assert_eq!(interp.activation_depth(), 0, "the call leaves no frame");
}

/// A WIDER BOUNDARY ADMITS A NARROWER RAISE, because the ROW already does.
/// `Error`'s payload is declared `Covariant`, so `raisesNarrow`'s `Error[Narrow]`
/// conforms to a `reify` typed at `Error[Wide]` and the typer DISCHARGES it —
/// `wideCatch` declares no effects and the fixture loads. Equality at the runtime
/// boundary would therefore be unsound rather than merely strict: the raise would
/// escape an operation the typer has already typed effect-free.
///
/// It is `type_admits` that answers, which climbs what a sort refines through `requires`: asked
/// of the `TypeValue` the boundary requires since 077 S3b, through `TypePattern.admits` before
/// (WI-20261016-YM8HD), `sort_sym_compatible` before that.
///
/// THE FIRST ROW IS THE ONLY ONE THAT DRIVES IT, and the second says why. `T1` is
/// INFERRED from the body's row unless written, so a plain `Error.reify(…)` around a body
/// declaring `Error[Narrow]` is typed at `Narrow` and plain equality answers —
/// `narrowCatch` passes with or without the refinement leg, as does every other row
/// in this file. Only the WRITTEN `Error.reify[T1 = Wide]` puts a wider boundary around a
/// narrower raiser, which is the same shape
/// `an_effect_labels_argument_subsumes_where_its_sort_declares_variance` loads at the
/// type level. Measured: with the refinement leg backed out of `sort_sym_compatible`'s
/// answer here, `wideCatch`
/// fails and `narrowCatch` still passes — over the data sort `Boom`, before
/// WI-20261113-DY84V moved the refinement to the constructor-less `Wide`; not measured again.
#[test]
fn a_boundary_catches_a_payload_whose_sort_refines_its_own() {
    let mut interp = interp();
    let caught = interp
        .call("test.reify.wideCatch", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a `Narrow` value is caught by a boundary typed at `Wide`, which it refines");
    assert_eq!(short_name(&interp, &caught), "err");
    let payload = field(&interp, &caught, "error", 0);
    assert_eq!(
        short_name(&interp, &payload),
        "narrow",
        "the caught payload is the raised value itself, not a coerced one"
    );
    assert_eq!(int_of(&interp, &field(&interp, &payload, "n", 0)), 3);

    // The control — same value, raised under its own label, so the boundary is at
    // `Narrow` and equality suffices.
    let same = interp
        .call("test.reify.narrowCatch", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("a boundary typed at `Narrow` catches a `Narrow` by equality alone");
    assert_eq!(short_name(&interp, &same), "err");
    assert_eq!(
        short_name(&interp, &field(&interp, &same, "error", 0)),
        "narrow"
    );
}
