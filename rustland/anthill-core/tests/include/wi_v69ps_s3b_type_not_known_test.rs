//! 077 S3b, one `TypeValue` — A TYPE A `TypeValue` IS NEEDED OF, WHICH NOTHING SAYS, IS `?`, THE
//! TYPE NOT KNOWN (decided with the user 2026-12-18, "All answer ?").
//!
//! `TypeValue.type_value[?]()`, a generic call at `[B = ?]` and with no bracket at all, a member
//! call that leaves its sort's parameter unsaid, and `Error.reify` over a thunk that raises
//! nothing, with `[T1 = ?]` written or not, answer alike: the type not known. Each was refused at
//! load at e3415920c. A type nothing says, where no `TypeValue` is needed, is refused as before
//! (WI-270). The rule is `open_types_a_type_value_needs` (`kb/typing/slots.rs`), run after the
//! call's own inference, in an operation body. It leaves two kinds of type free, each for a reason
//! a row drives:
//!
//! * a parameter of the callee's sort that the call's result holds: the call waits, and the
//!   context it is answered in says the type
//!   (`held_call_slot_said_test::a_type_value_an_arm_leaves_open_is_answered_at_the_join`);
//! * a boundary's pattern over a callback whose effect row has a tail: the row may raise any
//!   label, and a boundary at `?` would take what the row leaves to the caller
//!   ([`a_boundary_over_an_open_row_is_refused`]).
//!
//! A rule body is not its place: a type the clause does not say is refused at load there, as at
//! e3415920c ([`a_rule_body_says_its_types_itself`]).
//!
//! ── WHICH ROWS FAIL WHEN EACH PART IS BACKED OUT ──────────────────────────────────
//!
//! MEASURED with temporary switches, over this file and the 23 files around it (375 tests):
//!
//! * The rule binding nothing (4 fail): [`a_type_value_nothing_says_is_the_type_not_known`] (the
//!   six calls refused as at e3415920c), [`a_boundary_over_a_closed_row_catches_at_the_type_not_known`]
//!   (`g` refused), `wi_sqzpq_type_pattern_test::a_parameter_left_unbound_is_the_type_not_known`,
//!   and `wi_9wvt7_error_reify_test::a_boundary_over_a_thunk_that_raises_nothing_answers_at_the_type_not_known`.
//! * A parameter of the callee's sort that the result holds bound too (1 fails): the join row of
//!   `held_call_slot_said_test` ("expected Bx[T = ?], got Bx[T = Int64]").
//! * A boundary over an open row bound too (1 fails): [`a_boundary_over_an_open_row_is_refused`]
//!   (`g` loads, its boundary at `?`).
//! * The clause read by its named spelling alone, and every callback's row read for the open-row
//!   case, each fails its own row: [`a_generic_boundary_is_told_by_either_spelling_of_its_clause`],
//!   [`another_callbacks_open_row_leaves_the_boundary_at_the_type_not_known`] (MEASURED over this
//!   file alone; both were found by /code-review).
//! * The rule run in a rule body too (3 fail): [`a_rule_body_says_its_types_itself`] (both rules
//!   load), and `wi_9wvt7_reify_rule_body_test`'s `an_unfilled_pattern_slot_is_refused_where_it_is_written`
//!   and `a_generic_catcher_cited_from_a_rule_is_refused_at_load`.
//!
//! [`a_payload_caught_at_a_pattern_is_raised_again_at_the_type_it_was_caught_at`] passes under
//! each, by design: every `T1` it has is written.

use crate::common::{assert_refused_naming, interp_for, load_errors_of, run_int64, scalar_str, show_value};

const NOT_KNOWN: &str = r#"
namespace test.tnk
  import anthill.prelude.{Int64, Type, Error, Result}
  import anthill.prelude.Result.{ok, err}
  import anthill.reflect.{TypeValue}
  operation tvr[B]() -> Type requires TypeValue[B] = TypeValue.type_value[B]()
  -- Written `?`, at the spec's own call and at a generic one.
  operation direct() -> Type = TypeValue.type_value[?]()
  operation viaTvr() -> Type = tvr[B = ?]()
  -- Not written at all: a generic call, and a member call that leaves its sort's parameter
  -- unsaid.
  operation bareTvr() -> Type = tvr()
  sort Holder
    sort V = ?
    entity h(v: V)
    operation tv(n: Int64) -> Type requires TypeValue[T = V] = TypeValue.type_value[T = V]()
  end
  operation holderTv() -> Type = Holder.tv(0)
  -- The control: a type written is the type read.
  operation atInt() -> Type = tvr[B = Int64]()
  -- A boundary over a thunk that raises nothing, its `T1` written `?`, and not written.
  operation reifyOpen() -> Int64 =
    match Error.reify[T1 = ?](lambda () -> 7)
      case ok(n) -> n
      case err(_) -> 0 - 1
  operation reifyBare() -> Int64 =
    match Error.reify(lambda () -> 7)
      case ok(n) -> n
      case err(_) -> 0 - 1
end
"#;

/// A `TypeValue` NOTHING SAYS IS THE TYPE NOT KNOWN: each call of [`NOT_KNOWN`] answers `?`, shown
/// `!?`, and each boundary over a thunk that raises nothing answers the thunk's value, 7. The
/// control, `atInt`, answers the type it names, `Int64`.
///
/// At e3415920c each was refused at load: `direct` as "`requires TypeValue[…]` covering abstract
/// type parameter … missing `requires TypeValue[T = …]` on `test.tnk.direct`", `viaTvr` and
/// `bareTvr` as "expected a type for 'B', got unconstrained", `holderTv` as "element `T =
/// test.tnk.Holder.V` is unconstrained at this call site", the two boundaries as "expected a type
/// for 'T1', got unconstrained" (MEASURED, `docs/measurements/077-s3b/one-tv/whole-open.anthill`
/// and its twin). FAILS with the rule binding nothing: refused the same.
#[test]
fn a_type_value_nothing_says_is_the_type_not_known() {
    let mut interp = interp_for(NOT_KNOWN);
    for (entry, want) in [
        ("direct", "!?"),
        ("viaTvr", "!?"),
        ("bareTvr", "!?"),
        ("holderTv", "!?"),
        ("atInt", "Int64"),
    ] {
        let v = interp
            .call(&format!("test.tnk.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("`{entry}`: {e:?}"));
        assert_eq!(show_value(interp.kb(), &v), want, "`{entry}`");
    }
    for entry in ["reifyOpen", "reifyBare"] {
        assert_eq!(run_int64(NOT_KNOWN, &format!("test.tnk.{entry}")), Ok(7), "`{entry}`");
    }
}

/// A BOUNDARY OVER A CALLBACK WHOSE ROW HAS A TAIL IS REFUSED, `T1` said by nothing: the tail `R`
/// may hold any label, and a boundary at `?` would catch what `g`'s row leaves to its caller.
/// Refused at e3415920c as now, "expected a type for 'T1', got unconstrained", with `T1` written
/// `?` too (MEASURED). FAILS with the rule binding a boundary's pattern over an open row too: `g`
/// loads, its boundary at `?`, where e3415920c refused it.
#[test]
fn a_boundary_over_an_open_row_is_refused() {
    for (shape, reify) in [
        ("the callback", "Error.reify(f)"),
        ("the callback, `T1` written `?`", "Error.reify[T1 = ?](f)"),
        ("a thunk calling it", "Error.reify(lambda () -> f())"),
    ] {
        let program = format!(
            r#"
namespace test.tnk.open
  import anthill.prelude.{{Int64, Error, Result}}
  import anthill.prelude.Result.{{ok, err}}
  operation g[R](f: () -> Int64 @ {{R}}) -> Int64 effects {{R}} =
    match {reify}
      case ok(n) -> n
      case err(_) -> 0 - 1
end
"#
        );
        let errs = load_errors_of(&program);
        assert_eq!(errs.len(), 1, "{shape}: {errs:#?}");
        assert_refused_naming(
            &errs,
            &["anthill.prelude.Error.reify.type_arg", "expected a type for 'T1', got unconstrained"],
            shape,
        );
    }
}

const CLOSED: &str = r#"
namespace test.tnk.closed
  import anthill.prelude.{Int64, Error, Result}
  import anthill.prelude.Result.{ok, err}
  sort Other
    entity other(n: Int64)
  end
  -- `g` of the row above with its callback's row closed: nothing it raises.
  operation g(f: () -> Int64) -> Int64 =
    match Error.reify(f)
      case ok(n) -> n
      case err(_) -> 0 - 1
  operation viaG() -> Int64 = g(lambda () -> 7)
  -- `T1` written `?` over a thunk that raises an `Other`: the pattern `?` admits it.
  operation raisesOther() -> Int64 effects {Error[Other]} = Error.raise(other(1))
  operation closedExplicit() -> Int64 =
    match Error.reify[T1 = ?](lambda () -> raisesOther())
      case ok(n) -> n
      case err(_) -> 0 - 1
end
"#;

/// A BOUNDARY OVER A CLOSED ROW CATCHES AT THE TYPE NOT KNOWN. `g` of the row above with its
/// callback's row closed raises nothing, and its boundary is at `?`: `viaG` answers the callback's
/// 7. FAILS with the rule binding nothing: `g` is refused, "expected a type for 'T1', got
/// unconstrained", as at e3415920c.
///
/// `closedExplicit` writes `T1 = ?` over a thunk that raises an `Other`, and the pattern `?`
/// admits it: -1, the `err` arm. PASSES EITHER WAY BY DESIGN: it answered -1 at e3415920c
/// (MEASURED); its `T1` is written.
#[test]
fn a_boundary_over_a_closed_row_catches_at_the_type_not_known() {
    assert_eq!(run_int64(CLOSED, "test.tnk.closed.viaG"), Ok(7));
    assert_eq!(run_int64(CLOSED, "test.tnk.closed.closedExplicit"), Ok(-1));
}

/// A PAYLOAD CAUGHT AT A PATTERN IS RAISED AGAIN AT THE TYPE IT WAS CAUGHT AT. `again` catches a
/// `Boom[Reason = Int64]` at `Boom`, its reason left out, and raises it again: the raise carries
/// `Boom`, its reason the type not known. A boundary at `Boom[Reason = String]` does not admit it,
/// and the one at `Boom` around it does: "caught at Boom". A pattern's `?` admits every type
/// there; a carried type's `?` is admitted only by a pattern's.
///
/// PASSES EITHER WAY BY DESIGN: "caught at Boom" at e3415920c too (MEASURED,
/// `docs/measurements/077-s3b/one-tv/reraise.anthill`), every `T1` here written. The row pins
/// that `TypeValue`, now the pattern a boundary asks as well as the type a raise carries, kept the
/// two readings of `?` apart.
#[test]
fn a_payload_caught_at_a_pattern_is_raised_again_at_the_type_it_was_caught_at() {
    let mut interp = interp_for(
        r#"
namespace test.tnk.reraise
  import anthill.prelude.{Int64, String, Error, Result}
  import anthill.prelude.Result.{ok, err}
  sort Boom
    sort Reason = ?
    entity boom(reason: Reason)
  end
  operation raiseInt() -> Int64 effects {Error[Boom[Reason = Int64]]} = Error.raise(boom(5))
  operation again() -> Int64 effects {Error[Boom]} =
    match Error.reify[T1 = Boom](lambda () -> raiseInt())
      case ok(n) -> n
      case err(e) -> Error.raise(e)
  operation atString() -> String effects {Error[Boom]} =
    match Error.reify[T1 = Boom[Reason = String]](lambda () -> again())
      case ok(_) -> "ok"
      case err(_) -> "caught at String"
  operation outer() -> String =
    match Error.reify[T1 = Boom](lambda () -> atString())
      case ok(s) -> s
      case err(_) -> "caught at Boom"
end
"#,
    );
    let v = interp
        .call("test.tnk.reraise.outer", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("`outer`: {e:?}"));
    assert_eq!(scalar_str(interp.kb(), &v).as_deref(), Some("caught at Boom"));
}

/// A RULE BODY SAYS ITS TYPES ITSELF: the `?` rule is an operation body's. A clause's calls take
/// their dictionaries from the clause's values when it runs, and a type nothing in the clause says
/// has no value to take one from, so the rule-body gate refuses `?x <=> tvr()` and a boundary over
/// a thunk that raises nothing at load, as at e3415920c (WI-20260922-0DK3H): "nothing in the
/// clause determines which `anthill.reflect.TypeValue` instance it means".
///
/// FAILS with the rule run in a rule body too: both rules load. `viaTvr(?x)` then answered `!?`;
/// `pureThunk(?r)` was refused where a goal cites it, "nothing fixes its `E`": the clause's own
/// typing reads the `?` the call's typing minted as an unknown of the typing's own, and reads the
/// call at its declared result (`opened_for_the_clause`; a thunk raising the bare `Error` has that
/// at e3415920c too). And `raiseEither(?p, ?n)`, whose `P` a rule variable's value says, was bound
/// to `?`, unless the rule read the clause's variables (MEASURED).
#[test]
fn a_rule_body_says_its_types_itself() {
    let errs = load_errors_of(
        r#"
namespace test.tnk.rule
  import anthill.prelude.{Int64, Type, Error, Result}
  import anthill.reflect.{TypeValue}
  operation tvr[B]() -> Type requires TypeValue[B] = TypeValue.type_value[B]()
  operation pure(n: Int64) -> Int64 = n + 1
  rule viaTvr(?x) :- ?x <=> tvr()
  rule pureThunk(?r) :- ?r <=> Error.reify(lambda () -> pure(1))
end
"#,
    );
    assert_eq!(errs.len(), 2, "one refusal per rule: {errs:#?}");
    for (rule, callee) in [("viaTvr", "test.tnk.rule.tvr"), ("pureThunk", "anthill.prelude.Error.reify")] {
        let err = errs
            .iter()
            .find(|e| e.contains(&format!("cannot be supplied for call to `{callee}`")))
            .unwrap_or_else(|| panic!("`{rule}`: a refusal of the call of `{callee}`; got {errs:#?}"));
        assert!(
            err.contains("this is a RULE-body goal, and nothing in the clause determines which `anthill.reflect.TypeValue` instance it means"),
            "`{rule}`: {err}"
        );
    }
}

/// A GENERIC BOUNDARY IS TOLD BY ITS CLAUSE IN EITHER SPELLING: `requires TypeValue[T = P]` and
/// `requires TypeValue[P]` are one clause. `catchAt`'s call over a thunk raising `Boom[Reason =
/// Int64]` and `Boom[Reason = String]` catches at `Boom`, the least pattern of the two, and
/// answers the `err` arm, 9, in both.
///
/// FAILS with the clause read by its named spelling alone (`extract_type_param(…, "T")` in
/// `pattern_vars`, as the change first read it; found by /code-review): the positional one is no
/// boundary, and its call is refused, "expected callback effects admitted by parameter `f`"
/// (MEASURED). The named spelling PASSES EITHER WAY.
#[test]
fn a_generic_boundary_is_told_by_either_spelling_of_its_clause() {
    for clause in ["TypeValue[T = P]", "TypeValue[P]"] {
        let program = format!(
            r#"
namespace test.tnk.spell
  import anthill.prelude.{{Int64, String, Error, Result}}
  import anthill.prelude.Result.{{ok, err}}
  import anthill.reflect.{{TypeValue}}
  sort Boom
    sort Reason = ?
    entity boom(reason: Reason)
  end
  operation catchAt[P](f: () -> Int64 @ {{Error[P]}}) -> Result[E = P, T = Int64] requires {clause} =
    Error.reify(f)
  operation r1() -> Int64 effects {{Error[Boom[Reason = Int64]]}} = Error.raise(boom(5))
  operation r2() -> Int64 effects {{Error[Boom[Reason = String]]}} = Error.raise(boom("s"))
  operation both(n: Int64) -> Int64
      effects {{Error[Boom[Reason = Int64]], Error[Boom[Reason = String]]}} =
    if n < 0 then r1() else r2()
  operation use() -> Int64 =
    match catchAt(lambda () -> both(1))
      case ok(n) -> n
      case err(_) -> 9
end
"#
        );
        assert_eq!(run_int64(&program, "test.tnk.spell.use"), Ok(9), "`requires {clause}`");
    }
}

/// ANOTHER CALLBACK'S OPEN ROW IS NOT THE BOUNDARY'S. `catch2` reifies `f`, whose row holds only
/// the label it catches by, and calls `g`, whose row is open. Handed a thunk that raises nothing
/// as `f`, its `P` is said by nothing and is `?`: the boundary catches nothing, and `use`
/// answers 7 + 1. Refused at e3415920c, "expected a type for 'P', got unconstrained" (MEASURED).
///
/// FAILS with every callback's row read for the open-row case, as the change first read it
/// (found by /code-review): `P` is left free, and the call is refused (MEASURED).
#[test]
fn another_callbacks_open_row_leaves_the_boundary_at_the_type_not_known() {
    let program = r#"
namespace test.tnk.two
  import anthill.prelude.{Int64, Error, Result}
  import anthill.prelude.Result.{ok, err}
  import anthill.reflect.{TypeValue}
  operation catch2[P, R](f: () -> Int64 @ {Error[P]}, g: () -> Int64 @ {R}) -> Int64 effects {R}
      requires TypeValue[T = P] =
    match Error.reify(f)
      case ok(n) -> n + g()
      case err(_) -> 0 - 1
  operation g2[R](g: () -> Int64 @ {R}) -> Int64 effects {R} = catch2(lambda () -> 7, g)
  operation use() -> Int64 = g2(lambda () -> 1)
end
"#;
    assert_eq!(run_int64(program, "test.tnk.two.use"), Ok(8));
}
