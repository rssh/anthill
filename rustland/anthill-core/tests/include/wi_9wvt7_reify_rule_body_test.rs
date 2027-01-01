//! WI-20260908-9WVT7 / proposal 027.4 — `Error.reify` called from a RULE BODY.
//!
//! `rule direct(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> mayFail(0 - 1), ?r)` answered no solutions,
//! silently, while the same call in an operation body caught. Proposal 068 says a rule-body
//! application is evaluated by the evaluator that runs operation bodies, with the same
//! dispatch; two places did not:
//!
//!   (a) THE RESOLVER DID NOT READ THE GOAL AS A CALL. Its functional-relation view
//!       (`f(a₁…aₙ, ?r)` read as `unify(?r, f(a₁…aₙ))`) admits an operation the bridge can
//!       run — a body or a host mapping — and a parametric effect row only for a bodied
//!       one; `Error.reify` has neither, so the goal went to candidate selection and found
//!       no clause. What the bridge runs for it is the thunk it is handed, as it runs a
//!       body, so `KnowledgeBase::bridge_runs_anthill_code` answers yes for it, and its row
//!       `{Rho}` is read as a body's. (The value-slot reduction needed nothing: its
//!       body-less arm already hands a clause-less `Error.reify` to the bridge.)
//!   (b) THE BRIDGE'S HOST ENTRY HAD NO BOUNDARY. A rule-body call reaches the evaluator
//!       through `invoke_op_with_requirements`, not through the two in-body dispatch faces
//!       that install `Error.reify`'s boundary, so it found no body
//!       (`OperationBodyMissing`). It now installs the boundary as they do: the one frame
//!       the run owns is the boundary, the thunk runs above it, and the boundary's
//!       `ok` / `err` is the run's value. The payload's `TypeValue` evidence is the one the
//!       typer stamped on the call (`ErrorTag` until WI-20261016-YM8HD, then `TypePattern`
//!       until 077 S3b made the one spec `TypeValue`). Entering the
//!       thunk is the run's FIRST STEP (`run_from`),
//!       read by the loop as every step is: an error there leaves the run truncated to its
//!       floor, and a raise there would meet the boundary as any later raise does — though
//!       nothing reaches that with a payload the boundary can read: a source program reads a
//!       bare nullary name as its call and lifts no host-implemented operation to a value,
//!       and the host's `Interpreter::call` cannot pin the payload from an operation
//!       reference, which is the refusal `an_unpinned_host_entry_is_refused_and_leaves_no_frame`
//!       drives.
//!   (c) A RAISE OUT OF THE BOUNDARY IS A FAULT, NAMING IT. A payload the boundary declined
//!       is reported as a fault of the goal whatever it is — a `load_failed` too, which
//!       elsewhere means "no answer yet" — and the message names the boundary's reason
//!       instead of advising a `reify` around the call that is one.
//!   (d) A PATTERN SLOT A RULE BODY CANNOT FILL IS REFUSED (user, 2026-10-15). With no
//!       evidence the boundary has no pattern to catch by and refuses to run — it caught
//!       every payload, including the `Error[Other]` its thunk's row leaves to the caller,
//!       until the second review of this ticket — and a rule-body call's slot is no
//!       condition its clause can be handed (until 060's S7, WI-20260911-5G28A). The typer
//!       refuses the call at load (`build_op_scoped_dicts`) when the call builds no
//!       evidence — a payload type that is a rule variable's or none, a tuple. (A collection
//!       whose element is open is a pattern open there since proposal 071 stage (e); its
//!       raise is refused first.) Since WI-20261016-YM8HD the slot is a spec's with a member
//!       (`TypePattern`'s, `TypeValue`'s since 077 S3b), so the refusal is the rule-body gate's for every such spec (a
//!       tuple getting the structural former's account, as in an operation body); until
//!       then it was `ErrorTag`'s, a marker spec, refused by a gate keyed on its name. A
//!       generic operation that reifies at its own `P` and is cited from a rule whose
//!       arguments do not pin `P` reaches the boundary with no evidence, and the boundary
//!       refuses to run.
//!
//! WHAT FAILS UNDER WHICH BACK-OUT — MEASURED, each switched off alone in one build:
//!
//!   * (a) backed out → `a_rule_body_reify_catches_the_raise`,
//!     `a_rule_body_reify_waits_for_its_argument`, `a_payload_the_boundary_declines_is_a_fault`
//!     and `the_advised_repairs_answer` (no solutions, no fault); outside this file, the rows
//!     that reach a scoped load through a rule-body reify (`wi_9wvt7_bridged_scoped_kb_test`).
//!   * (b) backed out → the first three, `the_advised_repairs_answer` and
//!     `an_unpinned_host_entry_is_refused_and_leaves_no_frame`: the bridge is asked and answers
//!     no body; outside this file, the scoped-KB row that loads through a rule-body reify and
//!     `wi_9wvt7_error_reify_test::evidence_that_names_no_payload_sort_is_refused` (since 077 S3b
//!     `a_boundary_over_a_thunk_that_raises_nothing_answers_at_the_type_not_known`, which no longer
//!     reaches the bridge's refusal; not measured again).
//!   * (b)'s first step backed out — an error from entering the thunk returned past the run,
//!     as the host entry first did → `an_unpinned_host_entry_is_refused_and_leaves_no_frame`
//!     (the boundary's frame is left on the stack).
//!   * (c) is reached by no source program since proposal 071 stage (e): a rule-body
//!     boundary over labels of two sorts is refused (`a_rule_body_boundary_over_two_sorts_is_refused`),
//!     and its term writes no bracket to decline one (WI-20261024-TC54R).
//!   * (d)'s load refusal backed out (measured on the `ErrorTag` gate, before
//!     WI-20261016-YM8HD) → `an_unfilled_pattern_slot_is_refused_where_it_is_written`: its
//!     programs load clean, and `either(7, 7, ?r)` is undecided at every query, the boundary
//!     refusing to run with no evidence.
//!   * the boundary's refusal of no evidence backed out (the boundary installed, catching
//!     nothing) → `an_unpinned_host_entry_is_refused_and_leaves_no_frame`. A rule body no
//!     longer reaches the boundary with no evidence: since proposal 071 stage (d) the raise in
//!     its thunk requires the payload's `TypeValue`, and where the clause leaves that open the
//!     call is refused at load (`a_generic_catcher_cited_from_a_rule_is_refused_at_load`: at
//!     the catcher, the raise's `TypeValue` being its clause's condition), where until then
//!     `useA` reached the boundary and raised past it under this back-out. Until
//!     WI-20261016-YM8HD the bridge kept the slot as an absence marker for both, read by a
//!     gate keyed on `ErrorTag`; that refusal named the unpinned slot, and this one names
//!     the two routes that hand none.
//!
//! The rows that reached an effectful thunk through a rule-body reify (`printing`, and the
//! clock routes of `wi_9wvt7_clock_handler_test`) are refused at load since WI-20261013-R1W5A,
//! and were taken off the lists above by that, not by running the back-outs again: no reify of
//! an effectful thunk is left for (a), (b) or an unhandled effect scheduled again to reach. The
//! last is measured on the clock file's run-time rows.
//!
//! The operation-body twin of `direct` — the same reify in an operation the rule calls — is
//! `viaPlainRule` in `wi_9wvt7_error_reify_test::a_generic_boundary_answers_through_a_rule_body`.

use anthill_core::eval::Value;
use anthill_core::kb::resolve::ResolveConfig;

const PROGRAM: &str = r#"
namespace test.rrb
  import anthill.prelude.{Int64, String, Error, Result, ConsoleOutput, List}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Console.{console, println}
  import anthill.reflect.{KB, LoadFailed}

  sort Boom
    entity boom(why: String)
  end

  sort Other
    entity other(n: Int64)
  end

  operation mayFail(n: Int64) -> Int64 effects {Error[Boom]} =
    if n < 0 then Error.raise(boom("negative")) else n + 1

  operation twoWays(n: Int64) -> Int64 effects {Error[Boom], Error[Other]} =
    if n < 0 then Error.raise(boom("negative")) else Error.raise(other(n))

  operation printThenBoom() -> Int64 effects {ConsoleOutput, Error[Boom]} =
    let _ = println(console(), "a side effect")
    Error.raise(boom("printed"))

  -- Raises `Boom` below zero, else loads a source that does not parse.
  operation loadOrBoom(n: Int64) -> Int64 effects {Error[Boom], Error[LoadFailed]} =
    if n < 0 then Error.raise(boom("negative"))
    else
      let _ = KB.loaded(cons("namespace zz.bad fact Nope(", nil()))
      1

  rule direct(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> mayFail(0 - 1), ?r)
  rule okArm(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> mayFail(41), ?r)

  -- The thunk captures a variable the caller binds.
  rule later(?x: Int64, ?r: Result[Boom, Int64]) :- Error.reify(lambda () -> mayFail(?x), ?r)
  rule laterNeg(?r: Result[Boom, Int64]) :- later(0 - 1, ?r)
  rule laterPos(?r: Result[Boom, Int64]) :- later(5, ?r)
end
"#;

/// A host function that would RAISE AS IT IS ENTERED, for the row below: `boomNow` is
/// host-implemented and nullary, so applying a reference to it raises before any anthill
/// frame of the thunk exists. Its own load, since the mapping needs the function
/// registered before the load.
const HOST_PROGRAM: &str = r#"
namespace test.rrb
  import anthill.prelude.{Int64, String, Error, Result}

  sort Boom
    entity boom(why: String)
  end

  operation raiseNow() -> Int64 effects {Error[Boom]} = Error.raise(boom("on entry"))
  operation fortyTwo() -> Int64 = 42

  sort Host
    import anthill.prelude.{Int64, Error}
    import anthill.reflect.{TypeValue}
    import test.rrb.{Boom}
    entity host
    -- A host operation that raises requires the `TypeValue` of what it raises (proposal
    -- 071 §1.3), threaded by its caller as every requirement is.
    operation boomNow() -> Int64 effects {Error[Boom]} requires TypeValue[T = Boom] @[host_implemented]
  end

  provides Host language rust
    artifact "nowhere.rs"
    operation_map {
      boomNow: "rrb_boom_now"
    }
  end
end
"#;

/// The `why` of the `boom` an `err` arm carries.
#[track_caller]
fn caught_boom(kb: &anthill_core::kb::KnowledgeBase, result: &Value) -> String {
    let payload = crate::common::result_err_payload(kb, result);
    assert_eq!(crate::common::constructor_qn(kb, &payload), "test.rrb.Boom.boom");
    let why = crate::common::entity_field(kb, &payload, "why", 0);
    crate::common::scalar_str(kb, &why).expect("`why` is a String")
}

/// The fault messages `qn(?r)` records, with no definite answer beside them.
#[track_caller]
fn faults(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str) -> Vec<String> {
    let goal = crate::common::query_pattern_term(kb, &format!("{qn}(?r)"));
    let (sols, stats) = kb.resolve_typed_with_stats(&goal, &ResolveConfig::default());
    assert!(
        sols.iter().all(|s| !s.is_definite()),
        "{qn}: no definite answer for a raise that escaped"
    );
    stats.errors.iter().map(|e| e.message.clone()).collect()
}

/// THE ACCEPTANCE. A rule body's `Error.reify` catches the raise and answers the `err` arm;
/// a thunk that returns answers the `ok` arm.
#[test]
fn a_rule_body_reify_catches_the_raise() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let r = crate::common::one_definite(&mut kb, "test.rrb.direct");
    assert_eq!(caught_boom(&kb, &r), "negative");
    let r = crate::common::one_definite(&mut kb, "test.rrb.okArm");
    assert_eq!(crate::common::result_ok_int(&kb, &r), 42);
}

/// The thunk's captured variable is bound by the calling goal: the call runs once it is.
#[test]
fn a_rule_body_reify_waits_for_its_argument() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let r = crate::common::one_definite(&mut kb, "test.rrb.laterNeg");
    assert_eq!(caught_boom(&kb, &r), "negative");
    let r = crate::common::one_definite(&mut kb, "test.rrb.laterPos");
    assert_eq!(crate::common::result_ok_int(&kb, &r), 6);
}

/// A RULE-BODY BOUNDARY OVER LABELS OF TWO SORTS IS REFUSED (proposal 071 §7 Q1, decided with
/// the user 2026-10-27): no one pattern heads `Boom` and `Other`, nor `Boom` and `LoadFailed`,
/// and a rule's own term writes no bracket to say which it catches (WI-20261024-TC54R), so the
/// refusal says to write the boundary in an operation the rule calls. Until then `T1` was the
/// first label that paired, and the other was a fault of the goal naming the boundary's reason
/// — (c) above, which a rule-body boundary reaches again once its term writes the bracket.
///
/// THE ADVISED REPAIR ANSWERS: the boundary at `Boom` in an operation the rule calls catches
/// `boom("negative")`, and the `Other` past it is a fault of the goal.
///
/// FAILS with the boundary's pattern read off one label (`fix_boundary_patterns` backed out):
/// both clauses load, `T1` the first label.
#[test]
fn a_rule_body_boundary_over_two_sorts_is_refused() {
    for clause in [
        "rule declined(?r) :- Error.reify(lambda () -> twoWays(7), ?r)",
        "rule declinedLoad(?r) :- Error.reify(lambda () -> loadOrBoom(1), ?r)",
    ] {
        let src = crate::common::replace_in_fixture(PROGRAM, "\nend\n", &format!("\n  {clause}\nend\n"));
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&src),
            &["which no one sort heads", "in an operation the rule calls"],
            clause,
        );
    }
    let src = crate::common::replace_in_fixture(
        PROGRAM,
        "\nend\n",
        "\n  operation atBoom(n: Int64) -> Result[E = Boom, T = Int64] effects {Error[Other]} =
    Error.reify[T1 = Boom](lambda () -> twoWays(n))
  rule viaOperation(?n: Int64, ?r: Result[Boom, Int64]) :- atBoom(?n, ?r)
  rule viaOperationNeg(?r: Result[Boom, Int64]) :- viaOperation(0 - 1, ?r)
  rule viaOperationPos(?r: Result[Boom, Int64]) :- viaOperation(7, ?r)
end\n",
    );
    let mut kb = crate::common::load_kb_with(&src);
    let r = crate::common::one_definite(&mut kb, "test.rrb.viaOperationNeg");
    assert_eq!(caught_boom(&kb, &r), "negative");
    let errors = faults(&mut kb, "test.rrb.viaOperationPos");
    assert!(
        errors.iter().any(|e| e.contains("raised other(n: 7)")),
        "the `Other` past the operation's boundary is a fault of the goal: {errors:?}"
    );
}

/// A thunk with another effect (`ConsoleOutput`) is refused at load, naming the effect
/// (WI-20261013-R1W5A): the reify's row is its thunk's past the caught `Error`, and a rule
/// body performs no effect. Before, the goal was undecided at run time, the print not
/// performed; before (a), refuted.
///
/// No run-time twin: a thunk reaches a rule body's `Error.reify` at run time only as a closure
/// value, one a clause reads the type of where it is made, and a closure handed to another
/// relation through its head answers nothing (reported to the user, 2026-10-23).
#[test]
fn an_effectful_thunk_is_refused_at_load() {
    for clause in [
        "rule printing(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> printThenBoom(), ?r)",
        "rule printingWritten(?r: Result[T = Int64, E = Boom]) :- Error.reify(lambda () -> printThenBoom(), ?r)",
    ] {
        let src = crate::common::replace_in_fixture(PROGRAM, "\nend\n", &format!("\n  {clause}\nend\n"));
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&src),
            &["Error.reify", "performs `ConsoleOutput`, and a rule body performs no effect"],
            clause,
        );
    }
}

/// A HOST CALL whose pattern slot its arguments do not pin is refused where the boundary
/// takes its pattern, before the thunk is entered: an operation reference carries no type
/// the bridge's pinning reads (it views as the runtime sort `OpRef`, not as its arrow), so
/// no slot is derived, as at a rule body's generic catcher below. The refusal leaves no
/// frame behind — entering is the run's first step, read by the loop, so the run truncates
/// to its floor — and the interpreter answers its next call.
///
/// WI-20261113-S4D63 (proposal 074 §1.4): a host call is typed as the same call in a body, so
/// it is refused before any frame is pushed: the thunk, a reference to a host-implemented
/// operation handed over bare, has no type a bare reference to it gives (no anthill body to
/// lift). Handed over at its arrow it would fix `T1`, as `Error.reify(raiseNow)` does in a body.
/// FAILS, MEASURED, with the check that the reference's type is an arrow removed: the bare
/// reference reads as a call of `boomNow`, at `Int64`, and the call is refused naming `Rho`.
#[test]
fn an_unpinned_host_entry_is_refused_and_leaves_no_frame() {
    let kb = crate::common::try_load_kb_prepared(HOST_PROGRAM, |kb| {
        kb.register_host_fn("rrb_boom_now", 0, |interp, _| {
            interp.call("test.rrb.raiseNow", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        })
        .expect("register rrb_boom_now");
    })
    .unwrap_or_else(|errs| panic!("the fixture must load: {errs:#?}"));
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let op = interp
        .kb()
        .try_resolve_symbol("test.rrb.Host.boomNow")
        .expect("`boomNow` is declared");
    let thunk = Value::OpRef {
        op,
        dict: None,
        named: None,
        spread_labels: None,
        op_reqs: None,
    };
    match interp.call("anthill.prelude.Error.reify", &anthill_core::eval::HostValue::all(&[thunk])).map(|h| h.value) {
        Err(e @ anthill_core::eval::EvalError::HostCallRefused { .. }) => {
            assert!(e.to_string().contains("boomNow") && e.to_string().contains("HostValue::typed"), "{e}")
        }
        other => panic!("the bare thunk is refused at the boundary, got {other:?}"),
    }
    assert_eq!(interp.activation_depth(), 0, "the refused entry leaves no frame");
    let v = interp
        .call("test.rrb.fortyTwo", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the interpreter answers its next call");
    assert_eq!(crate::common::scalar_int(interp.kb(), &v), Some(42));
}

/// The shapes whose pattern slot the call builds no evidence for, each its own load so one
/// refusal cannot stand for another.
const UNFILLED_PATTERN_PROGRAMS: [(&str, &str); 5] = [
    (
        "a rule variable's type beside a second label",
        r#"
namespace test.rrbo
  import anthill.reflect.{TypeValue}
  import anthill.prelude.{Int64, String, Error, Result}
  sort Other
    entity other(n: Int64)
  end
  operation raiseEither[P](p: P, n: Int64) -> Int64 effects {Error[P], Error[Other]}
      requires TypeValue[T = P] =
    if n < 0 then Error.raise(p) else Error.raise(other(n))
  rule either(?p, ?n, ?r) :- Error.reify(lambda () -> raiseEither(?p, ?n), ?r)
end
"#,
    ),
    (
        "a rule variable's type alone",
        r#"
namespace test.rrbo
  import anthill.prelude.{Error, Result}
  rule onlyP(?p, ?r) :- Error.reify(lambda () -> Error.raise(?p), ?r)
end
"#,
    ),
    (
        "a collection whose element is open",
        r#"
namespace test.rrbo
  import anthill.reflect.{TypeValue}
  import anthill.prelude.{Int64, String, Error, Result, List}
  import anthill.prelude.List.{nil}
  sort Other
    entity other(n: Int64)
  end
  operation raiseEither[P](p: P, n: Int64) -> Int64 effects {Error[P], Error[Other]}
      requires TypeValue[T = P] =
    if n < 0 then Error.raise(p) else Error.raise(other(n))
  rule eitherNil(?n, ?r) :- Error.reify(lambda () -> raiseEither(nil(), ?n), ?r)
end
"#,
    ),
    (
        "an arrow over a type with no instance",
        r#"
namespace test.rrbo
  import anthill.prelude.{Int64, String, Error, Result}
  sort Src
    sort V = ?
    entity src(v: V)
  end
  -- DECLARES the arrow label and raises nothing: a raise at this arrow is refused at the raise.
  -- An arrow's `TypeValue` is its parts' (077 S3b step 6b), and `s.V`, the slot `Src`'s type
  -- leaves unwritten, has none.
  operation raiseArrow(s: Src, n: Int64) -> Int64 effects {Error[(s.V) -> Int64]} = n
  rule arrowWide(?s, ?r) :- Error.reify(lambda () -> raiseArrow(?s, 7), ?r)
end
"#,
    ),
    (
        "a thunk that raises no `Error` label",
        r#"
namespace test.rrbo
  import anthill.prelude.{Int64, Error, Result}
  operation pure(n: Int64) -> Int64 = n + 1
  rule pureThunk(?r) :- Error.reify(lambda () -> pure(1), ?r)
end
"#,
    ),
];

/// A rule-body call whose pattern slot it builds no evidence for is refused where it is
/// written. Where the thunk's raise requires a `TypeValue` that is no condition of the clause,
/// the raise is refused first (proposal 071 stage (d)): `Error.raise` itself at a rule
/// variable's type, and a collection whose element is open, which no row answers. Where an
/// operation the thunk calls raises at a rule variable's type beside a second label, that
/// operation's `TypeValue` is its clause's condition, read off the value as the thunk runs, and
/// the refusal is the boundary's: no one pattern admits `Error[T = ?P]` and `Error[T = Other]`;
/// FAILS with the typer leaving a call to the clause only outside a form
/// (`clause_supplies_requirements`): the raise is refused first, naming its `TypeValue`. An arrow
/// over a type with no `TypeValue` is refused at the boundary, which has no pattern at it, naming
/// that type (an arrow whose parts have one is caught since 077 S3b step 6b,
/// [`a_rule_body_boundary_at_an_arrow_catches_it`]; a tuple's since WI-20261116-HWD8A). The type is
/// `s.V`, the slot a parameter's type leaves unwritten: it was `Term` until 077 S3b gave every
/// sort a `TypeValue`, an opaque one included. Where the thunk raises nothing — no `Error` label —
/// nothing in the clause says `T1`, and the call is the rule-body gate's, as at e3415920c: in an
/// operation body the pattern is `?`, the type not known (077 S3b, one `TypeValue`), and a rule
/// body's types are the clause's to say
/// (`wi_v69ps_s3b_type_not_known_test::a_rule_body_says_its_types_itself`). A spec as the
/// payload is no longer refused: it has a `TypeValue`, made from its type, since 077 S3b (the
/// step after 6b++), and [`a_spec_as_the_payload_is_caught_in_a_rule_body`] drives it. The boundary catches by that evidence, and with none it refuses to run, so the
/// call can never answer: with (d)'s load refusal backed out the programs load and
/// `either(7, 7, ?r)` is undecided at every query. Before the boundary refused to run with
/// no evidence it caught every payload, and `either(7, 7, ?r)` answered `err(other(n: 7))`,
/// the `Other` the thunk's row leaves to the caller.
///
/// THE ACCOUNT IS THE RULE-BODY GATE'S, the one any spec with a member gets, where the call
/// leaves an element open (WI-20261016-YM8HD). "Pin the element at this call" is not a
/// bracket — a rule-body goal reads none — but a payload whose type the clause knows, which
/// `the_advised_repairs_answer` drives. Where the call pins every element it is the account
/// an operation body gives: an arrow, the part that has no instance. A collection whose element is open raises at `List`,
/// its element unwritten (proposal 074 stage 8, H5), and the boundary's refusal is the two-label
/// one. FAILS
/// with the rule-body gate's two pinned arms backed out: those three shapes are told "this
/// call pins no element". FAILS under 077 S3b step 6b's back-out `p` (the part finder reading only
/// a former): the arrow over `Term` loaded (measured before 077 S3b; not measured again over
/// `s.V`). FAILS with `open_types_a_type_value_needs` run in a rule body too (077 S3b, one
/// `TypeValue`): the first shape is told "expected a requirement of `TypeValue` the clause
/// declares", its `P` bound to `?` (MEASURED); the thunk that raises nothing loads
/// (`wi_v69ps_s3b_type_not_known_test::a_rule_body_says_its_types_itself`).
#[test]
fn an_unfilled_pattern_slot_is_refused_where_it_is_written() {
    for (shape, src) in UNFILLED_PATTERN_PROGRAMS {
        let errs = crate::common::load_errors_of(src);
        assert!(!errs.is_empty(), "{shape}: refused, got a clean load");
        let wants: &[&str] = if shape == "an arrow over a type with no instance" {
            &[
                "anthill.reflect.TypeValue[T = s.V -> Int64]",
                "its carrier `s.V -> Int64` is an arrow",
                "nothing provides it at its part `s.V`",
                "Pass a value whose type has a `TypeValue` at each of its parts",
            ]
        } else if shape == "a rule variable's type beside a second label" {
            &[
                "expected one pattern for `T1` that admits every `Error` label the argument raises",
                "the argument raises `Error[T = ?P]` and `Error[T = Other]`, which no one sort heads",
            ]
        } else if shape.starts_with("a rule variable's type") || shape == "a thunk that raises no `Error` label" {
            &[
                "anthill.reflect.TypeValue[T = ",
                "nothing in the clause determines which `anthill.reflect.TypeValue` instance",
                "Pin the element at this call",
            ]
        } else if shape == "a collection whose element is open" {
            // Its `TypeValue` is `List`'s, the element unwritten (proposal 074 stage 8, H5); the
            // boundary then has no one pattern for the two labels. Refused at the raise before,
            // "no row of `anthill.reflect.TypeValue` answers here".
            &[
                "expected one pattern for `T1` that admits every `Error` label the argument raises",
                "the argument raises `Error[T = List]` and `Error[T = Other]`, which no one sort heads",
            ]
        } else {
            panic!("{shape}: no refusal is stated for this shape")
        };
        crate::common::assert_refused_naming(&errs, wants, shape);
    }
}

/// 077 S3b, the step after 6b++ — A SPEC AS THE PAYLOAD IS CAUGHT IN A RULE BODY. Every sort has a
/// `TypeValue`, made from its type where a call needs it, a spec among them ("For each type we can
/// generate TypeValue. That's all.", decided with the user 2026-12-15). So the boundary has a
/// pattern at `Shape`, and the thunk that returns answers its `ok` arm, 1. The column of
/// `specPayload` stays unqueried: its `E` is the spec `Shape`, over its parameter `T`, which a
/// query's variable cannot be typed at.
///
/// FAILS with a spec's `TypeValue` withheld (`type_value_is_made_for` false for a sort a `provides`
/// names, as the stored rows were): refused at load, "no row of `anthill.reflect.TypePattern`
/// answers here" (measured before 077 S3b removed `TypePattern`).
#[test]
fn a_spec_as_the_payload_is_caught_in_a_rule_body() {
    let mut kb = crate::common::load_kb_with(
        r#"
namespace test.rrbo
  import anthill.prelude.{Error, Int64, Result}
  import anthill.prelude.Result.{ok, err}
  sort Shape
    sort T = ?
    operation area(s: T) -> Int64
  end
  sort Sq
    entity sq(side: Int64)
    provides Shape[T = Sq]
    operation area(s: Sq) -> Int64 = 4
  end
  operation declaresShape() -> Int64 effects {Error[Shape]} = 1
  rule specPayload(?r) :- ?r <=> Error.reify(lambda () -> declaresShape())
  rule specOk(?n: Int64) :- Error.reify(lambda () -> declaresShape(), Result.ok(value: ?n))
end
"#,
    );
    let n = crate::common::one_definite(&mut kb, "test.rrbo.specOk");
    assert_eq!(crate::common::show_value(&kb, &n), "1");
}

/// 077 S3b step 6b — A RULE-BODY BOUNDARY AT AN ARROW CATCHES IT. An arrow is the `Function`
/// application it is (kernel-language §4.4), whose `TypeValue` holds where each of its parts has
/// one, so the boundary has a pattern at `(Int64) -> Int64`: the thunk that returns answers
/// `ok(value: 7)`, and the closure it raises is the payload of the `err` it answers.
///
/// Fails with the arrow not read as the `Function` it is (the temporary back-out `a`): both
/// clauses are refused at load, `TypeValue[T = Int64 -> Int64]` beneath the pattern not holding,
/// as every arrow was before the step. Fails under the step's [V] and [K] too: the closure's
/// column at the arrow is checked through `Function`'s dictionary, which is then not read, or read
/// with a sort's layout.
#[test]
fn a_rule_body_boundary_at_an_arrow_catches_it() {
    let mut kb = crate::common::load_kb_with(
        r#"
namespace test.rrba
  import anthill.prelude.{Int64, Error, Result}
  operation raiseArrow(n: Int64) -> Int64 effects {Error[(Int64) -> Int64]} =
    if n < 0 then Error.raise(lambda (x: Int64) -> x + n) else n
  rule arrowOk(?r) :- ?r <=> Error.reify(lambda () -> raiseArrow(7))
  rule arrowErr(?r) :- ?r <=> Error.reify(lambda () -> raiseArrow(0 - 1))
end
"#,
    );
    let r = crate::common::one_definite(&mut kb, "test.rrba.arrowOk");
    assert_eq!(crate::common::result_ok_int(&kb, &r), 7, "the thunk returns");
    let r = crate::common::one_definite(&mut kb, "test.rrba.arrowErr");
    let payload = crate::common::result_err_payload(&kb, &r);
    assert!(matches!(payload, Value::Closure(_)), "the raised closure is caught: {payload:?}");
}

/// A GENERIC operation that reifies at its own `P` (`requires TypeValue[T = P]`), cited from
/// a rule whose arguments do not pin `P`, IS REFUSED AT LOAD, AT THE CATCHER: the thunk calls
/// `raiseEither(?p, ?n)`, which raises `Error[P]` at `?p`'s type, open in the clause, beside
/// `Error[Other]`, and no one pattern for the catcher's `P` admits both. The raise's `requires
/// TypeValue[T = P]` is its clause's condition, read off `?p`'s value as the thunk runs; with
/// the typer leaving a call to the clause only outside a form (`clause_supplies_requirements`),
/// the raise is refused first, as proposal 071 stage (d) refused it. Until stage (d) both
/// clauses loaded; `useA` reached the boundary with no
/// evidence, refused there, and `eitherW` had the bridge pin `P` from `?p`'s value as it ran.
/// With the payload a constructor's value the clause pins `P`, and the boundary narrows: the
/// `Other` passes it, the `Boom` is caught.
///
/// FAILS with `open_types_a_type_value_needs` run in a rule body too (077 S3b, one `TypeValue`):
/// both clauses load, the catcher's `P` bound to `?`, which admits every label (MEASURED).
const GENERIC_CATCHER: &str = r#"
namespace test.rrbg
  import anthill.reflect.{TypeValue}
  import anthill.prelude.{Int64, String, Error, Result}
  sort Boom
    entity boom(why: String)
  end
  sort Other
    entity other(n: Int64)
  end
  operation raiseEither[P](p: P, n: Int64) -> Int64 effects {Error[P], Error[Other]}
      requires TypeValue[T = P] =
    if n < 0 then Error.raise(p) else Error.raise(other(n))
  operation catchAll[P, R](body: () -> Int64 @ {Error[P], R}) -> Result[E = P, T = Int64]
      effects {R} requires TypeValue[T = P] =
    Error.reify(body)
  operation catchWith[P, R](p: P, body: () -> Int64 @ {Error[P], R}) -> Result[E = P, T = Int64]
      effects {R} requires TypeValue[T = P] =
    Error.reify(body)
  rule eitherA[P](?p: P, ?n: Int64, ?r) :- TypeValue[T = P], catchAll(lambda () -> raiseEither(?p, ?n), ?r)
  rule eitherW[P](?p: P, ?n: Int64, ?r) :- TypeValue[T = P], catchWith(?p, lambda () -> raiseEither(?p, ?n), ?r)
end
"#;

#[test]
fn a_generic_catcher_cited_from_a_rule_is_refused_at_load() {
    let errs = crate::common::load_errors_of(GENERIC_CATCHER);
    assert_eq!(errs.len(), 2, "one refusal per clause: {errs:#?}");
    // Each clause's own refusal, located at its line: the two are not one refusal reported
    // twice.
    for clause in ["rule eitherA", "rule eitherW"] {
        let line = GENERIC_CATCHER
            .lines()
            .position(|l| l.contains(clause))
            .map(|i| i + 1)
            .unwrap_or_else(|| panic!("`{clause}` is in the fixture"));
        let refusal = errs
            .iter()
            .find(|e| e.starts_with(&format!("{line}:")))
            .unwrap_or_else(|| panic!("{clause}: a refusal at line {line}: {errs:#?}"));
        for want in [
            "expected one pattern for `P` that admits every `Error` label the argument raises",
            "the argument raises `Error[T = ?P]` and `Error[T = Other]`, which no one sort heads",
        ] {
            assert!(refusal.contains(want), "{clause}: expected {want:?}; got {refusal:?}");
        }
    }
    let pinned = crate::common::replace_in_fixture(
        GENERIC_CATCHER,
        "  rule eitherA[P](?p: P, ?n: Int64, ?r) :- TypeValue[T = P], catchAll(lambda () -> raiseEither(?p, ?n), ?r)\n  rule eitherW[P](?p: P, ?n: Int64, ?r) :- TypeValue[T = P], catchWith(?p, lambda () -> raiseEither(?p, ?n), ?r)\n",
        "  rule eitherB(?n: Int64, ?r: Result[Boom, Int64]) :- catchWith(boom(\"b\"), lambda () -> raiseEither(boom(\"b\"), ?n), ?r)\n  rule useW(?r: Result[Boom, Int64]) :- eitherB(7, ?r)\n  rule useWneg(?r: Result[Boom, Int64]) :- eitherB(0 - 1, ?r)\n",
    );
    let mut kb = crate::common::load_kb_with(&pinned);
    let errors = faults(&mut kb, "test.rrbg.useW");
    assert!(
        errors.iter().any(|e| e.contains("raised other(n: 7)")),
        "a pinned slot narrows, and the `Other` passes the boundary: {errors:?}"
    );
    let r = crate::common::one_definite(&mut kb, "test.rrbg.useWneg");
    let payload = crate::common::result_err_payload(&kb, &r);
    assert_eq!(crate::common::constructor_qn(&kb, &payload), "test.rrbg.Boom.boom");
}

/// The repairs the refusal names, each driven. "Pin the element at this call": the payload
/// raised as a value of a sort the call names — a constructor's, or a rule variable's whose
/// type is written — the thunk bound by a call whose result says what it raises, and an
/// operation written as a lambda that calls it. Named bare at the thunk, the operation is the
/// function value, as in an operation body (§5.4): `bareNamed` answers as `lambdaFixed` does,
/// where it was refused, read as its call. FAILS with the walk's mark of a name written alone
/// backed out.
///
/// THE THUNK A GOAL BINDS is typed by that goal's result column since WI-20261013-WF14Z:
/// `mkThunk(?f)` makes `?f` a `() -> Int64 @ {Error[Boom]}`, so the boundary reads `Boom`.
/// Read at no type, `viaVar` was one of the shapes refused for building no evidence. FAILS
/// with the result column read as no position (`LatePosition::ResultColumn`). And a payload
/// whose type the head writes (`withBound`'s `?p: Boom`) is read by the clause since that
/// ticket, where it was refused; FAILS with the head's bound read as no position.
const REPAIRS_PROGRAM: &str = r#"
namespace test.rrbr
  import anthill.reflect.{TypeValue}
  import anthill.prelude.{Int64, String, Error, Result}
  sort Boom
    entity boom(why: String)
  end
  sort Other
    entity other(n: Int64)
  end
  operation raiseAt[P](p: P) -> Int64 effects {Error[P]} requires TypeValue[T = P] = Error.raise(p)
  operation raiseNow() -> Int64 effects {Error[Boom]} = Error.raise(boom("now"))

  rule fixedBoom(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> raiseAt(boom("b")), ?r)
  rule lambdaFixed(?r: Result[Boom, Int64]) :- Error.reify(lambda () -> raiseNow(), ?r)
  rule bareNamed(?r: Result[Boom, Int64]) :- Error.reify(raiseNow, ?r)

  operation mayFail(n: Int64) -> Int64 effects {Error[Boom]} =
    if n < 0 then Error.raise(boom("negative")) else n + 1
  operation mkThunk() -> () -> Int64 @ {Error[Boom]} = lambda () -> mayFail(0 - 1)
  rule viaVar(?r: Result[Boom, Int64]) :- mkThunk(?f), Error.reify(?f, ?r)
  rule withBound(?p: Boom, ?r: Result[Boom, Int64]) :- Error.reify(lambda () -> raiseAt(?p), ?r)
  rule boundPayload(?r: Result[Boom, Int64]) :- withBound(Boom.boom("w"), ?r)
end
"#;

#[test]
fn the_advised_repairs_answer() {
    let mut kb = crate::common::load_kb_with(REPAIRS_PROGRAM);
    let why = |kb: &anthill_core::kb::KnowledgeBase, r: &Value| {
        let payload = crate::common::result_err_payload(kb, r);
        let why = crate::common::entity_field(kb, &payload, "why", 0);
        crate::common::scalar_str(kb, &why).expect("`why` is a String")
    };
    let r = crate::common::one_definite(&mut kb, "test.rrbr.fixedBoom");
    assert_eq!(why(&kb, &r), "b");
    let r = crate::common::one_definite(&mut kb, "test.rrbr.lambdaFixed");
    assert_eq!(why(&kb, &r), "now");
    // The bare name's column is a `Result` whose `T` and `E` the clause leaves open (its
    // `lambdaFixed` twin's are fixed): the query writes them, as a file's must (077 S3.5c).
    let r = crate::common::one_definite_pattern(
        &mut kb,
        "test.rrbr.bareNamed(?r: anthill.prelude.Result[T = anthill.prelude.Int64, E = test.rrbr.Boom])",
    );
    assert_eq!(why(&kb, &r), "now");
    let r = crate::common::one_definite(&mut kb, "test.rrbr.viaVar");
    assert_eq!(why(&kb, &r), "negative");
    let r = crate::common::one_definite(&mut kb, "test.rrbr.boundPayload");
    assert_eq!(why(&kb, &r), "w");
}
