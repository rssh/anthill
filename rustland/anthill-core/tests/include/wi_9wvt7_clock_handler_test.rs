//! WI-20260908-9WVT7 (found by its review) — `Time.now` READ THE WALL CLOCK DIRECTLY, so a
//! rule body read it too.
//!
//! The SLD→eval bridge evaluates a rule-body call with an EMPTY effect registry, and that is
//! what keeps an effect out of resolution: an operation that reaches one raises, and the goal
//! is undecided (kernel-language.md, the relational views). `Time.now` was a host function
//! that answered the clock itself, asking no handler, so it RAN: `applyThunk(lambda () ->
//! now(), ?r)`, `List.mapElems` with a clock callback, a bodied `{Clock}` operation in a value
//! slot, and since rule-body `Error.reify` a thunk reading the clock, each answered a
//! DEFINITE timestamp — a different answer at each query. `Time.now` now reads `Clock`
//! through the handler the runtime registers (`effects::system_clock_handler`), as the
//! `Console` operations read theirs, so a rule body cannot read it and the goal is undecided.
//!
//! A `const_map` value source is a host function too, and `time_now` named as one reads
//! the clock when the const is forced. In an operation body that is through the handler, as
//! above; a clause data slot asks for the value at LOAD, where no effect is performed, and
//! the refusal names the effect (user, 2026-10-16) where it read as an internal error —
//! the source ran over a scratch interpreter with no handler and no symbols, and asked for
//! its operation's symbol before its handler. It asks for the handler first now, so the
//! refusal is the same whatever order the files load in.
//!
//! AND THE DECLINE IS REPORTED (user, 2026-10-16). Scheduled, it left a bare residual with
//! nothing said, and a drain of the relation from an operation body died
//! `relation_floundered`, which reads as an unbound variable; now each route records a
//! fault naming `anthill.prelude.Time.Clock`, and the drain fails with that reason.
//!
//! WRITTEN IN A RULE BODY THE FOUR ROUTES ARE REFUSED AT LOAD since WI-20261013-R1W5A, a rule
//! body performing no effect (`a_clock_read_written_in_a_rule_body_is_refused_at_load`). The
//! rows about the run time ask a clock read no typer sees: a goal a rule builds at run time,
//! `?p(?x, ?r)` over `stampOr` passed as data — the relation the drains read and the refuted
//! branch takes. A goal on the effectful operation is declined without running it, with the
//! fault the bridge reports.
//!
//! WRITTEN IN A QUERY, A CLOCK READ IS REFUSED WHERE THE QUERY IS READ since 077 S3.5c item 6:
//! a query is a rule body with no head, and is typed as one
//! (`a_clock_read_written_in_a_query_is_refused_where_it_is_read`). The query's goal on the
//! operation and its value slot were rows about the run time before, undecided there; the value
//! slot was the bridge's. A back-out below that names them was measured with them in.
//!
//! WHAT FAILS UNDER WHICH BACK-OUT — MEASURED, each switched off alone in one build:
//!
//!   * `time_now` put back to reading the clock itself → every row that runs it, eight of
//!     the sixteen (re-measured on WI-20261013-R1W5A's routes):
//!     `a_clock_read_at_run_time_is_not_performed` and `a_declined_clock_read_is_reported`
//!     (the value slot answers a timestamp), `a_guarded_clock_member_is_reported_as_performed`
//!     and `a_clock_const_read_from_a_rule_names_the_row_and_no_route` (nothing is declined),
//!     `an_operation_reads_the_clock_through_its_handler` and
//!     `a_clock_const_in_an_operation_body_reads_the_handler` (the frozen handler is not
//!     asked), and both data-slot rows (the const reads the wall clock at load). The drained
//!     and refuted-branch rows read a goal declined without running it, and pass.
//!   * `dispatch_effect_operation` made to resolve the operation before it takes the
//!     handler, as the dispatcher did → `a_clock_const_in_a_data_slot_is_refused_naming_clock`
//!     and `a_clock_const_in_a_data_slot_is_refused_naming_clock_ahead_of_the_stdlib`
//!     ("internal evaluator error: anthill.prelude.Time.now not in scope": the scratch
//!     interpreter a load runs the source on has an empty KB).
//!   * an unhandled effect scheduled again, as it was → `a_declined_clock_read_is_reported`,
//!     `a_guarded_clock_member_is_reported_as_performed` and
//!     `a_clock_const_read_from_a_rule_names_the_row_and_no_route` (no fault),
//!     `a_drained_relation_names_the_declined_effect` (`relation_floundered`),
//!     `a_drain_reached_from_a_rule_names_the_effect_and_no_reify` and
//!     `a_drain_escaping_a_rule_body_reify_gets_no_boundary_advice` (a floundered drain is
//!     no fault, so the outer goal reports nothing), and the four refuted-branch rows:
//!     `a_branch_refuted_after_a_declined_effect_is_incomplete` (complete),
//!     `a_negation_over_a_declined_effect_is_conditional` (definite),
//!     `a_drain_over_a_refuted_branch_fails_naming_the_effect` (it drains to `0`) and
//!     `a_constraint_over_a_declined_effect_does_not_load` (it loads). Their `testFirst`
//!     halves are the controls, which pass under every back-out here.
//!   * the drain's `evaluation_failure` given the `Error.reify` repair again →
//!     `a_drain_reached_from_a_rule_names_the_effect_and_no_reify` and
//!     `a_drain_escaping_a_rule_body_reify_gets_no_boundary_advice`; the reify arm put
//!     ahead of the drain's arm → the second alone; the drain told apart by its payload's
//!     constructor instead of by its raise → `a_programs_own_evaluation_failure_keeps_the_reify_advice`.
//!   * the peel of a guarded member taken out of `typing::declared_row_may_hold` →
//!     `a_guarded_clock_member_is_reported_as_performed`.
//!   * the report's cell-write clause put back, or its row check answering yes →
//!     `a_clock_const_read_from_a_rule_names_the_row_and_no_route`.
//!   * the constraint refusal's depth-budget wording put back →
//!     `a_constraint_over_a_declined_effect_does_not_load`.
//!
//! PASSES UNDER ALL BUT THE FIRST, BY DESIGN: `a_clock_const_in_an_operation_body_reads_the_handler`.

use anthill_core::eval::effects::{EffectHandler, HandlerAction};
use anthill_core::eval::{EvalError, Value};
use anthill_core::kb::term_view::TermView;

use crate::common::fault_messages;

const PROGRAM: &str = r#"
namespace test.clock
  import anthill.prelude.{Int64, String, Error, Result, List}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Time.{now, Clock}

  sort Boom
    entity boom(why: String)
  end

  operation stampOr(n: Int64) -> String effects {Clock, Error[Boom]} =
    if n < 0 then Error.raise(boom("negative")) else now()
  operation plainStamp() -> String effects {Clock} = now()
  operation applyThunk[Rho](f: () -> String @ {Rho}) -> String effects {Rho} = f()

  -- A goal built at run time: `?p(?x, ?r)` applies the operation a rule passes as data.
  rule apply2(?p, ?x, ?r) :- ?p(?x, ?r)
  rule viaRuntime(?r) :- apply2(stampOr, 1, ?r)

  -- A relation over the clock read, drained from an operation body, and that operation
  -- called from a rule.
  operation stampCount() -> Int64 effects {Error} = List.length(viaRuntime.takeN(10))
  rule countFromRule(?n) :- ?n <=> stampCount()
end
"#;

/// The rule-body routes to a clock read, each as the clause that writes it and the call its
/// refusal names.
const ROUTES: [(&str, &str); 4] = [
    ("rule viaReify(?r: Result[Boom, String]) :- Error.reify(lambda () -> stampOr(1), ?r)", "Error.reify"),
    ("rule viaHof(?r: String) :- applyThunk(lambda () -> now(), ?r)", "test.clock.applyThunk"),
    (
        "rule viaMap(?r: List[String]) :- List.mapElems(cons(1, nil()), lambda (x) -> now(), ?r)",
        "List.mapElems",
    ),
    ("rule inValueSlot(?r) :- ?r <=> plainStamp()", "test.clock.plainStamp"),
];

/// A clock read no typer sees: a goal a rule builds at run time.
const AT_RUN_TIME: [&str; 1] = ["test.clock.viaRuntime(?r)"];

/// A clock read written in a query: its goal on the operation, and its value slot, which the
/// bridge would run. Each with the call its refusal names.
const WRITTEN_IN_A_QUERY: [(&str, &str); 2] = [
    ("test.clock.stampOr(1, ?r)", "test.clock.stampOr"),
    ("?r <=> test.clock.stampOr(1)", "test.clock.stampOr"),
];

/// A `Clock` that always answers `stamp`.
fn frozen_clock(stamp: &'static str) -> EffectHandler {
    Box::new(move |_interp, _op, _args| Ok(HandlerAction::Pure(Value::Str(stamp.to_string()))))
}

/// Each route written in a rule body is refused at load, naming the call and the effect
/// (WI-20261013-R1W5A): a rule body performs no effect. They answered a definite timestamp
/// before this ticket's first fix, and then each was undecided at run time.
#[test]
fn a_clock_read_written_in_a_rule_body_is_refused_at_load() {
    for (clause, call) in ROUTES {
        let src = crate::common::replace_in_fixture(PROGRAM, "\nend\n", &format!("\n  {clause}\nend\n"));
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&src),
            &[call, "performs `Clock`, and a rule body performs no effect"],
            clause,
        );
    }
}

/// A query is a rule body with no head (077 S3.5c item 6): a clock read written in one is
/// refused where the query is read, naming the call and the effect, as a rule body's is at
/// load. Each was undecided at run time before, the bridge declining the read.
///
/// BACK-OUT, MEASURED (077 S3.5c item 6, 2026-12-07, a temporary switch over `wi_tests`): with
/// the effect refusal (`typing::rule_dispatch::push_rule_body_effect`) dropped at a written
/// query's walk, this row fails, the query not refused.
#[test]
fn a_clock_read_written_in_a_query_is_refused_where_it_is_read() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for (pattern, call) in WRITTEN_IN_A_QUERY {
        let refusals = crate::common::query_pattern_refusals(&mut kb, pattern);
        assert!(
            refusals.iter().any(|r| r.contains(&format!("the call `{call}`"))
                && r.contains("performs `Clock`, and a rule body performs no effect")),
            "{pattern}: refused naming the call and the effect: {refusals:?}"
        );
    }
}

/// THE DEFECT, where no typer sees the read: each is undecided — one answer, not definite —
/// where a rule-body read answered the wall clock.
#[test]
fn a_clock_read_at_run_time_is_not_performed() {
    use anthill_core::kb::resolve::ResolveConfig;
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for pattern in AT_RUN_TIME {
        let goal = crate::common::query_pattern_term(&mut kb, pattern);
        let solutions = kb.resolve_typed(&goal, &ResolveConfig::default());
        assert!(
            solutions.len() == 1 && !solutions[0].residual.is_empty(),
            "{pattern}: one answer, undecided: {} answers, residuals {:?}",
            solutions.len(),
            solutions.iter().map(|s| s.residual.len()).collect::<Vec<_>>()
        );
    }
}

/// THE DECLINE IS REPORTED: each records a fault naming the effect, which marks the search
/// incomplete, where it left a bare residual with nothing said.
#[test]
fn a_declined_clock_read_is_reported() {
    use anthill_core::kb::resolve::ResolveConfig;
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for pattern in AT_RUN_TIME {
        let goal = crate::common::query_pattern_term(&mut kb, pattern);
        let (_, stats) = kb.resolve_typed_with_stats(&goal, &ResolveConfig::default());
        assert!(
            stats.errors.iter().any(|e| e
                .message
                .contains("it performs `anthill.prelude.Time.Clock`, and a rule body performs no effect")),
            "{pattern}: the declined read is named: {:?}",
            stats.errors
        );
    }
}

/// And a relation drained from an operation body fails with that reason, where it died
/// `relation_floundered(goals: …)`.
#[test]
fn a_drained_relation_names_the_declined_effect() {
    let mut interp = crate::common::interp_for(PROGRAM);
    match interp.call("test.clock.stampCount", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Err(EvalError::Raised { payload, .. }) => {
            let reason = crate::common::entity_field(interp.kb(), &payload, "reason", 1);
            let reason = crate::common::scalar_str(interp.kb(), &reason)
                .unwrap_or_else(|| panic!("a reason String, got {payload:?}"));
            assert!(
                reason.contains("it performs `anthill.prelude.Time.Clock`"),
                "the drain names the effect: {reason}"
            );
        }
        other => panic!("the drain fails naming the effect, got {other:?}"),
    }
}

/// And reached from a rule through the operation that drains it, the drain's failure carries
/// that fault's sentence and gets no `Error.reify` advice of its own: a declined effect is
/// not one a reify repairs.
#[test]
fn a_drain_reached_from_a_rule_names_the_effect_and_no_reify() {
    let messages = fault_messages(PROGRAM, "test.clock.countFromRule(?n)");
    assert!(
        messages.iter().any(|m| m.contains("`test.clock.stampCount` could not be evaluated")
            && m.contains("it performs `anthill.prelude.Time.Clock`")),
        "the outer fault carries the declined effect: {messages:?}"
    );
    assert!(
        messages.iter().all(|m| !m.contains("Error.reify")),
        "no reify is advised for it: {messages:?}"
    );
}

/// And through an `Error.reify` typed at another payload, the drain's failure gets no boundary
/// advice either: `countOrBoom` drains `viaRuntime`, an operation the rule calls reifies it at
/// `Boom`, and the drain's `Error` passes it. It was told that a boundary typed at this payload
/// catches it, which reads as a repair.
///
/// The boundary is written in an operation since proposal 071 stage (e): a rule body's own
/// `Error.reify` over `{Error[Boom], Error}` is refused, no one pattern heading the two, and its
/// term writes no bracket (WI-20261024-TC54R); a rule-body boundary is where the sentence was
/// measured, before. PASSES EITHER WAY on the reify arm's order in `bridge_fault_message` here,
/// the raise leaving an operation's boundary rather than the rule's.
#[test]
fn a_drain_escaping_a_rule_body_reify_gets_no_boundary_advice() {
    let src = crate::common::replace_in_fixture(
        PROGRAM,
        "  rule countFromRule(?n) :- ?n <=> stampCount()\n",
        "  rule countFromRule(?n) :- ?n <=> stampCount()\n  \
         operation countOrBoom(n: Int64) -> Int64 effects {Error[Boom], Error} =\n    \
         if n < 0 then Error.raise(boom(\"negative\")) else List.length(viaRuntime.takeN(10))\n  \
         operation atBoom(n: Int64) -> Result[E = Boom, T = Int64] effects {Error} =\n    \
         Error.reify[T1 = Boom](lambda () -> countOrBoom(n))\n  \
         rule viaReifyDrain(?r: Result[Boom, Int64]) :- atBoom(1, ?r)\n",
    );
    let messages = fault_messages(&src, "test.clock.viaReifyDrain(?r)");
    assert!(
        messages.iter().any(|m| m.contains("raised evaluation_failure")
            && m.contains("it performs `anthill.prelude.Time.Clock`")),
        "the drain's failure carries the declined effect: {messages:?}"
    );
    assert!(
        messages.iter().all(|m| !m.contains("a boundary typed at this payload catches it")
            && !m.contains("Handle it inside the operation")),
        "no boundary is advised for it: {messages:?}"
    );
}

/// A MEMBER GUARDED BY A CONDITION DECLARES ITS EFFECT, and the report says the call performs
/// it: `{ Clock :- eq(b, true) }`, called at `true`. Read through its `guarded` wrapper, which
/// names no effect, it was reported as a row that declares no `Clock`.
///
/// Asked through a goal a rule builds at run time, `?p(?x, ?r)` over `stampIf` passed as
/// data: a rule body that writes the call is refused at load, the guard holding at `true`
/// (`wi_x5sb4_guard_refutation_test`), and since 077 S3.5c item 6 so is a query that writes
/// it, typed as a rule body. It was written as a rule once, and loaded only because `eq` was
/// not imported, so the guard named nothing and read as refuted; then as a query.
///
/// BACK-OUT: the peel of `present` and `guarded` in `typing::declared_row_may_hold` taken out,
/// and this fails on the wording.
#[test]
fn a_guarded_clock_member_is_reported_as_performed() {
    let messages = fault_messages(
        r#"
namespace test.clockguarded
  import anthill.prelude.{Bool, String}
  import anthill.prelude.Time.{now, Clock}
  import anthill.prelude.PartialEq.{eq}
  operation stampIf(b: Bool) -> String effects { Clock :- eq(b, true) } =
    if b then now() else "none"
  rule apply2(?p, ?x, ?r) :- ?p(?x, ?r)
  rule viaRuntime(?s) :- apply2(stampIf, true, ?s)
end
"#,
        "test.clockguarded.viaRuntime(?s)",
    );
    assert!(
        messages.iter().any(|m| m.contains("it performs `anthill.prelude.Time.Clock`")),
        "the guarded member declares it: {messages:?}"
    );
    assert!(
        messages.iter().all(|m| !m.contains("its row declares no")),
        "{messages:?}"
    );
}

/// A DECLINED EFFECT IS A FAULT, AND A FAULT MARKS THE WHOLE SEARCH INCOMPLETE from the moment
/// the goal is first tried — so a branch a later goal refutes is incomplete too, and the
/// verdict follows the goal order (user, 2026-10-16: kept as decided, the third review's F2).
/// A raise behaves so already. `effectFirst` tries the clock read before `?n > 100` refutes the
/// branch; `testFirst`, the control in every row below, refutes it first.
const REFUTED_AFTER_THE_EFFECT: &str = r#"
namespace test.clockrefuted
  import anthill.prelude.{Int64, String, List, Error}
  import anthill.prelude.Time.{now, Clock}
  sort Rec
    entity rec(n: Int64)
  end
  fact rec(n: 1)
  operation stampAt(n: Int64) -> String effects {Clock} = now()
  rule apply2(?p, ?x, ?r) :- ?p(?x, ?r)
  rule effectFirst(?n: Int64) :- rec(n: ?n), apply2(stampAt, ?n, ?s), ?n > 100
  rule testFirst(?n: Int64) :- rec(n: ?n), ?n > 100, apply2(stampAt, ?n, ?s)
  rule notEffectFirst(?n: Int64) :- rec(n: ?n), not(effectFirst(?n))
  rule notTestFirst(?n: Int64) :- rec(n: ?n), not(testFirst(?n))
  operation countEffectFirst() -> Int64 effects {Error} = List.length(effectFirst.takeN(10))
  operation countTestFirst() -> Int64 effects {Error} = List.length(testFirst.takeN(10))
end
"#;

/// The refuted branch answers nothing, and the search says it is incomplete.
#[test]
fn a_branch_refuted_after_a_declined_effect_is_incomplete() {
    use anthill_core::kb::resolve::ResolveConfig;
    let mut kb = crate::common::load_kb_with(REFUTED_AFTER_THE_EFFECT);
    for (qn, incomplete) in [
        ("test.clockrefuted.effectFirst", true),
        ("test.clockrefuted.testFirst", false),
    ] {
        let goal = crate::common::query_pattern_term(&mut kb, &format!("{qn}(?n)"));
        let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &ResolveConfig::default());
        assert!(solutions.is_empty(), "{qn}: refuted, got {} answers", solutions.len());
        assert_eq!(stats.truncated, incomplete, "{qn}: incomplete");
    }
}

/// A negation over it is conditional, where the control's is definite.
#[test]
fn a_negation_over_a_declined_effect_is_conditional() {
    let mut kb = crate::common::load_kb_with(REFUTED_AFTER_THE_EFFECT);
    let rows = crate::common::query_unary(&mut kb, "test.clockrefuted.notEffectFirst");
    assert!(matches!(rows.as_slice(), [(_, false)]), "one answer, conditional: {rows:?}");
    let rows = crate::common::query_unary(&mut kb, "test.clockrefuted.notTestFirst");
    assert!(
        matches!(rows.as_slice(), [(v, true)] if v.literal_int64(&kb) == Some(1)),
        "the control: ?n = 1, definite: {rows:?}"
    );
}

/// A relation drained from an operation body fails with the declined effect's reason, where
/// the control drains to an empty list.
#[test]
fn a_drain_over_a_refuted_branch_fails_naming_the_effect() {
    let mut interp = crate::common::interp_for(REFUTED_AFTER_THE_EFFECT);
    match interp.call("test.clockrefuted.countEffectFirst", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Err(EvalError::Raised { payload, .. }) => {
            let reason = crate::common::entity_field(interp.kb(), &payload, "reason", 1);
            let reason = crate::common::scalar_str(interp.kb(), &reason)
                .unwrap_or_else(|| panic!("a reason String, got {payload:?}"));
            assert!(
                reason.contains("it performs `anthill.prelude.Time.Clock`"),
                "the drain names the effect: {reason}"
            );
        }
        other => panic!("the drain fails, got {other:?}"),
    }
    let v = interp
        .call("test.clockrefuted.countTestFirst", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the control drains");
    assert_eq!(v.literal_int64(interp.kb()), Some(0));
}

/// A quantified constraint over it cannot be decided, and the program does not load; over the
/// control it loads.
#[test]
fn a_constraint_over_a_declined_effect_does_not_load() {
    let with = |constraint: &str| {
        REFUTED_AFTER_THE_EFFECT.replace("\nend\n", &format!("\n  {constraint}\nend\n"))
    };
    let errs = crate::common::load_errors_of(&with(
        "constraint c_effect_first: no ?n: rec(n: ?n) -: effectFirst(?n)",
    ));
    crate::common::assert_refused_naming(
        &errs,
        &[
            "integrity constraint 'c_effect_first' is not decided",
            "it performs `anthill.prelude.Time.Clock`",
        ],
        "a constraint over a declined effect",
    );
    assert!(
        errs.iter().all(|e| !e.contains("depth budget")),
        "a fault is no depth cut: {errs:?}"
    );
    crate::common::load_kb_with(&with(
        "constraint c_test_first: no ?n: rec(n: ?n) -: testFirst(?n)",
    ));
}

/// An operation reads the clock through the handler its interpreter registers — a frozen one
/// here, so the answer is the handler's — and with none registered the read is refused
/// loudly, as an unhandled effect.
#[test]
fn an_operation_reads_the_clock_through_its_handler() {
    let mut interp = crate::common::interp_for(PROGRAM);
    match interp.call("test.clock.plainStamp", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Err(EvalError::UnhandledEffect { name, .. }) => {
            assert_eq!(name, "anthill.prelude.Time.Clock")
        }
        other => panic!("no Clock handler: an unhandled effect, got {other:?}"),
    }
    interp
        .register_effect_handler("anthill.prelude.Time.Clock", frozen_clock("2000-01-01T00:00:00Z"))
        .expect("register a frozen Clock");
    let v = interp
        .call("test.clock.plainStamp", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the frozen clock answers");
    assert_eq!(
        crate::common::scalar_str(interp.kb(), &v).as_deref(),
        Some("2000-01-01T00:00:00Z")
    );
}

/// A const whose value source is `time_now`, named in a clause data slot.
const CONST_IN_FACT: &str = r#"
namespace test.clockconst
  import anthill.prelude.{String}
  sort Stamp
    import anthill.prelude.{String}
    const buildStamp: String
  end
  provides Stamp language rust
    artifact "nowhere.rs"
    const_map {
      buildStamp: "time_now"
    }
  end
  sort Rec
    entity rec(at: String)
  end
  fact rec(at: Stamp.buildStamp)
end
"#;

/// The same const read in an operation body.
const CONST_IN_BODY: &str = r#"
namespace test.clockconst
  import anthill.prelude.{String}
  sort Stamp
    import anthill.prelude.{String}
    const buildStamp: String
  end
  provides Stamp language rust
    artifact "nowhere.rs"
    const_map {
      buildStamp: "time_now"
    }
  end
  operation stamp() -> String = Stamp.buildStamp
end
"#;

#[test]
fn a_clock_const_in_a_data_slot_is_refused_naming_clock() {
    let errs = crate::common::load_errors_of(CONST_IN_FACT);
    crate::common::assert_refused_naming(
        &errs,
        &[
            "is written in a data slot",
            "host value source \"time_now\" performs `anthill.prelude.Time.Clock`, and a load \
             performs no effect",
        ],
        "a clock-sourced const in a fact",
    );
    assert!(
        errs.iter().all(|e| !e.contains("internal evaluator error")),
        "the cause is the effect, not the evaluator: {errs:?}"
    );
}

/// And in one call with the program handed to the loader before the stdlib. The source runs
/// on a scratch interpreter over an empty KB in every recipe, so the refusal reads nothing a
/// file has loaded.
#[test]
fn a_clock_const_in_a_data_slot_is_refused_naming_clock_ahead_of_the_stdlib() {
    // NOT THE RECIPE, BY NAME (WI-20261008-RAH0Z): the recipe hands the loader the stdlib
    // first — in the one call, or in a call of its own — and the subject here is the
    // program ordered BEFORE it in ONE call.
    let program = anthill_core::parse::parse(CONST_IN_FACT).expect("parse the program");
    let mut files = vec![&program];
    files.extend(crate::common::stdlib_parsed());
    let mut kb = anthill_core::kb::KnowledgeBase::new();
    let errs: Vec<String> = match anthill_core::kb::load::load_all(
        &mut kb,
        &files,
        &anthill_core::kb::load::NullResolver,
    ) {
        Ok(_) => Vec::new(),
        Err(errs) => errs.iter().map(|e| e.to_string()).collect(),
    };
    crate::common::assert_refused_naming(
        &errs,
        &[
            "is written in a data slot",
            "host value source \"time_now\" performs `anthill.prelude.Time.Clock`, and a load \
             performs no effect",
        ],
        "a clock-sourced const in a fact, the program first",
    );
}

/// Read from a rule, the operation reporting no `Clock` in its row is said to ask the handler
/// all the same, and no route is named: the const's host value source is how it asks here. The
/// report named one, a write through `ModifyRuntime` to a cell, which this is not.
///
/// BACK-OUT: that clause put back in the report, and this fails on it.
#[test]
fn a_clock_const_read_from_a_rule_names_the_row_and_no_route() {
    let src = crate::common::replace_in_fixture(
        CONST_IN_BODY,
        "  operation stamp() -> String = Stamp.buildStamp\n",
        "  operation stamp() -> String = Stamp.buildStamp\n  rule viaConst(?s) :- ?s <=> stamp()\n",
    );
    let messages = fault_messages(&src, "test.clockconst.viaConst(?s)");
    assert!(
        messages.iter().any(|m| m.contains(
            "its row declares no `anthill.prelude.Time.Clock`, yet running it asks the \
             `anthill.prelude.Time.Clock` handler, and a rule body's run has no handler"
        )),
        "the report names the row: {messages:?}"
    );
    assert!(messages.iter().all(|m| !m.contains("cell")), "and no route: {messages:?}");
}

/// An operation body folds the const when it runs, through the handler the interpreter
/// registers. PASSES UNDER ALL BUT THE FIRST BACK-OUT, BY DESIGN: the load is not where it
/// is read.
#[test]
fn a_clock_const_in_an_operation_body_reads_the_handler() {
    let mut interp = crate::common::interp_for(CONST_IN_BODY);
    interp
        .register_effect_handler("anthill.prelude.Time.Clock", frozen_clock("2000-01-01T00:00:00Z"))
        .expect("register a frozen Clock");
    let v = interp.call("test.clockconst.stamp", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value).expect("the const is read when it runs");
    assert_eq!(
        crate::common::scalar_str(interp.kb(), &v).as_deref(),
        Some("2000-01-01T00:00:00Z")
    );
}
