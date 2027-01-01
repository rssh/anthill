//! WI-20260926-CYNPE — proposal 068 §2.2, the run-time half: a goal that cannot be answered
//! YET waits on its blockers and is not asked again until one is bound; a goal that can NEVER
//! be answered is parked with its cause; and a functional-relation call that did not run
//! waits instead of answering nothing.
//!
//! Before it, a delayed goal was asked again from scratch every time a sibling made progress
//! (an evaluation that can include a bridge run), an UNREDUCED goal was rotated exactly as a
//! delay was, and the WI-938 hook sent a call that did not run to candidate selection, where
//! no clause is written for `f/n+1` — so an unbound argument, no supplier and a supplier tie
//! all answered NOTHING, silently (WI-20260924-35E14, WI-20260925-PRVA2's `Conv.tag` row).
//!
//! ## Back-out
//!
//! MEASURED against this module alone (`scripts/test.sh -p anthill-core --test wi_tests --
//! wi_cynpe`), each back-out on its own:
//!   * the WI-938 hook as it was (an UNWOVEN call that did not run goes to candidate
//!     selection) — `a_bodied_call_waits_for_its_argument`,
//!     `a_call_that_never_gets_its_argument_is_a_conditional_answer`,
//!     `an_unreduced_call_is_an_undecided_residual_naming_its_cause` (each: no solutions);
//!     outside this module, the rows this ticket moved from "no solutions" to UNDECIDED —
//!     `nar1x_carrier_less_spec_op_test::the_same_clause_without_the_require_has_no_definite_answer`,
//!     `wi1043_bodyless_rule_body_test::an_unground_body_less_goal_binds_no_residual`,
//!     `wi_s8cbv_projection_requirement_test::a_rule_with_no_require_has_no_dictionary_at_all`,
//!     `wi_96ztm_two_dictionaries_test::the_control_without_either_require_neither_call_answers`;
//!   * a waiting goal asked on every turn (`pass_over_waiting_goal` never passing one over)
//!     — `a_suspended_goal_is_asked_once` and `a_parked_goal_is_never_asked_again` (each
//!     goal asked 4 times: once, then again after each sibling's progress);
//!   * an UNREDUCED goal parked though a call in it still waits on a variable (the
//!     `unbound_vars_in_goal_calls` test in `schedule_unanswerable_goal`) —
//!     `a_call_waiting_beside_an_unreduced_one_is_asked_again` (one undecided row);
//!   * an UNREDUCED goal suspended on all its variables instead of parked —
//!     `a_parked_goal_is_never_asked_again` (asked 2 times: again once `?c` is bound);
//!   * the WI-938 hook delaying a call that did not run even where a HYPOTHESIS matches the
//!     goal — `a_hypothesis_still_answers_a_stuck_call` (a conditional row where the
//!     assumption answers it; the tree before this ticket passes it, by the fall-through);
//!   * an UNREDUCED goal residualized on the spot instead of rotated behind its siblings —
//!     `a_failing_sibling_still_refutes_a_parked_goal` and
//!     `a_call_waiting_beside_an_unreduced_one_is_asked_again` (an undecided row where the
//!     clause has no answer) and `a_parked_goal_is_never_asked_again` (the clause residualizes
//!     before its siblings run).
//!
//! The ledger above was measured on `Conv.tag("km")`, written in a clause. That clause was
//! refused at load from WI-20261013-RYDNV, nothing at the call fixing `Conv`'s carrier `A`, and
//! the rows asked the call as a goal built at run time, which no load typed. Since
//! WI-20261122-CXR5B the clause loads, `A` read off the one provision, and answers `Meters`' 3;
//! since 077 S3.5c the goal built at run time is typed where it is asked, and answers 3 too
//! ([`a_clause_writing_the_call_reads_a_off_the_one_provision`]). So the rows ask a call the
//! typing admits and nothing runs, [`UNREDUCED`]: `opaque("km")`, of an operation only a guarded
//! `@[simp]` law defines, where the law declines (`"km"` is not `"m"`). An equation is no
//! implementation when a call runs (068 §5), and an operation nothing defines at all is refused
//! at load. It is asked at an operand, not as the goal the WI-938 hook takes, so the hook's
//! back-out above, measured on the goal, is not measured by [`an_unreduced_call_is_an_undecided_residual_naming_its_cause`]
//! now. The siblings the clauses gave the call are the goal's other conjuncts. The later
//! spellings were not backed out again.
//!
//! The CONTROLS pass either way, by design, and each says why at its site. The ticket's two
//! controls outside this module pass unchanged: `wi519_residual_honesty_test` (every residual
//! row) and `classic_mini_test` (tiny-sat 2, alphabet-words 27/12/100, map-colouring 6) —
//! whose waiting goals are now passed over instead of asked again, with the same answers.

use anthill_core::eval::Value;
use anthill_core::kb::resolve::{ResolveConfig, ResolveStats, Solution, UnknownCause};
use anthill_core::kb::term_view::{TermView, ViewHead};
use anthill_core::kb::KnowledgeBase;

/// `Colour.score` is an ordinary BODIED operation (35E14's population: P7VP4 weaves only spec
/// operations). `Conv.tag(b: B)` stands at `B`, so nothing in `Conv.tag("km")` grounds
/// `Conv`'s carrier `A`: no provider supplies the call (PRVA2's row). A clause cannot write it
/// ([`UNREDUCED_CLAUSES`]); the rows ask it as a query ([`goals`]).
const SRC: &str = r#"
namespace wicynpe
  import anthill.prelude.{Int64, String}

  sort Colour
    entity red
    entity green
    entity blue
    operation score(x: Colour) -> Int64 =
      match x
        case red() -> 1
        case green() -> 2
        case blue() -> 3
  end

  sort Conv
    sort A = ?
    sort B = ?
    operation conv(a: A, b: B) -> Int64
    operation tag(b: B) -> Int64
  end
  sort Meters
    entity m(v: Int64)
    provides Conv[A = Meters, B = String]
    operation conv(a: Meters, b: String) -> Int64 = 7
    operation tag(b: String) -> Int64 = 3
  end

  -- 35E14: the typed head's generator runs AFTER the call
  rule late(x: Colour) :- Colour.score(x, 3)
  rule anyInt(?x: Int64) :- true
  operation sign(x: Int64) -> Int64 = match x
    case 0 -> 0
    case _ -> 1
  rule unbound(?r: Int64) :- anthill.reflect.SortDomainFill[Int64].fill(?v), sign(?v, ?r)

  -- a goal waiting on `?z`, which nothing binds, among siblings that make progress one
  -- at a time; and the same siblings without it
  rule chain(?a) :- anthill.reflect.SortDomainFill[Int64].fill(?z), anthill.reflect.SortDomainFill[Int64].fill(?b), anthill.reflect.SortDomainFill[Int64].fill(?c), Int64.gt(?z, 0), ?a <=> ?b + 1, ?b <=> ?c + 1, ?c <=> 1
  rule chainBare(?a) :- anthill.reflect.SortDomainFill[Int64].fill(?z), anthill.reflect.SortDomainFill[Int64].fill(?b), anthill.reflect.SortDomainFill[Int64].fill(?c), ?a <=> ?b + 1, ?b <=> ?c + 1, ?c <=> 1

  -- a hypothesis about a call stuck on an eigenvariable
  rule hypo(1) :- (forall(?c), Colour.score(?c, 3) -: Colour.score(?c, 3))

  -- an operation only a guarded law defines: at `"km"` the law declines, and nothing else
  -- runs the call
  operation opaque(b: String) -> Int64
  rule op: opaque(?b) <=> 3 :- ?b = "m" @[simp]

  -- CONTROLS
  rule early(?x: Colour) :- ?x <=> blue(), Colour.score(?x, 3)
  rule lateEq(x: Colour) :- Colour.score(x) = 3
  rule convTagReq(?r: Int64) :- Conv[A = Meters, B = String].tag("km", ?r)
end
"#;

/// The clauses that wrote the unreduced call, each refused at load: `Conv`'s carrier is fixed by
/// nothing at the call. Their goals are asked below as queries.
const UNREDUCED_CLAUSES: &[&str] = &[
    "  rule convTag(?r: Int64) :- ?s <=> \"km\", Conv.tag(?s, ?r)\n",
    "  rule convTagFails(?r: Int64) :- ?s <=> \"km\", Conv.tag(?s, ?r), 1 = 2\n",
    "  rule parked(?a) :- ?s <=> \"km\", ?c <=> Conv.tag(?s), anyInt(?b), anyInt(?c), ?a <=> ?b + 1, ?b <=> ?c + 1, ?c <=> 1\n",
    "  rule absent(1) :- ?s <=> \"km\", anyInt(?z), Int64.div(1, ?z) = Conv.tag(?s), ?z <=> 0\n",
];

/// `Conv.tag("km")`, as a query goal: it answers `Meters`' 3 (WI-20261122-CXR5B).
const TAG: &str = "wicynpe.Conv.tag(\"km\", ?r)";

/// The unreduced call, at an operand: its operation's one law declines at `"km"`. Not the goal
/// `opaque("km", ?r)`: the functional-relation view takes no operation a rule is written for
/// (`functional_relation_arity`), so that goal has no candidate and answers nothing, silently —
/// a gap older than 077 S3.5c, recorded there.
const UNREDUCED: &str = "?r <=> wicynpe.opaque(\"km\")";

fn kb() -> KnowledgeBase {
    crate::common::load_kb_with(SRC)
}

/// Resolve the conjunction `patterns`, built at run time: its solutions and the telemetry.
fn goals(kb: &mut KnowledgeBase, patterns: &[&str]) -> (Vec<Solution>, ResolveStats) {
    let goals = crate::common::run_time_goals(kb, patterns);
    kb.resolve_with_stats(&goals, &ResolveConfig::default()).expect("the query types")
}

fn rows(kb: &mut KnowledgeBase, rel: &str) -> Vec<(String, bool)> {
    crate::common::shown_rows(kb, &format!("wicynpe.{rel}"))
}

/// Resolve `wicynpe.<rel>(?r)`: its solutions and the search's telemetry.
fn resolve(kb: &mut KnowledgeBase, rel: &str) -> (Vec<Solution>, ResolveStats) {
    let goal = crate::common::query_pattern_term(kb, &format!("wicynpe.{rel}(?r)"));
    kb.resolve_typed_with_stats(&goal, &ResolveConfig::default())
}

/// How many goals the search of `wicynpe.<rel>(?r)` ASKED.
fn asked(kb: &mut KnowledgeBase, rel: &str) -> u64 {
    resolve(kb, rel).1.goals_asked
}

/// Does some residual goal of `sol` hold a call to `name`, at any depth?
fn residual_holds_call(kb: &KnowledgeBase, sol: &Solution, name: &str) -> bool {
    fn holds(kb: &KnowledgeBase, v: &Value, name: &str) -> bool {
        let ViewHead::Functor {
            functor, pos_arity, ..
        } = v.head(kb)
        else {
            return false;
        };
        kb.local_name_of(functor) == name
            || (0..pos_arity).any(|i| v.pos_arg(kb, i).is_some_and(|c| holds(kb, &c.to_value(), name)))
            || v.named_keys(kb)
                .into_iter()
                .any(|k| v.named_arg(kb, k).is_some_and(|c| holds(kb, &c.to_value(), name)))
    }
    sol.residual.iter().any(|g| holds(kb, g, name))
}

// ── the WI-938 hook: a call that did not run waits ────────────────────────────────────────

/// 35E14's `late`: `Colour.score(x, 3)` runs before the typed head's generator binds `x`. The
/// call is BLOCKED on `x`, is asked again once the generator binds it, and the clause
/// answers `blue`, definitely. Before: no solutions — the hook sent the call to candidate
/// selection, which has no clause for `score/2`.
#[test]
fn a_bodied_call_waits_for_its_argument() {
    let mut kb = kb();
    assert_eq!(rows(&mut kb, "late"), vec![("blue".to_string(), true)]);
}

/// 35E14's `unbound`: nothing ever binds `?v`, for the `fill` of `Int64` gives no values, so the call never runs and the answer is
/// CONDITIONAL, carrying the call in its residual — not "no solutions".
#[test]
fn a_call_that_never_gets_its_argument_is_a_conditional_answer() {
    let mut kb = kb();
    let (sols, stats) = resolve(&mut kb, "unbound");
    assert_eq!(sols.len(), 1, "one conditional answer");
    assert!(!sols[0].is_definite(), "the call never ran: the answer is conditional");
    assert!(residual_holds_call(&kb, &sols[0], "sign"), "the residual carries the call");
    assert!(
        sols[0].undecided.is_empty(),
        "a call waiting on a variable is BLOCKED, not undecided; got {:?}",
        sols[0].undecided
    );
    assert!(stats.errors.is_empty(), "nothing faulted; got {:?}", stats.errors);
}

/// PRVA2's row, the load-time half (WI-20261013-RYDNV): a clause that writes the call is
/// refused, each, naming the instance written at the call that would fix `A` (it named the
/// clause's `require[Conv[A = …]]`, which proposal 060.1 §5 removed). They loaded, and their
/// goals reached the run time as the rows below ask them.
///
/// MOVED by WI-20261122-CXR5B's tenth step (decision 1 of `docs/design/spec-carrier-set.md`): the
/// call fixes `B = String`, and the ONE provision there, `Meters`', gives what it leaves free, as
/// `rydnv`'s control over a `Conv` declaring `tag` alone answers 3 — the verdict does not depend
/// on whether `Conv` declares `conv`. So a clause writing the call loads, and answers `Meters`' 3;
/// it was refused, `A` read as the carrier because `conv` takes it first. The goal built at run
/// time was the unreduced one the rows below asked, typed by no load. Since 077 S3.5c it is typed
/// where it is asked, as the clause is, and answers 3 too.
#[test]
fn a_clause_writing_the_call_reads_a_off_the_one_provision() {
    let src = SRC.replace("\nend\n", &format!("\n{}end\n", UNREDUCED_CLAUSES.concat()));
    let errs = crate::common::load_errors_of(&src);
    assert!(errs.is_empty(), "the clauses load: {errs:#?}");
    let mut kb = crate::common::load_kb_with(&src);
    assert_eq!(crate::common::one_definite_int(&mut kb, "wicynpe.convTag"), Some(3));
    let mut plain = crate::common::load_kb_with(SRC);
    let (answers, faults) = crate::common::run_time_last_ints(&mut plain, TAG);
    assert_eq!(answers, [(Some(3), true)], "the goal built at run time: {faults:?}");
}

/// PRVA2's row, the run-time half: nothing runs `opaque("km")`, so the call is UNREDUCED — an
/// undecided residual that NAMES its cause, never an empty answer. Before: no solutions,
/// silently. (Asked of `Conv.tag("km")` until 077 S3.5c, which answers 3 now.)
#[test]
fn an_unreduced_call_is_an_undecided_residual_naming_its_cause() {
    let mut kb = kb();
    let (sols, _) = goals(&mut kb, &[UNREDUCED]);
    assert_eq!(sols.len(), 1, "one undecided answer; got {} solutions", sols.len());
    let sol = &sols[0];
    assert!(!sol.is_definite());
    let causes: Vec<UnknownCause> = sol.undecided.iter().map(|(_, c)| *c).collect();
    assert_eq!(causes, vec![UnknownCause::Unreduced], "the cause is named");
    assert!(residual_holds_call(&kb, sol, "opaque"), "the residual carries the call");
}

/// A PARKED goal keeps its place behind its siblings, so a sibling that fails still refutes
/// the clause: 0 answers, and the search is complete — a refutation, not an undecided answer.
/// Passes against the tree before this ticket too (the hook FAILED the goal); fails if a
/// parked goal residualizes on the spot instead of rotating. The sibling is `1 === 2`, written
/// when a goal built at run time had no type and its `=` was an equality no type reached, an
/// error (WI-20261105-CBRD2); the door types it since 077 S3.5c.
#[test]
fn a_failing_sibling_still_refutes_a_parked_goal() {
    let mut kb = kb();
    let (sols, stats) = goals(&mut kb, &[UNREDUCED, "1 === 2"]);
    assert!(sols.is_empty(), "`1 === 2` refutes the clause; got {} answers", sols.len());
    assert!(!stats.truncated, "and the search is complete: the answer is 0, definitely");
}

/// A `forall_impl` antecedent is a hypothesis about the call's VALUE, and the consequent's
/// call is stuck on the eigenvariable `c`: the hypothesis answers it, definitely, as candidate
/// selection answered it before the hook waited. Delayed regardless, it waits on a
/// call that can never run and the tautology comes back conditional.
#[test]
fn a_hypothesis_still_answers_a_stuck_call() {
    let mut kb = kb();
    assert_eq!(crate::common::one_definite_int(&mut kb, "wicynpe.hypo"), Some(1));
}

/// An UNREDUCED comparison is not parked while a call beside it still waits on a variable:
/// `Int64.div(1, ?z) = opaque("km")` is undecided until `?z` is bound — to `0` the division
/// is asked again and RAISES, and the clause has no answer: 0 answers, the raise marking the
/// answer set incomplete. Parked on the spot, it was never asked again and the clause came
/// back as one undecided answer naming the UNREDUCED call. The control: bound to `1`, the
/// comparison stays undecided. (Until the zero divisor's error was made to propagate,
/// WI-20260827-NFXPZ, the division had no value, ABSENT, and the clause was refuted with
/// the search complete.)
#[test]
fn a_call_waiting_beside_an_unreduced_one_is_asked_again() {
    let mut kb = kb();
    let absent = |z: &'static str| {
        [
            "wicynpe.anyInt(?z)",
            "anthill.prelude.Int64.div(1, ?z) = wicynpe.opaque(\"km\")",
            z,
        ]
    };
    let (sols, stats) = goals(&mut kb, &absent("?z <=> 0"));
    assert!(sols.is_empty(), "`div(1, 0)` has no value; got {} answers", sols.len());
    assert!(stats.truncated, "and the raise marks the answer set incomplete");
    let (sols, _) = goals(&mut kb, &absent("?z <=> 1"));
    let causes: Vec<Vec<UnknownCause>> = sols
        .iter()
        .map(|sol| sol.undecided.iter().map(|(_, c)| *c).collect())
        .collect();
    assert_eq!(causes, vec![vec![UnknownCause::Unreduced]]);
}

// ── a waiting goal is not asked again ─────────────────────────────────────────────────────

/// `Int64.gt(?z, 0)` waits on `?z`, which nothing binds, while its three siblings make
/// progress one at a time — each binds what the next one waits on. It is asked ONCE: the
/// difference between the clause with it and without it. Counted, not timed. Asked from
/// scratch on every turn, it was asked 4 times — once, then again after each sibling's
/// progress. The answers are the control: `chainBare` binds `?a = 3`, and `chain` is
/// conditional on `gt` too.
#[test]
fn a_suspended_goal_is_asked_once() {
    let mut kb = kb();
    // `fill(?z)` waits in both, as `?z` has no value (WI-20261221-KRBX3), and its cost is in both.
    let bare = crate::common::shown_rows(&mut kb, "wicynpe.chainBare");
    assert_eq!(bare, [("3".to_owned(), false)]);
    let (sols, _) = resolve(&mut kb, "chain");
    assert_eq!(sols.len(), 1);
    assert!(!sols[0].is_definite(), "`?z` is never bound");
    let with = asked(&mut kb, "chain");
    let without = asked(&mut kb, "chainBare");
    assert_eq!(with, without + 1, "asked {with} vs {without}: the waiting goal is asked once");
}

/// An UNREDUCED goal is never asked again — not even once a sibling binds a variable it
/// holds (`?c`): no binding makes an implementation reachable. Blocked on its variables
/// instead, it was asked a second time when `?c` was bound.
#[test]
fn a_parked_goal_is_never_asked_again() {
    let mut kb = kb();
    let bare = ["wicynpe.anyInt(?b)", "wicynpe.anyInt(?c)", "?a <=> ?b + 1", "?b <=> ?c + 1", "?c <=> 1"];
    let parked = ["?c <=> wicynpe.opaque(\"km\")", bare[0], bare[1], bare[2], bare[3], bare[4]];
    let (sols, _) = goals(&mut kb, &bare);
    assert_eq!(sols.len(), 1);
    assert!(sols[0].is_definite(), "without the parked goal the siblings answer");
    let (sols, _) = goals(&mut kb, &parked);
    assert_eq!(sols.len(), 1);
    let causes: Vec<UnknownCause> = sols[0].undecided.iter().map(|(_, c)| *c).collect();
    assert_eq!(causes, vec![UnknownCause::Unreduced]);
    let with = goals(&mut kb, &parked).1.goals_asked;
    let without = goals(&mut kb, &bare).1.goals_asked;
    assert_eq!(with, without + 1, "asked {with} vs {without}: the parked goal is asked once");
}

// ── CONTROLS ──────────────────────────────────────────────────────────────────────────────

/// The call's argument is bound before it runs: `blue`, before this ticket and after.
#[test]
fn control_a_call_whose_argument_is_bound_first() {
    let mut kb = kb();
    assert_eq!(rows(&mut kb, "early"), vec![("blue".to_string(), true)]);
}

/// `Colour.score(x) = 3` delayed through `=`'s own path before this ticket: `blue` either way.
#[test]
fn control_the_value_form_of_the_same_call() {
    let mut kb = kb();
    assert_eq!(rows(&mut kb, "lateEq"), vec![("blue".to_string(), true)]);
}

/// With the instance named, the call runs: `3` either way. Named on the call's receiver; it
/// was the clause's `require[Conv[A = Meters, B = String]]`, removed by proposal 060.1 §5.
#[test]
fn control_a_supplied_call_runs() {
    let mut kb = kb();
    assert_eq!(crate::common::one_definite_int(&mut kb, "wicynpe.convTagReq"), Some(3));
}
