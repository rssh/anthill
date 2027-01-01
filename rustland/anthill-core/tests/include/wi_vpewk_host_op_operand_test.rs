//! WI-20260826-VPEWK — A HOST-IMPLEMENTED OPERATION REDUCES IN A RULE BODY.
//!
//! Before this ticket a host-backed operation reduced in an OPERATION BODY and
//! nowhere in a RULE — neither at a goal nor at an operand — and the two headline
//! facts of the ticket that measured it were each half right:
//!
//!   * `:- Bool.and(true, true)` DID answer 1, so the ticket read the goal position
//!     as working. It answers through the CONNECTIVE reading, not a host call:
//!     `Bool.and` at goal arity 2 is position-directed to `anthill.kernel.and`
//!     (`kb/mod.rs`'s `POSITION_DIRECTED_BOOLEANS`) and resolved by `push_and`, which
//!     splices two GOALS into the frame. No host function runs. Measured: that row
//!     answers 1 with this ticket's change backed out.
//!   * `:- Bool.and(true, true) = true` answered NOTHING, which the ticket diagnosed
//!     as an OPERAND-vs-GOAL split. It is not that either. The separator is which
//!     REGISTRY holds the host function — see the two rows in
//!     `a_migrated_registration_is_visible_to_the_gate` below (named
//!     `a_hardcoded_registration_is_still_invisible_to_the_gate` until WI-880 migrated
//!     the eight it pinned; its rows now carry the flipped values).
//!
//! WHAT THE DEFECT ACTUALLY WAS. WI-20260822-J38JE widened the goal-side ENTRY gate
//! (`op_reducible_in_rule_body` = a body OR `is_interpreter_mapped_op`) so a host op
//! could take the WI-580/WI-938 relational view. But that view is IMPLEMENTED by
//! routing the goal to `eq(f(args), true)` — i.e. into the OPERAND path — and that
//! path still asked `reduce_op_value(.., dispatch_body_less: false)`, "a body and
//! nothing else". So J38JE's widening admitted host ops through a door that opened
//! onto a wall, and was INERT for every host op that is not one of the three
//! position-directed connectives. `String.contains` is the witness: it is
//! `operation_map`ped, so the widened entry gate accepts it, and it answered NOTHING
//! at BOTH positions until `reduce_op_value` gained its own host arm.
//!
//! CONTROLS — TWO SEPARABLE BACK-OUTS, because the change has two halves and one
//! back-out cannot measure both. Each was RUN, not reasoned about.
//!
//!   1. THE HOST ARM in `reduce_op_value` (`None if self.host_op_reducible_at_a_value(op)`),
//!      disabled as `None if false && …`. FAILS: `a_host_backed_bool_op_reduces_at_an_operand`
//!      (all three positive rows drop to 0), `a_mapped_host_op_answers_at_both_positions`
//!      (`goalT` AND `opT` both drop to 0 — the row that says the defect was never
//!      operand-vs-goal), `an_unground_host_operand_suspends_rather_than_answering`
//!      (`gnd` drops to 0), the `pure` row of the effect test, and
//!      `a_migrated_registration_is_visible_to_the_gate` — which, when this control was
//!      run, reached that file through its `has` CONTROL row alone (the mapped sibling
//!      that must answer), its other rows being about ops the arm never reached. Since
//!      WI-880 migrated those ops the whole test reaches the arm. Measured: 5 of the 6
//!      tests fail.
//!      PASSES EITHER WAY: `symbolic_algebra_at_an_operand_is_still_left_as_data`
//!      ALONE, and by design — every row in it pins what the arm must NOT reach, so
//!      there is nothing in it for a back-out to break. That is what makes it a
//!      control rather than a measurement.
//!   2. THE EFFECT CLAUSE inside `host_op_reducible_at_a_value`
//!      (`host_op_runs_in_rule_body`). Read as "empty only", as it was before
//!      WI-20260827-NFXPZ, it FAILS
//!      `a_host_op_runs_at_an_operand_behind_an_error_row_and_not_behind_a_clock_row`'s `fx`
//!      rows; the resolver's body-less arm made to take a host function (4DYR6's back-out)
//!      runs the `clk` row's `Clock` operation and fails it there. That test exists because
//!      the whole-arm back-out above cannot see this half at all.
//!
//! A third back-out, the host leg of `is_unreduced_op_call`, is measured at its own site
//! rather than here: without it the unground row answers `no solutions` (a decided FALSE)
//! instead of suspending, which `an_unground_host_operand_suspends_rather_than_answering`
//! catches on its `total` assertion and nothing else in the workspace does.

use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

/// DEFINITE solutions only — `.len()` counts FLOUNDERED ones too, and for a
/// CONDITION a suspension is the one answer that must not read as success. Same
/// counter, and the same reason, as `wi_j38je_boolean_goal_test`'s.
fn answers(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goal = crate::common::query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &ResolveConfig::default())
        .iter()
        .filter(|s| s.is_definite())
        .count()
}

/// TOTAL solutions, definite + floundered. Paired with [`answers`] it separates
/// "decided false" from "suspended", which is the whole of the unground row below.
fn total(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goal = crate::common::query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &ResolveConfig::default()).len()
}

/// The ticket's own table: a host-backed `Bool` operation at an OPERAND.
///
/// BOTH POLARITIES on every row, so each measures the COMPUTATION and not merely
/// that something reduced. A row that only asserted `and(true, true) = true` answers
/// 1 would pass equally if the arm reduced every call to `true`.
#[test]
fn a_host_backed_bool_op_reduces_at_an_operand() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewka\n  import anthill.prelude.{Bool}\n  \
         rule andT(1)  :- Bool.and(true, true) = true\n  \
         rule andF(1)  :- Bool.and(true, false) = true\n  \
         rule orT(1)   :- Bool.or(false, true) = true\n  \
         rule orF(1)   :- Bool.or(false, false) = true\n  \
         rule notT(1)  :- Bool.not(false) = true\n  \
         rule notF(1)  :- Bool.not(true) = true\nend\n",
    );
    for (pred, want) in [
        ("andT", 1),
        ("andF", 0),
        ("orT", 1),
        ("orF", 0),
        ("notT", 1),
        ("notF", 0),
    ] {
        assert_eq!(
            answers(&mut kb, &format!("vpewka.{pred}(1)")),
            want,
            "`{pred}`: a host-backed Bool op at an operand must DECIDE. Every row \
             here answered 0 before the `host_op_reducible_at_a_value` arm — including \
             the ones that must answer 0, which is why both polarities are asserted"
        );
    }
}

/// THE SYMBOLIC-ALGEBRA ROW, RE-READ BY WI-20260926-K4JGC.
///
/// It was the control that said the host gate is not "dispatch body-less ops too":
/// `reduce_op_value`'s `dispatch_body_less` flag kept `anthill.prelude.Set`'s `insert` /
/// `empty` as DATA at an operand, and two identical spellings compared equal. Proposal 068
/// §2.3 retired that reading on purpose: an operation application is a computation, the
/// flag is on for every evaluated call, and a body-less operation nothing provides is an
/// UNREDUCED call, so both comparisons are UNDECIDED. The row pins that, so a return to
/// comparing the terms as data (or a refutation) still shows. Since WI-20260926-QCJ0B `Set`
/// has a provider, `HashSet`, so the row reads `Bag`, a spec nothing provides, as `Set` was.
/// FAILS with K4JGC backed out: `same` holds, `diff` is refuted.
#[test]
fn symbolic_algebra_at_an_operand_is_still_left_as_data() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkb\n  import anthill.prelude.{Int64, Bool, Eq, PartialEq}\n  \
         sort Bag\n    sort T = ?\n    requires Eq[T]\n    \
         provides PartialEq[T = Self, eq = sameBag]\n    operation empty() -> Self\n    \
         operation add(b: Self, x: T) -> Self\n    operation sameBag(a: Self, b: Self) -> Bool\n  \
         end\n  \
         rule same(1) :- Bag.add(Bag[T = Int64].empty(), 1) = Bag.add(Bag[T = Int64].empty(), 1)\n  \
         rule diff(1) :- Bag.add(Bag[T = Int64].empty(), 1) = Bag.add(Bag[T = Int64].empty(), 2)\nend\n",
    );
    for rel in ["vpewkb.same", "vpewkb.diff"] {
        let rows = crate::common::query_unary(&mut kb, rel);
        assert!(
            rows.len() == 1 && !rows[0].1,
            "{rel}: one UNDECIDED row — an unreduced call is neither equal nor unequal; \
             got {rows:?}",
        );
    }
}

/// THE ROUTE J38JE OPENED, NOW REACHABLE. `String.contains` is `operation_map`ped
/// (`rustland/anthill-stl/anthill/string.anthill`), Bool-returning, rule-less and
/// effect-free — every clause `bare_bodied_bool_relation` asks — so J38JE's widened
/// entry gate admits it to the relational view. The view routes the goal to
/// `eq(f(args), true)`, so before this ticket the GOAL row answered nothing too.
///
/// This is the row that separates this ticket's diagnosis from the one the ticket
/// was filed with: it is not an operand-vs-goal split, because BOTH positions were
/// broken for this op and both are fixed by one arm in the operand path.
#[test]
fn a_mapped_host_op_answers_at_both_positions() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkc\n  import anthill.prelude.{String, Bool}\n  \
         rule goalT(1) :- String.contains(\"abc\", \"b\")\n  \
         rule goalF(1) :- String.contains(\"abc\", \"z\")\n  \
         rule opT(1)   :- String.contains(\"abc\", \"b\") = true\n  \
         rule opF(1)   :- String.contains(\"abc\", \"z\") = true\nend\n",
    );
    for (pred, want) in [("goalT", 1), ("goalF", 0), ("opT", 1), ("opF", 0)] {
        assert_eq!(
            answers(&mut kb, &format!("vpewkc.{pred}(1)")),
            want,
            "`{pred}`: a MAPPED host op decides at both positions. MEASURED with the \
             arm backed out: `goalT` and `opT` both answered 0, which is what says \
             J38JE's entry widening was inert without this"
        );
    }
}

/// AN UNGROUND OPERAND SUSPENDS. It does not answer, and it does not silently
/// vanish: the call residualizes (`bridge_op_to_eval` returns `None` on a non-ground
/// argument, and `unwrap_or(v)` puts the ORIGINAL call back), the `eq` delays, and
/// the search flounders. `total` sees the floundered solution, `answers` does not.
///
/// This is the WI-519 residual discipline, and it is the reason the host arm is safe
/// to admit at any depth: an argument the bridge cannot ground never produces a
/// confident wrong answer, only a suspension.
#[test]
fn an_unground_host_operand_suspends_rather_than_answering() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkd\n  import anthill.prelude.{String}\n  \
         rule ung(?s: String)  :- String.contains(?s, \"b\") = true\n  \
         rule gnd(1)   :- String.contains(\"abc\", \"b\") = true\nend\n",
    );
    assert_eq!(
        answers(&mut kb, "vpewkd.ung(?s)"),
        0,
        "an unground operand decides NOTHING — `=` is `PartialEq.eq`, a test that \
         never binds (§8.3), so `?s` is not solved for, and a `String`'s values are not listed"
    );
    assert!(
        total(&mut kb, "vpewkd.ung(?s)") > 0,
        "…and it SUSPENDS rather than failing: the floundered solution is present, \
         which is what distinguishes a delay from a decided `false`. This is the \
         half a `.len()`-based counter would have blessed as an answer"
    );
    assert_eq!(
        answers(&mut kb, "vpewkd.gnd(1)"),
        1,
        "CONTROL: the same call GROUND decides, so the row above measures \
         groundness and not a dead rule"
    );
}

/// THE UNSOUNDNESS THIS FILE PINNED IS GONE, AND WHAT REMAINS IS A SUSPENSION.
///
/// VPEWK wrote this test "to FAIL when either lands, which is the intent", and WI-880
/// landed the first: `String.concat` / `length` / `startsWith` / … are `operation_map`
/// entries now, so `op_is_interpretable` sees them and they reduce. The rows below are
/// the SAME rows with the flipped values, kept rather than deleted because the pairing
/// is what says which of the two remainders moved.
///
/// WHAT THE ROW USED TO SAY, and it was the whole reason WI-880 was a correctness item:
/// WI-884 split the host surface in two, `String.contains` named by an `operation_map`
/// clause and `String.concat` registered by hardcoded qualified name in
/// `eval/builtins.rs`. `is_unreduced_op_call` did not recognize the hardcoded half, so
/// `eq` compared the CALL to `"ab"` STRUCTURALLY and committed — `String.concat("a","b")
/// = "ab"` was DECIDED FALSE, and `not(…)` over it answered **1 DEFINITE**, a positive
/// answer out of a call that never ran. The WI-738 soundness floor, missing for this
/// class. MEASURED both ways here: `cat` 0 -> 1, `ncat` 1 -> 0, `len` 0 -> 1.
///
/// WHAT IS STILL NOT REDUCED — A HOST CALL NESTED IN A HOST CALL'S ARGUMENT.
/// `reduce_op_value` σ-walks each argument to a `Value` but does not REDUCE an argument
/// that is itself an op-call, so the bridge sees a `Value::Node` and its ground check
/// declines. (A host call nested in a BODIED op's body DOES reduce — that path recurses
/// through `reduce_op_value` at `depth + 1` — which is the `deep` row.) This one is a
/// SUSPENSION and always was: the residual is present (`total > 0`) and its negation
/// suspends too, which is why every row asserts `total` beside `answers` — the two
/// remainders were never the same kind, and an earlier draft of this doc said they were.
///
/// `has` IS STILL THE CONTROL and now passes for a reason it shares with its siblings
/// rather than against them: it was the MAPPED sibling that answered while the hardcoded
/// ones did not, and the separator it isolated — the REGISTRY, not the sort, not the
/// position — is exactly what WI-880 removed by putting the whole surface in one
/// registry. It keeps its row so a REGRESSION that un-migrated the eight would show up
/// as the old split rather than as a uniform failure.
#[test]
fn a_migrated_registration_is_visible_to_the_gate() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewke\n  import anthill.prelude.{Bool, String, Int64}\n  \
         operation inner() -> Bool = Bool.or(false, true)\n  \
         rule cat(1)   :- String.concat(\"a\", \"b\") = \"ab\"\n  \
         rule ncat(1)  :- not(String.concat(\"a\", \"b\") = \"ab\")\n  \
         rule len(1)   :- String.length(\"abc\") = 3\n  \
         rule has(1)   :- String.contains(\"abc\", \"b\") = true\n  \
         rule nest(1)  :- Bool.and(Bool.not(false), true) = true\n  \
         rule deep(1)  :- inner() = true\nend\n",
    );
    assert_eq!(
        answers(&mut kb, "vpewke.cat(1)"),
        1,
        "`String.concat` rides an `operation_map` clause since WI-880, so \
         `is_interpreter_mapped_op` sees it and the call REDUCES. It answered 0 under \
         WI-884's split — back the eight mappings out and this returns to 0"
    );
    assert_eq!(
        total(&mut kb, "vpewke.cat(1)"),
        1,
        "…the one answer is DEFINITE, with no residual beside it. The pairing is what \
         separates 'reduced and true' from 'suspended', which `answers` alone cannot"
    );
    assert_eq!(
        answers(&mut kb, "vpewke.ncat(1)"),
        0,
        "AND THE UNSOUNDNESS IS GONE. This row answered 1 DEFINITE — a positive answer \
         out of a call that never ran, because `eq` compared the un-reduced CALL to \
         \"ab\" structurally and committed. The call runs now, so its negation is false"
    );
    assert_eq!(
        answers(&mut kb, "vpewke.len(1)"),
        1,
        "…and so does `String.length`, the second of the migrated eight"
    );
    assert_eq!(
        answers(&mut kb, "vpewke.has(1)"),
        1,
        "CONTROL, and the row that makes the two above mean something: the MAPPED \
         sibling in the same file answers. The separator is the registry, not the \
         sort, not the position, and not `String`"
    );
    // WI-880 CLOSED THIS ROW, and it is the one this file said would stay open.
    //
    // It answered 0 with a residual — VPEWK's documented remainder: "`reduce_op_value`
    // σ-walks each argument to a `Value` but does not REDUCE an argument that is itself
    // an op-call, so the bridge sees a `Value::Node` and its ground check declines."
    // Sound but incomplete.
    //
    // WI-880 made it reduce, and NOT as a widening for its own sake: migrating the
    // reflection surface turned that incompleteness into a WRONG ANSWER, because an
    // un-reduced call IS a term, so a `Term`-typed parameter passed the ground check and
    // the host function ran ON THE CALL. Measured, `:- term_as_int(as_term(7)) = none()`
    // answered 1 DEFINITE where the true value is `some(7)`. `reduce_op_value` now
    // reduces a HOST callee's arguments before bridging, which fixes that and closes
    // this row as a side effect — `and(not(false), true)` really is `true`.
    assert_eq!(
        answers(&mut kb, "vpewke.nest(1)"),
        1,
        "a host call in a host call's ARGUMENT REDUCES since WI-880 — `reduce_op_value` \
         reduces a host callee's arguments before the bridge, so the ground check has a \
         value to accept. It answered 0-with-a-residual before"
    );
    assert_eq!(
        total(&mut kb, "vpewke.nest(1)"),
        1,
        "…definitely, with no residual beside it. `answers` alone cannot tell a \
         reduction from a suspension, which is why both are asserted"
    );
    assert_eq!(
        answers(&mut kb, "vpewke.deep(1)"),
        1,
        "CONTROL: the same nesting through a BODIED op always did reduce — \
         `reduce_op_value` recurses over the folded body at `depth + 1`. It passes \
         EITHER WAY and is here to show the row above was about the ARGUMENT path \
         specifically, which is the path WI-880 changed"
    );
}

/// A HOST function runs at a rule-body operand only where its declared row lets it: each
/// member `Error`, or none (`host_op_runs_in_rule_body`). A host function is opaque Rust that
/// simply runs, so a state effect it declares it performs, and its row is the only thing
/// between a rule body and that effect; `Error` it RETURNS, and the bridge reports what it
/// returns as it reports a raise in a body.
///
/// THE FIXTURE MAPS THE OPERATIONS TO THE SAME HOST FUNCTION, so the ONLY difference between
/// the rows is the `effects` row. A fixture that gave them different host functions would
/// confound "the effect row was read" with "that function behaves differently". MEASURED
/// before the effect clause existed: every row answered 1 — the row was inert.
///
/// `Error` RUNS since WI-20260827-NFXPZ (user, 2026-08-27: "error effect we can allow";
/// 2026-10-23: the error propagates). Before, the `effects {Error}` row did not run either and
/// this row asserted 0 for it. Both polarities: the host function's answer decides the
/// comparison, and a `not(…)` over a false one holds.
#[test]
fn a_host_op_runs_at_an_operand_behind_an_error_row_and_not_behind_a_clock_row() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkf\n  import anthill.prelude.{String, Clock}\n  \
         sort MyS\n    \
           operation trimIt(s: String) -> String @[host_implemented]\n    \
           operation trimFx(s: String) -> String\n      effects {Error} @[host_implemented]\n    \
           operation trimClk(s: String) -> String\n      effects {Clock} @[host_implemented]\n  end\n  \
         provides MyS language rust\n    artifact \"scratch\"\n    \
           carrier { MyS: \"String\" }\n    \
           operation_map {\n      trimIt: \"string_trim\",\n      trimFx: \"string_trim\",\n      trimClk: \"string_trim\"\n    }\n  end\n  \
         rule pure(1) :- MyS.trimIt(\"  a  \") = \"a\"\n  \
         rule fx(1)   :- MyS.trimFx(\"  a  \") = \"a\"\n  \
         rule fxNo(1) :- MyS.trimFx(\"  b  \") = \"a\"\n  \
         rule fxNot(1) :- not(MyS.trimFx(\"  b  \") = \"a\")\nend\n",
    );
    assert_eq!(
        answers(&mut kb, "vpewkf.pure(1)"),
        1,
        "CONTROL: the PURE operation runs its host function at an operand. Without \
         this row the ones below would pass on a fixture that simply never worked"
    );
    assert_eq!(
        answers(&mut kb, "vpewkf.fx(1)"),
        1,
        "the SAME host function behind `effects {{Error}}` runs"
    );
    assert_eq!(
        (answers(&mut kb, "vpewkf.fxNo(1)"), total(&mut kb, "vpewkf.fxNo(1)")),
        (0, 0),
        "…its answer decides the comparison: a wrong one is DECIDED false"
    );
    assert_eq!(answers(&mut kb, "vpewkf.fxNot(1)"), 1, "…and `not` over it holds");
    // Written in a rule body the call is refused at load (WI-20261013-R1W5A), and written in
    // a query where the query is read since 077 S3.5c item 6, a query typed as a rule body is.
    // The query was the goal no typer sees before, one conditional answer with the call left
    // unreduced. A host function has no function-value form, so no goal built at run time
    // carries it either.
    let refusals =
        crate::common::query_pattern_refusals(&mut kb, "vpewkf.MyS.trimClk(\"  a  \") = \"a\"");
    assert!(
        refusals.iter().any(|r| r.contains("the call `vpewkf.MyS.trimClk`")
            && r.contains("performs `Clock`, and a rule body performs no effect")),
        "behind `effects {{Clock}}` the call is refused where the query is read: {refusals:?}"
    );
}

/// ONE EQUATION MUST NOT HAVE TWO VERDICTS DEPENDING ON OPERAND ORDER.
///
/// Found by /code-review on this ticket's own diff, and the whole workspace was green
/// with the defect in — nothing else covers it. `is_unreduced_op_call` gained a HOST leg
/// (right for the DELAY question `eq` asks) and `op_call_as_occ`'s `Value::Node` arm
/// DELEGATES to that predicate to pick `unfold_eq_operand`'s case-split SUBJECT — a
/// different question, which needs a body to unfold. So a host operand was chosen as the
/// subject, `folded_call_match` bailed at its own `op_has_runnable_body`, and the whole
/// unfold returned `None`, ABANDONING the split the OTHER operand would have served.
/// Literally the WI-1040 defect that arm's own comment records, reached one door over.
///
/// MEASURED with the guard removed from that arm:
///   `String.contains(..) = Colour.isRed(?c)`  →  1 solution, CONDITIONAL
///   `Colour.isRed(?c) = String.contains(..)`  →  1 solution, DEFINITE
/// The asymmetry IS the bug: `eq` is symmetric, so the two rows must agree.
#[test]
fn an_eq_between_a_host_call_and_a_bodied_call_does_not_depend_on_operand_order() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkg\n  import anthill.prelude.{String, Bool}\n  \
         sort Colour\n    entity red\n    entity green\n    \
           operation isRed(c: Colour) -> Bool =\n      match c\n        \
             case red() -> true\n        case green() -> false\n  end\n  \
         rule hostFirst(?c: Colour)   :- String.contains(\"abc\", \"b\") = Colour.isRed(?c)\n  \
         rule bodiedFirst(?c: Colour) :- Colour.isRed(?c) = String.contains(\"abc\", \"b\")\nend\n",
    );
    let (hf, bf) = (
        answers(&mut kb, "vpewkg.hostFirst(?c)"),
        answers(&mut kb, "vpewkg.bodiedFirst(?c)"),
    );
    assert_eq!(
        hf, bf,
        "`eq` is SYMMETRIC: writing the host call first must not change the verdict. \
         Asserted as an EQUALITY rather than against a literal, because what is wrong \
         when this fails is the DISAGREEMENT — pinning either side to a number would \
         also fail if both moved together for an unrelated reason, and would say the \
         wrong thing about why"
    );
    assert_eq!(
        hf, 1,
        "…and both DECIDE rather than both suspending, which is what says the rows \
         agree because the unfold ran and not because it was abandoned twice"
    );
}

/// THE ARITY+1 VIEW RUNS A HOST OP — `String.length("abc", ?n)` binds `?n = 3`, the
/// neighbouring shape this ticket's description set aside ("a different route") and
/// nothing then covered. Found reviewing proposal 068 (WI-20260926-ACG10).
///
/// `functional_relation_arity` still gated on "has a body" on a negative ZJZS7 recorded
/// before this ticket opened the operand path it routes into (`unify(?r, f(args))`), so
/// the negative had expired and the goal fell through to ordinary candidate selection:
/// no clause of `length/2`, NO SOLUTIONS, silently — while `?n <=> String.length("abc")`
/// one spelling over answered 3, and `not(String.length("abc", 3))` proved a falsehood.
///
/// BACK-OUT, RUN (each row measured, not only the first assertion): the gate restored to
/// `self.op_body_node(f).is_none()`. FAILS: `len` (`[]`), `up` (`[]`), `len3` (0), `nlen`
/// (1 — the NAF falsehood), `pure` (`[]`). PASSES EITHER WAY, by design: `len4` (decided
/// false both ways — with the gate closed there is no clause; with it open the call runs
/// and `3 ≠ 4`), `bound` (the `<=>` spelling never read this gate — it shows the two
/// spellings now AGREE), and `fx`, which the effect clause keeps out whichever way this
/// gate reads: `effect_row_admits_relational_view` admits a parametric row only for a
/// BODIED op and a concrete row never, so a host op's declared row is read strictly.
/// `pure` is what makes `fx` mean something — same host function, no row, and it binds.
#[test]
fn the_arity_plus_one_view_runs_a_host_op() {
    let mut kb = crate::common::load_kb_with(
        "namespace vpewkr\n  import anthill.prelude.{String, Int64, Clock}\n  \
         sort MyS\n    \
           operation trimIt(s: String) -> String @[host_implemented]\n    \
           operation trimFx(s: String) -> String\n      effects {Error} @[host_implemented]\n    \
           operation trimClk(s: String) -> String\n      effects {Clock} @[host_implemented]\n  end\n  \
         provides MyS language rust\n    artifact \"scratch\"\n    \
           carrier { MyS: \"String\" }\n    \
           operation_map {\n      trimIt: \"string_trim\",\n      trimFx: \"string_trim\",\n      trimClk: \"string_trim\"\n    }\n  end\n  \
         rule len(?n: Int64)   :- String.length(\"abc\", ?n)\n  \
         rule up(?r: String)    :- String.toUpper(\"abc\", ?r)\n  \
         rule bound(?n: Int64) :- ?n <=> String.length(\"abc\")\n  \
         rule len3(1)   :- String.length(\"abc\", 3)\n  \
         rule len4(1)   :- String.length(\"abc\", 4)\n  \
         rule nlen(1)   :- not(String.length(\"abc\", 3))\n  \
         rule pure(?r: String)  :- MyS.trimIt(\"  a  \", ?r)\n  \
         rule fx(?r: String)    :- MyS.trimFx(\"  a  \", ?r)\nend\n",
    );
    use anthill_core::eval::Value;
    use crate::common::definite_unary;
    let len = definite_unary(&mut kb, "vpewkr.len");
    assert!(
        matches!(len.as_slice(), [Value::Int(3)]),
        "the arity+1 view BINDS the host op's result; got {len:?}"
    );
    let up = definite_unary(&mut kb, "vpewkr.up");
    assert!(
        matches!(up.as_slice(), [Value::Str(s)] if s == "ABC"),
        "…for a String-valued host op too; got {up:?}"
    );
    let bound = definite_unary(&mut kb, "vpewkr.bound");
    assert!(
        matches!(bound.as_slice(), [Value::Int(3)]),
        "CONTROL: the `<=>` spelling answered 3 before and after — the row above now \
         AGREES with it; got {bound:?}"
    );
    assert_eq!(answers(&mut kb, "vpewkr.len3(1)"), 1, "a bound result column is CHECKED");
    assert_eq!(
        (answers(&mut kb, "vpewkr.len4(1)"), total(&mut kb, "vpewkr.len4(1)")),
        (0, 0),
        "…and a wrong one is DECIDED false, not suspended"
    );
    assert_eq!(
        answers(&mut kb, "vpewkr.nlen(1)"),
        0,
        "THE UNSOUNDNESS: with the view closed the goal had no clause, so NAF proved \
         `not(String.length(\"abc\", 3))` — a falsehood"
    );
    let pure = definite_unary(&mut kb, "vpewkr.pure");
    assert!(
        matches!(pure.as_slice(), [Value::Str(s)] if s == "a"),
        "CONTROL for `fx`: the same host function with no effect row binds; got {pure:?}"
    );
    let fx = definite_unary(&mut kb, "vpewkr.fx");
    assert!(
        matches!(fx.as_slice(), [Value::Str(s)] if s == "a"),
        "…and behind `effects {{Error}}` it binds too (WI-20260827-NFXPZ); got {fx:?}"
    );
    // Written in a rule body the goal is refused at load (WI-20261013-R1W5A), and written in
    // a query where the query is read since 077 S3.5c item 6. It was the goal no typer sees,
    // one undecided answer, the host function not run at arity+1.
    let refusals = crate::common::query_pattern_refusals(&mut kb, "vpewkr.MyS.trimClk(\"  a  \", ?r)");
    assert!(
        refusals.iter().any(|r| r.contains("the call `vpewkr.MyS.trimClk`")
            && r.contains("performs `Clock`, and a rule body performs no effect")),
        "…while behind `effects {{Clock}}` the goal is refused where the query is read: {refusals:?}"
    );
}
