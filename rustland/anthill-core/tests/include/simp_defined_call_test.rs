//! A `@[simp]` equation rewrites a call at load, where it is proved to apply
//! (kernel-language §5.3). One not proved to apply — refuted, or not decided where the call
//! is written — is not applied, and that is no error of the equation's: the call stays a
//! call of its operation, held to what holds any call. Two refusals follow.
//!
//! - A call of an operation with no body that no equation rewrote, where eval would run it
//!   (`TypeError::CallOfOperationWithoutBody`), whatever kept each equation from applying.
//!   Such a call loaded clean and died `OperationBodyMissing` (MEASURED at 688b13c0d for
//!   `keep(true, false)`, `keep(x, x)` at a type parameter, `double(5)` and `neg(y)`). A
//!   call of an operation a provider supplies is held to its provider instead.
//! - A call an equation still applies to after the load's limit of rewrites
//!   (`TypeError::SimpRewriteLimit`), wherever the typer fires. The limit is an option of
//!   the load (`LoadOptions::simp_limit`, default 100; `--simp-limit` on the CLI), and the
//!   resolver's rewriting reads the same one.
//!
//! The first is judged on the STORED tree (`typing::simp_calls_left`), so what eval does
//! not run is not held to it: a contract's comparisons, an in-body proof's goal, a default
//! where it is declared, and a rule body.
//!
//! An equation that applies is applied wherever the typer fires, from its right-hand side
//! as written, one that calls through its bound's requirement too
//! (`double(?x: Summable.T) <=> Summable.plus(?x, ?x)`): in an operation body as in a rule
//! body, and in a load after the equation's. The resolver's rewriting splices a copy with
//! that call woven to read the requirement's dictionary (`KnowledgeBase::
//! rule_equation_resolver_rhs_node`).
//!
//! BACK-OUTS, MEASURED — each names the rows that fail; every other row passes.
//! (1) The walk's two calls removed (`check_operation_bodies`, `check_constant_bodies`):
//! the five rows the walk refuses at fail, each program loading clean.
//! (2) The walk entering a proof's `conclude`:
//! `the_calls_eval_does_not_run_are_not_held_to_it`.
//! (3) The typer splicing the resolver's copy of the right-hand side (`instantiate_rhs`
//! reading `rule_equation_resolver_rhs_node`):
//! `an_equation_calling_through_its_bounds_requirement_rewrites_an_operation_body` and
//! `a_later_loads_calls_are_rewritten_as_the_same_loads_are`, each load refused at the call,
//! "expected surface expression, got bottom / post-elaboration form".
//! (4) The weave replacing the written right-hand side, as it did
//! (`set_rule_equation_woven_rhs_node`): the same two rows, refused the same way.
//! (5) The typer stopping at its limit, as it did (`fire_simp` asked only while fuel
//! remains): `a_rewrite_chain_that_does_not_end_is_refused_where_the_typer_fires`, whose
//! first program is refused as a call of an operation with no body and whose other two
//! load (each of the three loaded by the CLI under the back-out); and
//! `the_limit_is_an_option_of_the_load` and `a_layer_is_loaded_at_the_runs_limit`, each
//! chain at 60 refused as a call of an operation with no body.
//! (6) The span read off the refused call, not its written site:
//! `a_call_an_equation_wrote_is_located_at_the_call_it_rewrote`.
//! (7) The typer's fuel the default again (`expr.rs`): `the_limit_is_an_option_of_the_load`
//! and `a_layer_is_loaded_at_the_runs_limit`, each loading at 60; since 077 S3.5c item 5,
//! `simplify_rewrites_as_far_as_the_loads_limit`, not refused at 60 (MEASURED 2026-12-06); and
//! `anthill-cli`'s `simp_limit_flag_test`, every row refused at 151.
//! (8) The refusal naming the default (`fire_refusal_error`): the same two rows, each
//! refusal at 60 naming 100. The CLI's rows pass, by design: they read the default's.
//! (9) The load not keeping its option (`load_phase_inner`): the three rows of the limit as
//! an option, each at 60, and every row of the CLI's. `goal_rewrite_stops_at_the_kbs_limit`
//! passes, by design: it sets the KB's limit itself.
//! (10) `KnowledgeBase::simplify` at the default:
//! `simplify_rewrites_as_far_as_the_loads_limit`, at 60 — while `simplify` rewrote its term
//! untyped. Since 077 S3.5c item 5 it types the term first, and the typer rewrites the chain
//! at the load's limit or refuses it, so its own rewriter has nothing left to stop: this row
//! fails under (7) and (9) instead, and passes (10), by design (MEASURED 2026-12-06: (10) fails
//! no row of this file).
//! (11) The resolver's rewrite of a goal at the default: `resolve.rs`'s unit test
//! `goal_rewrite_stops_at_the_kbs_limit`, at 60. The rows here pass.
//! (12) A layer loaded with the default options (`KB.loaded`):
//! `a_layer_is_loaded_at_the_runs_limit`, at 60.
//! (13) The resolver splicing the written right-hand side (`instantiate_rhs_verbatim`, and
//! `resolve.rs`'s term path, reading `rule_equation_rhs_node`):
//! `wi582_typed_rule_pattern_test::a_typed_equation_calling_through_its_requirement_rewrites_at_both_sites`
//! and `wi_8dxvk_provider_representation_test::equation_rhs_uses_the_carriers_separate_dictionary`,
//! each `OperationBodyMissing` where the call the resolver wrote runs. The rows here pass.
//! (14) A later load weaving an equation again (`install_rule_provider_dictionaries`' check
//! of `rule_equation_rhs_is_woven` removed): no row fails, by design — it builds the same
//! copy.
//! (15) The dot-rule site stopping at its limit, as it did (`fuel > 0` on
//! `try_fire_dot_rule`, and its refusal at 0 removed):
//! `a_dot_rule_chain_that_does_not_end_is_refused`, refused instead at the dot left after
//! the limit, "no such member (dot dispatch)", which names no rule and no limit.

use anthill_core::eval;
use anthill_core::kb::load;
use anthill_core::kb::term::{Literal, Term, TermId};
use anthill_core::kb::KnowledgeBase;
use smallvec::SmallVec;
use std::num::NonZeroUsize;

/// The operations the rows call, each defined by its equations alone. `body` is the
/// row's own text, in the namespace, from line 25.
fn program(body: &str) -> String {
    format!(
        r#"
namespace test.simpcall
  import anthill.prelude.{{Int64, Bool, Eq}}
  import anthill.prelude.PartialOrd.{{lt}}

  sort Summable
    sort T = ?
    requires Eq[T]
    operation plus(a: T, b: T) -> T
  end

  operation keep[A](x: A, y: A) -> A
  rule keepIt: keep(?x: Summable.T, ?y) <=> ?x @[simp]

  operation neg(x: Int64) -> Int64
  rule negIt: neg(?x) <=> 0 :- lt(?x, 0) @[simp]

  operation sign(x: Int64) -> Int64
  rule signZero: sign(0) <=> 0 @[simp]
  rule signNeg: sign(?x) <=> -1 :- lt(?x, 0) @[simp]

  operation double[A](x: A) -> A
  rule doubleIt: double(?x: Summable.T) <=> Summable.plus(?x, ?x) @[simp]

{body}
end

namespace anthill.prelude.Int64
  import test.simpcall.Summable
  provides Summable[T = Int64]
  operation plus(a: Int64, b: Int64) -> Int64 = a + b
end
"#
    )
}

/// The labels of the template's equations.
const LABELS: [&str; 5] = ["keepIt", "negIt", "signZero", "signNeg", "doubleIt"];

/// The load's one refusal, for a program with one refused call.
fn the_refusal(body: &str) -> String {
    let errors = crate::common::load_errors_of(&program(body));
    assert_eq!(errors.len(), 1, "one refusal, of the call; got {errors:#?}");
    errors.into_iter().next().unwrap()
}

/// Asserts `refusal` is of a call of `op`, an operation with no body.
fn assert_without_body(refusal: &str, op: &str) {
    assert!(
        refusal.contains(&format!(
            "`test.simpcall.{op}` has no body, and no `@[simp]` equation of it rewrote this call."
        )),
        "the refusal is of a call of `{op}`, which has no body: {refusal}",
    );
}

/// Runs the operation `op` of the row's `Driver` sort.
fn run(interp: &mut eval::Interpreter, op: &str) -> Result<eval::Value, String> {
    interp
        .call(&format!("test.simpcall.Driver.{op}"), &eval::HostValue::all(&[]))
        .map(|h| h.value)
        .map_err(|e| format!("{e:?}"))
}

/// Runs the operation `op` of the row's `Driver` sort, to an `Int64`.
fn run_int(interp: &mut eval::Interpreter, op: &str) -> Result<i64, String> {
    match run(interp, op)? {
        eval::Value::Int(n) => Ok(n),
        other => Err(format!("not an Int64: {other:?}")),
    }
}

/// An equation not proved to apply is not applied, whatever kept it: a bound refuted
/// (`keep(true, false)`) or not decided at a type parameter (`keep(x, x)`), a guard not
/// decided (`neg(y)`) or refuted (`neg(1)`), a left-hand side that does not match beside a
/// guard not decided (`sign(y)`). The call is a call of an operation with no body, and the
/// refusal says so; it blames no equation. `double(true)`: `doubleIt`'s bound `Bool` is
/// refuted, so the equation does not apply.
#[test]
fn a_call_no_equation_applies_to_is_a_call_of_an_operation_without_a_body() {
    for (body, op) in [
        ("  operation kBool() -> Bool = keep(true, false)", "keep"),
        ("  operation kGen[A](x: A) -> A = keep(x, x)", "keep"),
        ("  operation g(y: Int64) -> Int64 = neg(y)", "neg"),
        ("  operation g1() -> Int64 = neg(1)", "neg"),
        ("  operation s(y: Int64) -> Int64 = sign(y)", "sign"),
        ("  operation dTrue() -> Bool = double(true)", "double"),
    ] {
        let refusal = the_refusal(body);
        assert_without_body(&refusal, op);
        assert!(
            !LABELS.iter().any(|label| refusal.contains(label)),
            "no equation is named for `{body}`: {refusal}",
        );
    }
}

/// An equation whose right-hand side calls through its bound's requirement
/// (`Summable.plus(?x, ?x)` under `?x: Summable.T`) rewrites a call in an operation body.
/// The typer splices the right-hand side as written and types it at the call, so
/// `double(5)` is `Summable.plus(5, 5)`, `Int64`'s `plus`: 10. So does one over an operation
/// with a body: `dbl(5)` is 10, where its body answers 5. CONTROL: `dbl(true)`, which the
/// equation does not apply to (`Bool` provides no `Summable`), runs its body. BACK-OUTS
/// (3) and (4) fail this row.
#[test]
fn an_equation_calling_through_its_bounds_requirement_rewrites_an_operation_body() {
    let mut interp = crate::common::interp_for(&program(
        "  operation dbl[A](x: A) -> A = x
  rule dblIt: dbl(?x: Summable.T) <=> Summable.plus(?x, ?x) @[simp]
  sort Driver
    operation d() -> Int64 = double(5)
    operation d2() -> Int64 = dbl(5)
    operation dTrue() -> Bool = dbl(true)
  end",
    ));
    assert_eq!(run_int(&mut interp, "d"), Ok(10), "`double(5)` is `Summable.plus(5, 5)`");
    assert_eq!(run_int(&mut interp, "d2"), Ok(10), "`dbl(5)` is rewritten: its body is not run");
    let ran = run(&mut interp, "dTrue");
    assert!(matches!(ran, Ok(eval::Value::Bool(true))), "`dbl(true)` runs its body: {ran:?}");
}

/// The equation in one load and its calls in a later one, as a library's equation and a
/// program's calls are. The earlier load wove the equation's right-hand side for the
/// resolver, and the typer splices the written one in every load: the later load's rule
/// body and operation body are rewritten as the same load's are, 10 each. BACK-OUTS (3) and
/// (4) fail this row.
#[test]
fn a_later_loads_calls_are_rewritten_as_the_same_loads_are() {
    let mut kb = crate::common::load_kb_with(&program(""));
    crate::common::expect_loaded(crate::common::load_in_a_later_call(
        &mut kb,
        r#"
namespace test.simpcall.later
  import anthill.prelude.Int64
  import test.simpcall.{double}

  rule viaGoal(?v) :- ?v <=> double(5)

  sort Driver
    operation d() -> Int64 = double(5)
  end
end
"#,
        load::LoadOptions::default(),
    ));
    let answers = crate::common::query_unary(&mut kb, "test.simpcall.later.viaGoal");
    assert!(
        matches!(answers.as_slice(), [(eval::Value::Int(10), true)]),
        "the later rule body's `double(5)` answers 10: got {answers:?}",
    );
    let mut interp = interp_over(kb);
    let ran = interp
        .call("test.simpcall.later.Driver.d", &eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(
        matches!(ran, Ok(eval::Value::Int(10))),
        "the later operation body's `double(5)` runs to 10: got {ran:?}",
    );
}

/// A chain of rewrites that does not end: the equation still applies where the chain spent
/// the load's limit, the default here, and an equation that applies is applied at load.
/// Refused where the typer fires, at the call the author wrote — for an operation with no
/// body or with one, and in a rule body as in an operation's. BACK-OUT (5): the first
/// program is refused as a call of an operation with no body, and the other two load.
#[test]
fn a_rewrite_chain_that_does_not_end_is_refused_where_the_typer_fires() {
    let spin = |body: &str, call: &str| {
        format!("  operation spin(x: Int64) -> Int64{body}\n  rule spinIt: spin(?x) <=> spin(?x) @[simp]\n{call}")
    };
    for program in [
        spin("", "  operation sp() -> Int64 = spin(1)"),
        spin(" = x", "  operation sp() -> Int64 = spin(1)"),
        spin(" = x", "  rule viaSpin(?v: Int64) :- ?v = spin(1)"),
    ] {
        let refusal = the_refusal(&program);
        assert!(refusal.starts_with("27:"), "located at the call written in line 27: {refusal}");
        assert!(
            refusal.contains(
                "the `@[simp]` equation `test.simpcall.spinIt` at 26:16 applies to this call of \
                 `test.simpcall.spin`, which equations had already rewritten 100 times, the \
                 limit. An equation that applies is applied at load. Make the equations end \
                 sooner, take `@[simp]` off one that undoes another, or raise the limit \
                 (`--simp-limit`)"
            ),
            "the refusal names the equation and the limit, for\n{program}\n{refusal}",
        );
    }
}

/// CONTROL: the calls the equations rewrite load, and run to the equations' answers.
#[test]
fn calls_the_equations_rewrite_load_and_run() {
    let mut interp = crate::common::interp_for(&program(
        "  sort Driver
    operation kept() -> Int64 = keep(5, 7)
    operation negOne() -> Int64 = neg(-1)
    operation signOfZero() -> Int64 = sign(0)
    operation signOfMinus() -> Int64 = sign(-3)
  end",
    ));
    assert_eq!(run_int(&mut interp, "kept"), Ok(5), "`keep(5, 7)`");
    assert_eq!(run_int(&mut interp, "negOne"), Ok(0), "`neg(-1)`: the guard holds");
    assert_eq!(run_int(&mut interp, "signOfZero"), Ok(0), "`sign(0)`: `signZero`");
    assert_eq!(run_int(&mut interp, "signOfMinus"), Ok(-1), "`sign(-3)`: `signNeg`");
}

/// CONTROL: a call of an operation a provider supplies is held to its provider, not refused
/// as a call of one with no body. `Negatable.negate(y)`, which `negateIt` does not apply
/// to, needs `Int64`'s provider of `Negatable`, and there is none. An equation over a
/// member is a law of its sort, so it applies only where the carrier provides the sort:
/// `Negatable.negate(-1)` is refused the same way. Passes with the walk removed, by design:
/// the call's typing stops at the provider.
#[test]
fn a_call_of_a_provided_operation_is_held_to_its_provider() {
    for call in ["Negatable.negate(y)", "Negatable.negate(-1)"] {
        let refusal = the_refusal(&format!(
            "  sort Negatable
    sort T = ?
    operation negate(x: T) -> T
  end
  rule negateIt: Negatable.negate(?x) <=> ?x :- lt(?x, 0) @[simp]
  operation pg(y: Int64) -> Int64 = {call}"
        ));
        assert!(
            refusal.contains("`anthill.prelude.Int64` provides no `test.simpcall.Negatable`"),
            "`{call}` is refused for its provider: {refusal}",
        );
        assert!(!refusal.contains("has no body"), "and not as a call with no body: {refusal}");
    }
}

/// A dot rule's chain is held to the limit as an equation's is. `twirlIt` rewrites
/// `h.twirl(1)` to the same dot, so the chain does not end, and the dot is refused at the
/// limit, naming the rule. BACK-OUT (15) fails this row.
#[test]
fn a_dot_rule_chain_that_does_not_end_is_refused() {
    let refusal = the_refusal(
        "  sort Holder
    entity holder(value: Int64)
    rule twirlIt: dot_apply(?e, twirl, ?x) <=> ?e.twirl(?x) @[simp]
    operation tw(h: Holder) -> Int64 = h.twirl(1)
  end",
    );
    assert!(
        refusal.contains(
            "the `@[simp]` equation `test.simpcall.Holder.twirlIt` at 27:19 applies to this call \
             of `twirl`, which equations had already rewritten 100 times, the limit."
        ),
        "the dot is refused at the limit, naming the rule: {refusal}",
    );
}

/// CONTROL: a rule body is not walked: the walk is over operation bodies and constant
/// values, which eval runs. `?v = neg(?x)` loads, though `negIt` is not proved to apply to
/// `neg(?x)` there. What the goal answers is not this row's subject: an open `?_` today, as
/// nothing rewrites the call when the goal runs either (pre-existing; a goal built at run
/// time over a declared operation's call gets a residual answer at any limit, MEASURED with
/// `found(peel(…))` and `?v <=> peel(…)`). Passes with the walk removed, by design.
#[test]
fn a_rule_body_call_is_not_held_to_the_refusal() {
    let errors = crate::common::load_errors_of(&program(
        "  fact srcN(-1)
  rule number(?x: Int64) :- srcN(?x)\n  rule viaEq(?v: Int64) :- number(?x), ?v = neg(?x)",
    ));
    assert!(errors.is_empty(), "a rule body is not refused: {errors:#?}");
}

/// CONTROL: a contract's comparison and an in-body proof's goal are propositions, which
/// eval does not run, and a call there no equation rewrites loads. The `ensures` is typed
/// apart from the body; the goal is in the stored body, and the walk passes over it.
/// BACK-OUT (2): the proof's half is refused. Asked where the typer types each call instead
/// of on the stored tree, the `ensures` was refused too (MEASURED on the first cut).
#[test]
fn the_calls_eval_does_not_run_are_not_held_to_it() {
    let contract = crate::common::load_errors_of(&program(
        "  import anthill.prelude.PartialEq.{eq}
  operation f(x: Int64) -> Int64 requires lt(x, 0) ensures eq(sign(result), -1) = x
  operation go() -> Int64 = f(-3)",
    ));
    assert!(contract.is_empty(), "an `ensures` is not refused: {contract:#?}");
    let goal = crate::common::load_errors_of(&program(
        "  import anthill.prelude.PartialEq.{eq}
  operation caller() -> Int64 =
    proof h by derivation conclude eq(neg(5), 0) end
    0",
    ));
    assert!(goal.is_empty(), "a proof's goal is not refused: {goal:#?}");
}

/// A default is spliced into each call that leaves its parameter out, and typed there: it
/// is judged there, at the call. `f(-1)` takes `neg(-1)`, which `negIt` rewrites, and runs
/// to 0; `f(z)` takes `neg(z)`, which it does not, and is refused at the call, saying the
/// call is in a default. Asked where the typer types each call instead, the declaration's
/// `neg(x)` was refused, and `f(-1)` with it (MEASURED on the first cut).
#[test]
fn a_default_is_judged_where_a_call_takes_it() {
    let f = "  operation f(x: Int64, y: Int64 = neg(x)) -> Int64 = y";
    let mut interp = crate::common::interp_for(&program(&format!(
        "{f}
  sort Driver
    operation viaDefault() -> Int64 = f(-1)
  end"
    )));
    assert_eq!(run_int(&mut interp, "viaDefault"), Ok(0), "`f(-1)` runs `neg(-1)`");
    let refusal = the_refusal(&format!("{f}\n  operation go(z: Int64) -> Int64 = f(z)"));
    assert!(refusal.starts_with("26:37:"), "located at the call `f(z)`: {refusal}");
    assert_without_body(&refusal, "neg");
    assert!(
        refusal.contains("The call is in the default of a parameter that the call written here leaves out."),
        "the refusal says the call is in a default: {refusal}",
    );
}

/// A constant's value is run where it is read, and is held to the refusal as a body is.
/// `neg(1)`: `negIt`'s guard is refuted. CONTROL: `neg(-1)` is rewritten, and reads 0.
#[test]
fn a_constant_value_is_held_to_it() {
    assert_without_body(&the_refusal("  const C: Int64 = neg(1)"), "neg");
    let mut interp = crate::common::interp_for(&program(
        "  const D: Int64 = neg(-1)
  sort Driver
    operation readD() -> Int64 = D
  end",
    ));
    assert_eq!(run_int(&mut interp, "readD"), Ok(0), "`D` is `neg(-1)`, rewritten");
}

/// A call an equation wrote is located at the call it rewrote, which the author wrote:
/// `neg2(y)`, rewritten by `neg2It` to `neg(y)`, which `negIt` is not proved to apply to.
/// The refusal names the equation that wrote the call. BACK-OUT (6): located at `neg(?x)`
/// in the equation, 26:29.
#[test]
fn a_call_an_equation_wrote_is_located_at_the_call_it_rewrote() {
    let refusal = the_refusal(
        "  operation neg2(x: Int64) -> Int64
  rule neg2It: neg2(?x) <=> neg(?x) @[simp]
  operation g(y: Int64) -> Int64 = neg2(y)",
    );
    assert!(refusal.starts_with("27:36:"), "located at `neg2(y)`: {refusal}");
    assert_without_body(&refusal, "neg");
    assert!(
        refusal.contains(
            "The call is in the right-hand side of the equation `test.simpcall.neg2It` at \
             26:16, which rewrote the call written here."
        ),
        "the refusal names the equation that wrote the call: {refusal}",
    );
}

/// Each call left is a repair of its own, and each is refused, in source order: the outer
/// `sign(…)` and the inner `neg(y)`. Asked where the typer types each call instead, the
/// inner call's refusal stopped the outer call's typing (MEASURED on the first cut).
#[test]
fn each_call_left_is_refused() {
    let errors = crate::common::load_errors_of(&program(
        "  operation s(y: Int64) -> Int64 = sign(neg(y))",
    ));
    assert_eq!(errors.len(), 2, "two calls, two refusals: {errors:#?}");
    assert_without_body(&errors[0], "sign");
    assert_without_body(&errors[1], "neg");
}

// ── The limit is an option of the load ──────────────────────────────────
//
// The chains are 60 deep, 61 rewrites, so the limits these rows set are below the default:
// a nesting much deeper overflows the 2 MiB stack of a debug test thread in the loader's
// conversion, before the typer (MEASURED at opt-level 0: 116 overflows and 115 does not, with
// the typer on or off). That bound is WI-20261205-HZGRJ's.
// Raising the limit above the default is `anthill-cli`'s `simp_limit_flag_test`, at 151.

/// `peelS` peels one `s` a rewrite, and `peelZ` ends the chain at the `k` of `z`: a
/// [`peel_call`] of depth `d` takes `d + 1` rewrites to `0`. `body` is the row's own text,
/// in the namespace.
fn chain_program(body: &str) -> String {
    format!(
        r#"
namespace test.simplimit
  import anthill.prelude.{{Int64}}

  sort Nat
    entity z(k: Int64)
    entity s(n: Nat)
  end

  operation peel(n: Nat) -> Int64
  rule peelS: peel(s(n: ?x)) <=> peel(?x) @[simp]
  rule peelZ: peel(z(k: ?k)) <=> ?k @[simp]

{body}
end
"#
    )
}

/// `peel(s(n: …s(n: z(k: 0))…))` with `depth` `s`.
fn peel_call(depth: usize) -> String {
    format!("peel({}z(k: 0){})", "s(n: ".repeat(depth), ")".repeat(depth))
}

/// [`peel_call`] as a term, for `KnowledgeBase::simplify`.
fn peel_term(kb: &mut KnowledgeBase, depth: usize) -> TermId {
    let sym = |kb: &KnowledgeBase, qn: &str| {
        kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("resolve {qn}"))
    };
    let peel = sym(kb, "test.simplimit.peel");
    let s = sym(kb, "test.simplimit.Nat.s");
    let z = sym(kb, "test.simplimit.Nat.z");
    let (n, k) = (kb.intern("n"), kb.intern("k"));
    let zero = kb.alloc(Term::Const(Literal::Int(0)));
    let named = |label, value| SmallVec::from_slice(&[(label, value)]);
    let mut nat = kb.alloc(Term::Fn { functor: z, pos_args: SmallVec::new(), named_args: named(k, zero) });
    for _ in 0..depth {
        nat = kb.alloc(Term::Fn { functor: s, pos_args: SmallVec::new(), named_args: named(n, nat) });
    }
    kb.alloc(Term::Fn { functor: peel, pos_args: SmallVec::from_elem(nat, 1), named_args: SmallVec::new() })
}

/// `src` loaded with the rewrite limit `limit`, as `anthill --simp-limit` loads a program.
///
/// NOT THE RECIPE, BY NAME: these rows' subject is an option of the load, which the shared
/// base cannot take, its library loaded with the default. `TwoStep` is the product's
/// order: the library loaded and sealed, then the program, both with the option, as
/// `load::load_program_with` does for the CLI.
fn load_at_limit(src: &str, limit: usize) -> Result<KnowledgeBase, Vec<String>> {
    let options = load::LoadOptions {
        simp_limit: NonZeroUsize::new(limit).expect("a limit is not zero"),
        ..Default::default()
    };
    let recipe = crate::common::LoadRecipe::TwoStep;
    crate::common::recipe_load(&[src], None, options, recipe, |_| {})
        .map(|(kb, _)| kb)
        .map_err(crate::common::rendered_load_errors)
}

/// The interpreter over `kb`, with the standard builtins.
fn interp_over(kb: KnowledgeBase) -> eval::Interpreter {
    let mut interp = eval::Interpreter::new(kb);
    eval::builtins::register_standard_builtins(&mut interp);
    interp
}

/// The refusal's words for a call of `peel` still rewritten at `limit` rewrites.
fn at_the_limit(limit: usize) -> String {
    format!(
        "applies to this call of `test.simplimit.peel`, which equations had already \
         rewritten {limit} times, the limit."
    )
}

/// The limit is an option of the load, and it counts rewrites. A [`peel_call`] of 60 takes
/// 61: at a limit of 60 it is refused, in an operation body and in a rule body, each
/// refusal naming the limit the load ran with. At 61, and at the default, it loads, the
/// body runs to the chain's end, `0`, and the rule answers it. BACK-OUTS (7), (8) and (9)
/// fail this row, at 60.
#[test]
fn the_limit_is_an_option_of_the_load() {
    let chain = peel_call(60);
    let src = chain_program(&format!(
        "  sort Driver
    operation deep() -> Int64 = {chain}
  end
  rule viaPeel(?v) :- ?v <=> {chain}"
    ));
    let refusals = load_at_limit(&src, 60).err().unwrap_or_default();
    assert_eq!(refusals.len(), 2, "the body's call and the rule's, at 60: {refusals:#?}");
    for refusal in &refusals {
        assert!(refusal.contains(&at_the_limit(60)), "names the limit 60: {refusal}");
    }
    let at_default = crate::common::load_errors_of(&src);
    assert!(at_default.is_empty(), "loads at the default: {at_default:#?}");
    let mut kb = load_at_limit(&src, 61).unwrap_or_else(|e| panic!("loads at 61: {e:#?}"));
    let answers = crate::common::query_unary(&mut kb, "test.simplimit.viaPeel");
    assert!(
        matches!(answers.as_slice(), [(eval::Value::Int(0), true)]),
        "`viaPeel` answers 0: {answers:?}",
    );
    let ran = interp_over(kb)
        .call("test.simplimit.Driver.deep", &eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(ran, Ok(eval::Value::Int(0))), "`deep()` runs to 0: {ran:?}");
}

/// `KnowledgeBase::simplify` rewrites as far as the limit of the load that built its KB: a
/// chain of 61 rewrites ends at `0` under 61. Under 60 the term is refused, naming the limit,
/// as the load refuses the same call in an operation body: `kb.simplify` types its term as a
/// file types an operation body (077 S3.5c, question 2 (a)), and the typer's rewriting of it
/// stops at the limit and refuses the call. It stopped one short, at `peel(z(k: 0))`, while
/// the term was rewritten untyped. The resolver's rewrite of a goal reads the same limit
/// (`resolve.rs`, `goal_rewrite_stops_at_the_kbs_limit`). BACK-OUTS (7) and (9) fail this row,
/// at 60; (10) passes it, by design (see the module doc).
#[test]
fn simplify_rewrites_as_far_as_the_loads_limit() {
    let src = chain_program("");
    let mut kb = load_at_limit(&src, 61).unwrap_or_else(|e| panic!("loads at 61: {e:#?}"));
    let term = peel_term(&mut kb, 60);
    let simplified = kb.simplify(term).expect("the term types");
    let zero = kb.alloc(Term::Const(Literal::Int(0)));
    assert_eq!(
        simplified,
        zero,
        "`simplify` at 61 gives {:?}, which is not 0",
        kb.get_term(simplified),
    );
    let mut kb = load_at_limit(&src, 60).unwrap_or_else(|e| panic!("loads at 60: {e:#?}"));
    let term = peel_term(&mut kb, 60);
    let refused = kb.simplify(term).expect_err("at 60 the chain does not end: the term is refused");
    assert!(
        refused.to_string().contains(&at_the_limit(60)),
        "the refusal names the limit 60: {refused}"
    );
}

/// `KB.loaded([source])`, called as a program calls it: the layer, or the refusal.
fn call_loaded(interp: &mut eval::Interpreter, source: &str) -> Result<eval::Value, String> {
    let list = interp
        .build_list_value(vec![eval::Value::Str(source.to_string())], &[])
        .expect("build List[String]");
    interp
        .call("anthill.reflect.KB.loaded", &eval::HostValue::all(&[list]))
        .map(|h| h.value)
        .map_err(|e| format!("{e:?}"))
}

/// A layer a program loads as it runs (`KB.loaded`) is loaded at the run's limit, which the
/// KB holds from the program's load: a chain of 61 rewrites in the layer is refused under a
/// program loaded at 60, naming 60, and loads under one loaded at 61, its body running to
/// `0`. BACK-OUTS (7), (8), (9) and (12) fail this row, at 60.
#[test]
fn a_layer_is_loaded_at_the_runs_limit() {
    let layer = format!(
        "namespace test.simplimitlayer
  import anthill.prelude.{{Int64}}
  import test.simplimit.{{peel}}
  import test.simplimit.Nat.{{s, z}}
  operation deepLayer() -> Int64 = {}
end",
        peel_call(60)
    );
    let src = chain_program("");
    let kb = load_at_limit(&src, 60).unwrap_or_else(|e| panic!("loads at 60: {e:#?}"));
    let refusal = call_loaded(&mut interp_over(kb), &layer).expect_err("refused at 60");
    assert!(refusal.contains(&at_the_limit(60)), "the layer is refused at 60: {refusal}");
    let kb = load_at_limit(&src, 61).unwrap_or_else(|e| panic!("loads at 61: {e:#?}"));
    let mut interp = interp_over(kb);
    let layer_kb = call_loaded(&mut interp, &layer);
    assert!(matches!(layer_kb, Ok(eval::Value::Kb(_))), "the layer loads at 61: {layer_kb:?}");
    let ran = interp
        .call("test.simplimitlayer.deepLayer", &eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(ran, Ok(eval::Value::Int(0))), "`deepLayer()` runs to 0: {ran:?}");
}
