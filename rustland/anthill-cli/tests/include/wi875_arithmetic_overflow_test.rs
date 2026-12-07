//! WI-875 — no arithmetic input panics either engine, and overflow is a FAULT
//! rather than a refutation.
//!
//! Before this, four inputs behaved four different ways (all measured on the
//! WI-863 build): resolver `add` overflow PANICKED in debug and WRAPPED in release;
//! eval `mod`/`rem` at `(i64::MIN, -1)` panicked in debug AND release (remainder
//! overflow traps unconditionally); resolver `div`/`mod` at the same input answered
//! `no solutions`. The unifying rule is in [`ArithOutcome`]'s doc: the resolver may
//! answer `no solution` only where it knows NO ANSWER EXISTS; where an answer exists
//! that the carrier cannot hold, or the call raises, it must fault.
//!
//! That splits the inputs into three classes, and the tests below are organised by
//! them. The class boundary is the whole point, so each test names which side it is
//! pinning — a test that passed under the old behaviour too is marked CONTROL.

use crate::common::{anthill, fixtures_dir};

/// Same shape as `wi863_operator_arithmetic_test::query` — the `-p` KB is just a
/// non-empty target the CLI requires; the arithmetic is builtin-registered
/// regardless of what it contains.
fn query(pattern: &str) -> crate::common::Output {
    let kb = fixtures_dir("wi754").join("props.anthill");
    anthill(&[
        "query",
        "-p",
        kb.to_str().unwrap(),
        "-i",
        "anthill.prelude.Divisible.{div}",
        "-i",
        "anthill.prelude.EuclideanDomain.{mod}",
        "-i",
        "anthill.prelude.Additive.{add, sub}",
        "-i",
        "anthill.prelude.Multiplicative.{mul}",
        pattern,
    ])
}

const MIN: &str = "-9223372036854775808";
const MAX: &str = "9223372036854775807";

/// The fault's own sentence, so a test asserting "it faulted" cannot be satisfied by
/// some unrelated warning.
fn assert_overflow_fault(out: &crate::common::Output, p: &str) {
    assert_eq!(out.code, 0, "`{p}` must not crash; stderr:\n{}", out.stderr);
    assert!(
        out.has_diagnostic("warning:", "overflowed its carrier"),
        "`{p}` must FAULT naming the overflow; stderr:\n{}",
        out.stderr
    );
    assert!(
        out.has_stdout_line("no solutions"),
        "`{p}` produces no value; stdout:\n{}",
        out.stdout
    );
}

// ── Class 3: an answer exists, the carrier cannot hold it → FAULT ─────────

/// `add`/`sub`/`mul` overflow. THIS IS THE PANIC THE TICKET WAS FILED FOR: the int
/// slots were `|a, b| Some(a + b)`, so `add(i64::MAX, 1, ?r)` panicked in debug
/// (`attempt to add with overflow`) and wrapped to a silently wrong answer in
/// release. Back the change out and this test dies by PANIC, not by assertion.
#[test]
fn total_op_overflow_faults_rather_than_panicking() {
    for p in [
        &format!("add({MAX}, 1, ?r)"),
        &format!("sub({MIN}, 1, ?r)"),
        &format!("mul({MAX}, 2, ?r)"),
    ] {
        assert_overflow_fault(&query(p), p);
    }
}

/// `i64::MIN / -1` is the quotient 2^63, which Int64 cannot hold — so `div` is class
/// 3 even though its `mod` twin is not. Was `no solutions` with no diagnostic, i.e.
/// indistinguishable from the zero-divisor case below.
#[test]
fn min_over_negative_one_div_faults() {
    let p = &format!("div({MIN}, -1, ?r)");
    assert_overflow_fault(&query(p), p);
}

/// **The reason class 3 may not be a plain `Failure`.** `ReduceFaults::fault` sets
/// `truncated` alongside the message, so negation-as-failure above an overflow is
/// left UNDISCHARGED. Without it `not(add(MAX, 1, 0))` would answer a confident
/// `true` — asserting that `i64::MAX` has no successor, which is a wrong answer
/// rather than a true one.
#[test]
fn negation_over_an_overflow_is_not_a_refutation() {
    let out = query(&format!(
        "anthill.kernel.not(anthill.prelude.Additive.add({MAX}, 1, 0))"
    ));
    assert_eq!(out.code, 0, "must not crash; stderr:\n{}", out.stderr);
    assert!(
        !out.has_stdout_line("true"),
        "NAF over an overflow must not answer a confident `true`; stdout:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains("conditional"),
        "the negation is left undischarged; stdout:\n{}",
        out.stdout
    );
}

// ── Class 2: the answer exists and IS representable → return it ───────────

/// `x mod -1 == 0` for every `x`, `i64::MIN` included. The resolver dropped it as
/// `no solution` (`checked_rem_euclid` is `None` there) and eval PANICKED on it;
/// both now answer 0. Back the change out and the resolver half goes red on the
/// value assertion while the eval half (`eval::builtins` unit tests) panics.
#[test]
fn min_mod_negative_one_is_zero_in_the_resolver() {
    let p = &format!("mod({MIN}, -1, ?r)");
    let out = query(p);
    assert_eq!(out.code, 0, "`{p}` must run; stderr:\n{}", out.stderr);
    assert!(
        out.stdout.contains("?r = 0"),
        "`{p}` -> 0, the representable answer; stdout:\n{}",
        out.stdout
    );
    assert!(
        !out.has_diagnostic("warning:", "overflowed its carrier"),
        "an answer exists here — it must NOT fault; stderr:\n{}",
        out.stderr
    );
}

/// The ordinary negative divisor, which shares `mod`'s `-1` arm's code path but has
/// nothing to do with overflow: Euclidean `mod` is non-negative, so `5 mod -3 = 2`.
/// CONTROL — passes either way; it pins that the new `-1` arm did not disturb the
/// general negative-divisor case beside it.
#[test]
fn negative_divisor_mod_is_euclidean() {
    let out = query("mod(5, -3, ?r)");
    assert!(
        out.stdout.contains("?r = 2"),
        "Euclidean mod is non-negative: 5 mod -3 = 2; stdout:\n{}",
        out.stdout
    );
}

// ── Class 1: the call raises → a FAULT naming the raise, never an overflow ───

/// A ZERO divisor is not a representation limit: the call raises the declared
/// `Error[DivisionByZero]`, and that propagates as its own fault — named as the raise,
/// not as an overflow, so the two arms stay apart. It was a silent `no solutions` until
/// the error was made to propagate (WI-20260827-NFXPZ); `resolve.rs`'s `builtin_arith`
/// doc has the rule.
#[test]
fn zero_divisor_raises_a_fault_that_is_not_an_overflow() {
    for p in ["div(6, 0, ?r)", "mod(7, 0, ?r)"] {
        let out = query(p);
        assert_eq!(out.code, 0, "`{p}` must run; stderr:\n{}", out.stderr);
        assert!(
            out.has_stdout_line("no solutions"),
            "`{p}` -> no solutions; stdout:\n{}",
            out.stdout
        );
        assert!(
            out.has_diagnostic("warning:", "raised division_by_zero"),
            "`{p}` must fault naming the raise; stderr:\n{}",
            out.stderr
        );
        assert!(
            !out.has_diagnostic("warning:", "overflowed its carrier"),
            "a zero divisor raises, it does not overflow; stderr:\n{}",
            out.stderr
        );
    }
}

/// `not` over a zero divisor is UNDECIDED: the call raised, so its emptiness is no
/// refutation, as `not` over an overflow is not. It was a confident `true` until the
/// error was made to propagate — the answer WI-20260911-0V0F7 had protected.
#[test]
fn negation_over_a_zero_divisor_is_undecided() {
    let out = query("anthill.kernel.not(anthill.prelude.Divisible.div(1, 0, 5))");
    assert!(
        !out.has_stdout_line("true"),
        "NAF over a raising call is no refutation; stdout:\n{}",
        out.stdout
    );
    assert!(
        out.has_stdout_line("1 solution(s), 1 conditional (residual goals undischarged)"),
        "…it is one conditional answer; stdout:\n{}",
        out.stdout
    );
    assert!(
        out.has_diagnostic("warning:", "raised division_by_zero"),
        "…naming the raise; stderr:\n{}",
        out.stderr
    );
}

// ── The arithmetic that must not have moved ──────────────────────────────

/// CONTROL for the `Option` -> [`ArithOutcome`] signature change: every non-corner
/// case computes exactly as before, on each carrier the builtin serves.
#[test]
fn ordinary_arithmetic_is_unchanged() {
    for (p, want) in [
        ("add(6, 2, ?r)", "?r = 8"),
        ("sub(6, 2, ?r)", "?r = 4"),
        ("mul(6, 2, ?r)", "?r = 12"),
        ("div(7, 2, ?r)", "?r = 3"),
        ("mod(7, 2, ?r)", "?r = 1"),
        ("div(6.0, 2.0, ?r)", "?r = 3.0"),
    ] {
        let out = query(p);
        assert!(
            out.stdout.contains(want),
            "`{p}` -> `{want}`; stdout:\n{}",
            out.stdout
        );
    }
}

/// BigInt is arbitrary-precision, so the magnitude that faults on Int64 has an
/// ordinary answer there — which is what the fault message points the user at.
///
/// BOTH operands are past `i64::MAX`, and that is not incidental: a literal selects
/// its carrier on its own, so a mixed pair is refused where the query is read (see
/// [`mixing_int64_and_bigint_operands_is_refused_where_read`] below — an earlier draft
/// of this test wrote `add(2^63, 1, ?r)` and measured `no solutions`, which is how the
/// run-time arm for a mixed pair was found). `wi863_operator_arithmetic_test::bigint_div_and_mod_compute` puts
/// both operands past the boundary for the same reason.
///
/// CONTROL for the BigInt slots' `Option` -> [`ArithOutcome`] rewrite: passes either
/// way, and goes red only if that rewrite made BigInt fault or fail.
#[test]
fn bigint_computes_where_int64_overflows() {
    let out = query("add(9223372036854775808n, 9223372036854775808n, ?r)");
    assert_eq!(out.code, 0, "must run; stderr:\n{}", out.stderr);
    assert!(
        out.stdout.contains("?r = 18446744073709551616n"),
        "BigInt has no overflow: 2^63 + 2^63 computes; stdout:\n{}",
        out.stdout
    );
    assert!(
        !out.has_diagnostic("warning:", "overflowed its carrier"),
        "BigInt must never report an overflow; stderr:\n{}",
        out.stderr
    );
}

/// Two numbers of DIFFERENT carriers are refused where the query is read. A query is
/// typed as a rule body is (077 S3.5c item 6, decided with the user 2026-12-07), and the
/// two operands of `add` are one type, which a literal fixes on its own. The rule twin,
/// `rule mixedR(?r) :- add(9223372036854775808n, 1, ?r)`, is refused at load with the
/// same sentence (measured, `anthill load`, 2026-12-07).
///
/// Before item 6 the query reached `builtin_arith`, which has no slot for a mixed pair,
/// and FAULTED there, "operands of different numeric carriers" (WI-875): the pair is
/// reached by following the overflow fault's own advice halfway — convert ONE operand
/// with `to_bigint`. That run-time arm stays, as the guard; no written query reaches it
/// now, and this row asserts that it is not reached.
///
/// BACK-OUT, MEASURED (077 S3.5c item 6, 2026-12-07, a temporary switch over the CLI
/// suite): with a written query's goal walked only where it holds a call owing a
/// dictionary, this row fails. The first query reaches `builtin_arith`, which warns
/// "operands of different numeric carriers" and answers nothing, exit 0.
#[test]
fn mixing_int64_and_bigint_operands_is_refused_where_read() {
    for (p, misfit) in [
        ("add(9223372036854775808n, 1, ?r)", "add.b (op-arg): expected BigInt, got Int64"),
        ("add(1, 9223372036854775808n, ?r)", "add.b (op-arg): expected Int64, got BigInt"),
        ("mul(2.5, 2, ?r)", "mul.b (op-arg): expected Float, got Int64"),
    ] {
        let out = query(p);
        assert_eq!(
            out.code, 1,
            "`{p}` is refused; stdout:\n{}\nstderr:\n{}",
            out.stdout, out.stderr
        );
        assert!(
            out.has_diagnostic("error:", misfit),
            "`{p}` is refused naming `{misfit}`; stderr:\n{}",
            out.stderr
        );
        assert!(
            !out.has_diagnostic("warning:", "operands of different numeric carriers"),
            "a refused query does not reach the run-time arm; stderr:\n{}",
            out.stderr
        );
    }
}

/// A NON-numeric operand is refused where the query is read too, as the mixed pair above
/// is and for the same reason (077 S3.5c item 6): the operands of `add` are one type.
///
/// Before item 6 it answered a silent `no solutions`: the run-time arm keeps a
/// non-numeric pair a plain `Failure` with no fault, since no answer exists for an
/// ill-typed pair, and it was this row's CONTROL that the carrier-mismatch fault had not
/// been widened to every `_`. That arm stays, as the guard; no written query reaches it
/// now.
///
/// BACK-OUT, MEASURED (077 S3.5c item 6, 2026-12-07, a temporary switch over the CLI
/// suite): with a written query's goal walked only where it holds a call owing a
/// dictionary, this row fails. The query answers `no solutions`, exit 0, as before item 6.
#[test]
fn a_non_numeric_operand_is_refused_where_read() {
    let p = r#"add(1, "foo", ?r)"#;
    let out = query(p);
    assert_eq!(
        out.code, 1,
        "`{p}` is refused; stdout:\n{}\nstderr:\n{}",
        out.stdout, out.stderr
    );
    assert!(
        out.has_diagnostic("error:", "add.b (op-arg): expected Int64, got String"),
        "`{p}` is refused naming the misfit; stderr:\n{}",
        out.stderr
    );
    assert!(
        !out.has_stdout_line("no solutions"),
        "a refused query reports no answer; stdout:\n{}",
        out.stdout
    );
}
