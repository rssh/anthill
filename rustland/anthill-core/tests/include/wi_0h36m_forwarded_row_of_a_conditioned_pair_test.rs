//! WI-20261221-0H36M, the second part — `typing/provides_index.rs` `forwarded_rows_to_derive`:
//! a provider's row that holds outright, beside a CONDITIONED row of the same provider's
//! provision of the same spec, is forwarded as one that holds outright.
//!
//! `W` writes `provides Eq[T = Box[T = Int64]] :- Eq[T = Int64]` and `provides Hash[T = C]`.
//! `Hash provides Eq[T = T]`, so `W` is given `Eq[T = C]`, no clause conditioning it, and
//! `Eq provides PartialEq[T = T]` forwards that row in turn — to `PartialEq[T = C]`, which is
//! what `eq` at `C` dispatches on.
//!
//! The derivation read "conditioned" off the (provider, spec) PAIR: `(W, Eq)` has a condition,
//! the row `Eq[T = C]` has no clause at its view, and `W` writes no unconditioned clause of
//! `Eq` — the row's own unconditioned origin is a forwarding, which records no clause — so it
//! took the row for one whose conditions were filed under a view it did not match: a debug
//! build's stop, "`W`'s provision of `Eq` is conditioned and no clause is filed at its view",
//! and a release build did not forward it. Now every row with no clause at its view holds
//! outright, and what the derivation refuses is the invariant the stop stood for, stated
//! exactly: no condition of a provision is filed at a view none of its rows carries (the unit
//! row, `kb/typing/tests.rs` `wi_0h36m_condition_at_no_row_tests`).
//!
//! In a release build the row was not forwarded, and nothing these rows read changed: `W`'s
//! `PartialEq[T = C]` is given by `Hash`'s own forwarding to `PartialEq` as well, and `go` was 3
//! (MEASURED 2026-12-24, with the stop taken out) — so were `List.contains`, an `Option`'s
//! equality, and generic operations requiring `PartialEq`, `Eq` and `Hash` at `C`. What it lost
//! is the route through `Eq`, which the unit rows read.
//!
//! ── WHICH ROWS FAIL WHEN THE CHANGE IS BACKED OUT (measured 2026-12-24) ──────
//!
//! 1. `provides_index.rs` AS AT HEAD (a build with debug assertions): one FAILS,
//!    [`a_derived_row_beside_a_conditioned_row_is_forwarded`], at the stop.
//! 2. THE STOP TAKEN OUT, AS IN A RELEASE BUILD (the row not forwarded): none fails here; the
//!    unit row `the_kb_as_loaded_forwards_the_row_and_derives_without_a_stop` does — the row
//!    `PartialEq[T = C]` reached through `Hash` alone.
//! 3. THE INVARIANT NOT CHECKED: none fails here; the unit row
//!    `a_condition_at_a_view_no_row_carries_is_a_broken_invariant` does.
//!
//! The two controls pass under all three, by design.

use crate::common::run_int64 as run_src;

/// `W` answers `eq` at `C` through `ec` and at `Box[Int64]` through `eb`, both `true`: so
/// `go` is 1 where `W` answers at `C` and 2 more where it answers at the box. `c_row` is
/// `W`'s provision at `C`, and `conditioned` whether `W` writes the conditioned row.
fn program(case: &str, conditioned: bool, c_row: &str) -> String {
    let box_row = if conditioned {
        "    provides Eq[T = Box[T = Int64], eq = W.eb] :- Eq[T = Int64]\n    \
         operation eb(x: Box[T = Int64], y: Box[T = Int64]) -> Bool = true\n"
    } else {
        ""
    };
    format!(
        "namespace wi_0h36m_fwd.{case}\n  \
         import anthill.prelude.{{Int64, Bool, Eq, Hash, PartialEq}}\n  \
         import anthill.prelude.PartialEq.{{eq}}\n  \
         sort C\n    entity c(v: Int64)\n  end\n  \
         sort Box\n    sort T = ?\n    entity box(v: T)\n  end\n  \
         sort W\n{box_row}{c_row}\n    operation ec(x: C, y: C) -> Bool = true\n  end\n  \
         operation go() -> Int64 = (if eq(c(v: 1), c(v: 2)) then 1 else 0)\n    \
         + (if eq(box(v: 1), box(v: 2)) then 2 else 0)\nend\n"
    )
}

const HASH_AT_C: &str = "    provides Hash[T = C, hash = W.hc, eq = W.ec]\n    \
                         operation hc(x: C) -> Int64 = 1";

/// The row derived from `Hash[T = C]` beside the conditioned one: `W` answers at both.
#[test]
fn a_derived_row_beside_a_conditioned_row_is_forwarded() {
    let src = program("derived", true, HASH_AT_C);
    assert_eq!(run_src(&src, "wi_0h36m_fwd.derived.go"), Ok(3));
}

/// CONTROL — the same row WRITTEN beside the conditioned one: `W` writes an unconditioned
/// clause of `Eq`, which the derivation read as leave. Passes either way, by design.
#[test]
fn a_written_row_beside_a_conditioned_row_is_forwarded() {
    let src = program("written", true, "    provides Eq[T = C, eq = W.ec]");
    assert_eq!(run_src(&src, "wi_0h36m_fwd.written.go"), Ok(3));
}

/// CONTROL — the derived row with no conditioned row beside it: `(W, Eq)` has no condition, so
/// the pair was never read as conditioned. `W` answers at `C` alone. Passes either way.
#[test]
fn a_derived_row_with_no_conditioned_row_is_forwarded() {
    let src = program("alone", false, HASH_AT_C);
    assert_eq!(run_src(&src, "wi_0h36m_fwd.alone.go"), Ok(1));
}
