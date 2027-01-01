//! WI-642 — the STATIC face of the WI-300 rule-body dictionary.
//!
//! `req_insertion::run` / the typer flag a MISSING requirement on an OPERATION
//! body (WI-325 `MissingRequiresForSpecOp`), but NOT on a RULE / relation clause
//! body — so a clause calling a `requires`-carrying spec op whose requirement is
//! neither declared nor satisfiable was caught only at RESOLUTION (the WI-300
//! `find_dictionary` guard silently `DontFire`s), never at load. WI-642 walks each
//! rule body's spec-op calls and makes the statically-missing case a load error.
//!
//! The WI-292 distinction is the whole point (mirrors `find_dictionary_guard`):
//!   * a CONCRETE carrier that provides no instance, undeclared  → LOAD ERROR;
//!   * a rule that DECLARES the requirement (`rule r[A](?x: A) :- Spec[T = A]`, the head's
//!     introducer and a guard) → loads clean (propagates the obligation to the query);
//!   * a POLYMORPHIC rule whose carrier is under-determined       → loads clean
//!     (suspends as a residual at fire time, never NAF-decided; WI-067).
//!
//! A structural-BUILTIN spec op (`Eq.eq`, `Ord.gt`, …) resolves without a
//! dictionary, so it is never "missing" and never flagged — see
//! `builtin_comparison_op_on_concrete_no_instance_loads` (the stdlib itself relies
//! on this: `needs_rebuild`'s `gt` on two `Timestamp`s).

use anthill_core::kb::load::{self};
use anthill_core::kb::KnowledgeBase;

/// Stdlib + extra source → (kb, load errors). Mirrors `wi325_missing_requires_test`.
fn try_load(extra: &str) -> (KnowledgeBase, Vec<load::LoadError>) {
    crate::common::load_outcome(extra).kb_and_errors()
}

fn fmt_errs(errs: &[load::LoadError]) -> String {
    errs.iter()
        .map(|e| format!("{e}"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A user-defined spec (`Relatable`) whose op is *relational* (`-> Bool`, used as a
/// top-level goal, like `eq` in the WI-300 test) and — crucially — NOT a structural
/// builtin, so its requirement genuinely needs an instance. `Blob` is a concrete
/// sort that provides no `Relatable`; `Item` wraps a `Blob` so a clause var types at
/// `Blob`, not at `Relatable.T`.
const PRELUDE: &str = r#"
  sort Relatable
    sort T = ?
    operation related(a: T, b: T) -> Bool
  end

  sort Blob
    entity B(v: Int64)
  end

  sort Item
    entity I(b: Blob)
  end
"#;

/// ACCEPTANCE (the error case): a rule body calls `related` on two `Blob`s, `Blob`
/// provides no `Relatable`, and the rule declares no `requires` — a load error, not
/// a silent resolution-time failure.
#[test]
fn concrete_no_instance_rule_body_is_a_load_error() {
    let src = format!(
        r#"
namespace test.wi642.no_instance
  import anthill.prelude.{{Int64, Bool}}
  import test.wi642.no_instance.Relatable.{{related}}
{PRELUDE}
  rule linked(?x: Blob, ?y: Blob) :- I(b: ?x), I(b: ?y), related(?x, ?y)
end
"#
    );
    let (_kb, errs) = try_load(&src);
    assert!(
        !errs.is_empty(),
        "expected a load error for a rule-body spec-op call at a concrete no-instance \
         carrier; got clean load",
    );
    let formatted = fmt_errs(&errs);
    assert!(
        formatted.contains("Relatable.related"),
        "diagnostic should name the spec op; got:\n{formatted}",
    );
    // WI-883: the carrier is a GROUND sort, so the sentence says so — the old one was the
    // ABSTRACT case's ("covering abstract type parameter … on enclosing sort"), wrong on
    // both counts for a rule. It names the carrier and offers both repairs, the clause's
    // own requirement among them — the introducer's guard, the form the next row runs
    // (proposal 060.1 §5; it named `requires(Relatable[…])`, which is removed).
    assert!(
        formatted.contains("`test.wi642.no_instance.Blob` provides no `test.wi642.no_instance.Relatable`")
            && formatted.contains("with the rule head's introducer and a guard"),
        "diagnostic should name the carrier and suggest the introducer's guard; \
         got:\n{formatted}",
    );
}

/// ACCEPTANCE (declared-requires case): the same clause that DECLARES its requirement —
/// a type parameter on the head's introducer and the guard `Relatable[T = A]` at it —
/// loads clean, propagating the obligation to whoever queries it. It wrote
/// `requires(Relatable[T])` in the body, removed by proposal 060.1 §5. Its body found its values,
/// `I(b: ?x), I(b: ?y)`, which fixed `A` at `Blob`; the guarded `A` is rigid in the body since
/// 077 S3.4 (kernel-language §5.3), and the caller passes them. The guard supplies `Relatable` to
/// the call `related(?x, ?y)` (077 S3.4). FAILS with the guard not counted as a supplier (measured
/// 2026-12-05): refused, "nothing provides `…Relatable`" — as on the build of 2026-12-02.
#[test]
fn declared_in_body_requires_loads_clean() {
    let src = format!(
        r#"
namespace test.wi642.declared
  import anthill.prelude.{{Int64, Bool}}
  import test.wi642.declared.Relatable.{{related}}
{PRELUDE}
  rule linked[A](?x: A, ?y: A) :- Relatable[T = A], related(?x, ?y)
end
"#
    );
    let (_kb, errs) = try_load(&src);
    assert!(
        errs.is_empty(),
        "a rule that declares `Relatable[T = A]` should load clean; got:\n{}",
        fmt_errs(&errs),
    );
}

/// ACCEPTANCE (under-determined case): a polymorphic rule whose carrier is not pinned to any
/// concrete sort leaves its requirement to the clause where something can supply it — here the
/// `requires` of the sort it is written in, whose citation supplies it: written at the sort's
/// parameter, `anyLinked(?x: T, ?y: T)`, it loads (WI-292: a rule that legitimately propagates
/// its requirement is never flagged). Untyped, its columns are at a type the clause's typing
/// infers, no parameter of the sort, and it is refused: the sort's requirement is at its own
/// parameter, and a rule takes no dictionary it does not declare (the user, 2026-11-19). Nothing provides `Relatable`,
/// so at namespace level, in no sort that requires it, the same rule is refused at load: no value
/// can carry an instance, so no condition of its clause could hold (WI-20261013-RYDNV; it
/// loaded, and its call dispatched on a value that could have none).
#[test]
fn polymorphic_under_determined_rule_body_suspends_no_error() {
    let src = format!(
        r#"
namespace test.wi642.poly
  import anthill.prelude.{{Int64, Bool}}
  import test.wi642.poly.Relatable.{{related}}
{PRELUDE}
  sort Linking
    sort T = ?
    requires Relatable[T = T]
    rule anyLinked(?x: T, ?y: T) :- related(?x, ?y)
  end
end
"#
    );
    let (_kb, errs) = try_load(&src);
    assert!(
        errs.is_empty(),
        "a polymorphic rule at the parameter of a sort that requires its spec must not error; got:\n{}",
        fmt_errs(&errs),
    );
    let (_kb, errs) = try_load(&src.replace("anyLinked(?x: T, ?y: T)", "anyLinked(?x, ?y)"));
    assert!(
        errs.len() == 1 && fmt_errs(&errs).contains("a requirement of `Relatable` the clause declares"),
        "untyped, at a type the sort's requirement is not at, the rule is refused; got:\n{}",
        fmt_errs(&errs),
    );
    let src = format!(
        r#"
namespace test.wi642.polyns
  import anthill.prelude.{{Int64, Bool}}
  import test.wi642.polyns.Relatable.{{related}}
{PRELUDE}
  rule anyLinked(?x, ?y) :- related(?x, ?y)
end
"#
    );
    let (_kb, errs) = try_load(&src);
    assert!(
        errs.len() == 1
            && fmt_errs(&errs).contains("nothing provides `test.wi642.polyns.Relatable`"),
        "at namespace level, in no sort that requires it, the rule is refused; got:\n{}",
        fmt_errs(&errs),
    );
}

/// A concrete carrier that DOES provide the spec (both the `fact` and the impl op)
/// loads clean — the satisfiable (`Fire`) case.
#[test]
fn concrete_with_instance_loads_clean() {
    let src = r#"
namespace test.wi642.has_instance
  import anthill.prelude.{Int64, Bool}
  import test.wi642.has_instance.Relatable.{related}

  sort Relatable
    sort T = ?
    operation related(a: T, b: T) -> Bool
  end

  sort Blob
    entity B(v: Int64)
    operation related(a: Blob, b: Blob) -> Bool = true
  end

  sort Item
    entity I(b: Blob)
  end

  namespace Blob
    provides Relatable[T = Blob]
  end
  rule linked(?x: Blob, ?y: Blob) :- I(b: ?x), I(b: ?y), related(?x, ?y)
end
"#;
    let (_kb, errs) = try_load(src);
    assert!(
        errs.is_empty(),
        "a concrete carrier that provides the spec should load clean; got:\n{}",
        fmt_errs(&errs),
    );
}

/// A comparison (`gt`) on a concrete sort with no order is refused at load
/// (WI-20260909-SM910). It loaded clean while `PartialOrd.gt` was a resolver builtin
/// answered structurally; it is now a call of `PartialOrd`'s operation at `Blob`, and nothing
/// provides `PartialOrd[T = Blob]` (until WI-20261217-R4G9V the refusal named the `WeakOrd[T =
/// Blob]` `PartialOrd.gt`'s body required). The stdlib's `needs_rebuild`,
/// which compared two `Timestamp`s this way, compares their `String` values. Loads with
/// `PartialOrd.gt` registered as a builtin again.
#[test]
fn builtin_comparison_op_on_concrete_no_instance_is_refused() {
    let src = r#"
namespace test.wi642.builtin_cmp
  import anthill.prelude.{Int64, Bool, Ord}
  import anthill.prelude.Ord.{gt}

  sort Blob
    entity B(v: Int64)
  end

  sort Item
    entity I(b: Blob)
  end

  rule ordered(?x: Blob, ?y: Blob) :- I(b: ?x), I(b: ?y), gt(?x, ?y)
end
"#;
    let (_kb, errs) = try_load(src);
    let text = fmt_errs(&errs);
    assert!(
        text.contains("`test.wi642.builtin_cmp.Blob` provides no `anthill.prelude.PartialOrd`"),
        "`gt` at `Blob` owes the `PartialOrd[T = Blob]` nothing provides; got:\n{text}"
    );
}

/// The op-body WI-325 diagnostic is UNCHANGED — an abstract op-body spec-op call
/// with no covering `requires` still errors (this pass is additive over rule bodies,
/// it does not touch the op-body path).
#[test]
fn op_body_missing_requires_still_errors() {
    let src = r#"
namespace test.wi642.op_body
  import anthill.prelude.{Bool, Eq}
  import anthill.prelude.Eq.{eq}

  sort Container
    sort T = ?
    operation foo(x: T) -> Bool = eq(x, x)
  end
end
"#;
    let (_kb, errs) = try_load(src);
    assert!(
        !errs.is_empty(),
        "the WI-325 op-body MissingRequiresForSpecOp diagnostic must still fire; got clean load",
    );
    assert!(
        fmt_errs(&errs).contains("requires PartialEq"),
        "op-body diagnostic should still suggest `requires PartialEq[…]` (WI-644: `eq`'s spec is the PartialEq base); got:\n{}",
        fmt_errs(&errs),
    );
}
