//! WI-20261217-R4G9V — `S provides X` gives `X` at the types where `S` holds, and only there
//! (kernel-language.md §5.1, decided with the user 2026-12-17), and the ordering tower built on
//! it: `PartialOrd` declares `partialCompare -> Option[Int64]` and writes its comparisons from it,
//! and `WeakOrd provides PartialOrd[T = T, partialCompare = WeakOrd.partialCompareByCompare]` in
//! place of `requires PartialOrd[T]`.
//!
//! `Cmp provides Rel[T = T, rel = Cmp.above]`, with `Cmp.cmp` body-less and `Cmp.above` calling
//! it, was read as a dictionary of `Rel` at EVERY type: `Rel.rel(2.5, 1.5)` loaded and died when it
//! ran, and `Rel.rel(pt(2), pt(1))` at a `Pt` providing `Cmp` ran `Cmp.above` with `Rel`'s
//! dictionary in place of `Pt`'s `Cmp` and died at the frame push (`… has arity 2 but its requires
//! chain wants 1 slot(s)`).
//!
//! ## Back-out
//!
//! MEASURED 2026-12-17, each part switched off alone (temporary switches, one build), over the
//! rows of this file, wi625, wi_cbrd2's two files and wi1110's `Ord` rows:
//!   * the condition (`typing::condition_spec_provisions_on_their_provider`) —
//!     `not_where_the_spec_does_not` loads; `a_spec_provision_holds_where_the_spec_does` and
//!     `a_total_order_is_a_partial_one` die at the frame push ("arity 2 but its requires chain
//!     wants 1"), and so does wi1110's `an_ord_carrier_gets_partial_ord_from_weak_ord`;
//!   * entering the provider's member through its instance (`Interpreter::
//!     through_provider_instance`) — the same rows die ("arity 3 …");
//!   * a third spec's member entered through its instance (`BoundMemberKind::SpecOperation`)
//!     — `a_third_specs_member_needs_its_instance` loads, and `a_total_order_is_a_partial_one`
//!     and `a_pair_of_partial_orders_is_partially_ordered` fail: `Int64`'s `partialCompare` is
//!     `WeakOrd.partialCompareByCompare`, such a member;
//!   * `call_at_own_instance` in the dispatch's `NoMatch` arm — the stdlib does not load
//!     (`PartialOrd.gt`'s `partialCompare(a, b)` refused, "unresolved: Eq[T = ?T]");
//!   * the instance built from what the caller holds, for an operation with a default body —
//!     `TOWER`'s `WeakOrd`- and `Ord`-holding callers are refused "missing `requires
//!     PartialOrd`": `a_total_order_is_a_partial_one` and
//!     `a_pair_of_partial_orders_is_partially_ordered`;
//!   * the same at a rule's guard (`composed_from_guards` at the parameter) — wi625's
//!     `inherited_requires_ordered_types_and_decides_via_gt` and eight wi_cbrd2 rows;
//!   * the same at the sort's requirements (`composed_from_sort_requirements` at the
//!     parameter) — wi_cbrd2_no_typed_caller's three `p.ord` rows (`H requires Ord`);
//!   * a provision's operation bindings read as what it is about
//!     (`load::provides_speaks_only_of_own_params`) — those three rows ("ambiguous symbol
//!     `gt`"), eval_test's `m3_comparison_gt` and `m3_bigint_comparison`, wi669's
//!     `synth_is_idempotent` and wi1075's census (`examples/webots-modelling` stops loading:
//!     `import anthill.prelude.Ord.{gt}` names nothing).
//!
//! And the refusal of a member a provision passes over
//! (`typing::check_members_a_spec_provision_passes_over`), backed out alone after
//! /code-review: the three `…_refused_until_p0r3n` rows loaded. WI-20261216-P0R3N deleted the
//! refusal and turned the three rows into answers: the type's own member runs in every route.
//! MEASURED 2026-12-18, each alone, by a temporary edit:
//!   * `typing::dispatch_entry` reading no entry again in the instance the dictionary carries —
//!     `a_carriers_own_member_runs_in_every_route`, `a_comparison_of_its_own_beside_weak_ord_runs`
//!     and `a_third_specs_member_the_carrier_writes_runs` fail, each answering `true`, the
//!     default's;
//!   * `typing::instance_specs` without the specs a spec provides where it holds —
//!     `a_comparison_of_its_own_beside_weak_ord_runs` fails, and so does
//!     `a_total_order_is_a_partial_one`: `Int64`'s and `Pw`'s `WeakOrd` holds no
//!     `PartialOrd.gt`, and its dispatch through them is refused naming it.
//!
//! The rows added from /code-review — `a_provision_written_twice_is_conditioned_once` and
//! `a_provision_supplying_by_a_member_holds_where_the_spec_does` — are the shapes the review
//! found failing with programs of its own (a debug-assertion panic; a load and a frame-push
//! death). They were written after the fixes and NOT run against the code before them.
//!
//! `the_host_carriers_compare_as_before` is the CONTROL. Measured inside `TOWER`'s program, it
//! failed only where that program was refused (the third-spec and caller switches) and under
//! the `NoMatch` one, where nothing loads; it was moved to a program of its own (`HOST`) for
//! that reason, and is not re-measured there.

use anthill_core::eval::{self, HostValue};

use crate::common::{interp_for, load_errors_of};

fn run(src: &str, entry: &str) -> Result<eval::Value, String> {
    let mut interp = interp_for(src);
    interp
        .call(entry, &HostValue::all(&[]))
        .map(|h| h.value)
        .map_err(|e| format!("{e:?}"))
}

fn answers_bool(src: &str, entry: &str, want: bool) {
    match run(src, entry) {
        Ok(eval::Value::Bool(b)) if b == want => {}
        other => panic!("`{entry}` should answer {want}: {other:?}"),
    }
}

fn answers_int(src: &str, entry: &str, want: i64) {
    match run(src, entry) {
        Ok(eval::Value::Int(n)) if n == want => {}
        other => panic!("`{entry}` should answer {want}: {other:?}"),
    }
}

fn refused_with(src: &str, needle: &str) {
    let errors = load_errors_of(src);
    assert!(
        errors.iter().any(|e| e.contains(needle)),
        "expected a load error containing {needle:?}, got {errors:?}"
    );
}

/// `Cmp provides Rel[T = T, rel = Cmp.above]`, `Pt` providing `Cmp`; `extra` is written in `Pt`.
fn cmp_program(ns: &str, extra: &str, tail: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, Bool, PartialEq, Float}}
  sort Rel
    sort T = ?
    requires PartialEq[T]
    operation rel(a: T, b: T) -> Bool
  end
  sort Cmp
    sort T = ?
    requires PartialEq[T]
    provides Rel[T = T, rel = Cmp.above]
    operation cmp(a: T, b: T) -> Int64
    operation above(a: T, b: T) -> Bool = Int64.gt(cmp(a, b), 0)
  end
  sort Pt
    import anthill.prelude.{{Int64, Bool, PartialEq}}
    entity pt(x: Int64)
    provides PartialEq[Pt]
    provides Cmp[Pt]
    operation eq(a: Pt, b: Pt) -> Bool =
      match a
        case pt(ax) -> match b case pt(bx) -> PartialEq.eq(ax, bx)
    operation cmp(a: Pt, b: Pt) -> Int64 =
      match a
        case pt(ax) -> match b case pt(bx) -> if Int64.gt(ax, bx) then 1 else 0
    {extra}
  end
  operation viaRel[A](a: A, b: A) -> Bool requires Rel[T = A] = Rel.rel(a, b)
  operation viaCmp[A](a: A, b: A) -> Bool requires Cmp[T = A] = Rel.rel(a, b)
  operation byRel() -> Bool = viaRel(pt(2), pt(1))
  operation byCmp() -> Bool = viaCmp(pt(2), pt(1))
  operation direct() -> Bool = Rel.rel(pt(2), pt(1))
  {tail}
end
"#
    )
}

/// `Rel` holds at `Pt` because `Pt` provides `Cmp`, and `rel` there is `Cmp.above` on `Pt`'s
/// `Cmp`: through a caller holding `Rel`, one holding `Cmp`, and a call at `Pt`.
#[test]
fn a_spec_provision_holds_where_the_spec_does() {
    let src = cmp_program("wi_r4g9v.holds", "", "");
    for entry in ["byRel", "byCmp", "direct"] {
        answers_bool(&src, &format!("wi_r4g9v.holds.{entry}"), true);
    }
}

/// And not at `Float`, which does not provide `Cmp`: a load error, where it loaded and died.
#[test]
fn not_where_the_spec_does_not() {
    let src = cmp_program(
        "wi_r4g9v.float",
        "",
        "operation atFloat() -> Bool = viaRel(2.5, 1.5)",
    );
    refused_with(&src, "wi_r4g9v.float.Cmp[T = anthill.prelude.Float]");
}

/// `rel` at `Pt` is the call `Cmp.above(a, b)` at `Pt`, which runs `Pt`'s own `above` where `Pt`
/// writes one (kernel-language §5.1): `false` here, where `Cmp`'s default answers `true` — in
/// every route: a call through `requires Rel`, through `requires Cmp`, at `Pt`, in a lambda, and
/// in a rule body, at `Pt` and through a clause's requirement. WI-20261216-P0R3N reads the entry `Rel`'s dictionary holds (`Cmp.above`) again
/// in the `Cmp` instance it carries, which holds `Pt.above` (`typing::dispatch_entry`); R4G9V
/// refused the program at load, because the eta route, the SLD bridge and
/// `frame_through_dictionary` ended in an internal error where the main evaluator route ran
/// `Pt.above` (found by /code-review). `byCmp` builds `Rel`'s dictionary over the caller's `Cmp`
/// slot, before `Pt` is known.
#[test]
fn a_carriers_own_member_runs_in_every_route() {
    let tail = "  operation apply2[X](f: (X, X) -> Bool, a: X, b: X) -> Bool = f(a, b)\n  \
                operation lamRel[A](a: A, b: A) -> Bool requires Rel[T = A] =\n    \
                  apply2(lambda (x: A, y: A) -> Rel.rel(x, y), a, b)\n  \
                operation byLambda() -> Bool = lamRel(pt(2), pt(1))\n  \
                rule goal(?r: Bool) :- Rel.rel(pt(2), pt(1), ?r)\n  \
                rule relR[A](?a: A, ?b: A, ?r: Bool) :- Rel[T = A], Rel.rel(?a, ?b, ?r)\n  \
                rule byRule(?r: Bool) :- relR(pt(2), pt(1), ?r)\n";
    let src = cmp_program("wi_r4g9v.own", "operation above(a: Pt, b: Pt) -> Bool = false", tail);
    for entry in ["byRel", "byCmp", "direct", "byLambda"] {
        answers_bool(&src, &format!("wi_r4g9v.own.{entry}"), false);
    }
    let mut kb = crate::common::load_kb_with(&src);
    for rule in ["goal", "byRule"] {
        let rows = crate::common::query_unary(&mut kb, &format!("wi_r4g9v.own.{rule}"));
        assert!(
            matches!(rows.as_slice(), [(eval::Value::Bool(false), true)]),
            "`{rule}` answers by `Pt.above`: {rows:?}"
        );
    }
}

/// The same, where the operations read an own `requires` (`Sized[T]`) the call meets
/// (WI-20261216-P0R3N, kernel-language §8.7): the dictionary's entry for `Rel.rel` is `Cmp.above`,
/// the dispatch reads it again to `Pt.above` in the `Cmp` instance the dictionary carries, which
/// states no `Sized` (at `Pt` it needs none) — in an operation body, a rule's call at `Pt` (the
/// typer's stamp) and a rule's call through its guards (the clause's condition, carried after
/// `Rel`'s dictionary). `Pt.above` answers `false`, the default `true`. Found by /code-review:
/// through the SLD bridge the slots laid out for `Cmp.above` were refused as an internal error
/// once the entry was read again to a member they were not laid out for.
/// MEASURED 2026-12-18: with `call_op_bridged` refusing the slots again, `goal` and `byRule` fail;
/// with `push_op_scoped_slots` refusing them, `direct` dies "the call site supplied 1 slot(s) for
/// `…Cmp.above`, but dispatch landed on `…Pt.above`".
#[test]
fn an_own_member_reached_through_a_provision_gets_the_requires_its_call_meets() {
    let src = r#"
namespace wi_r4g9v.ownreq
  import anthill.prelude.{Int64, Bool, PartialEq}
  sort Sized
    sort T = ?
    operation size(x: T) -> Int64
  end
  sort Rel
    sort T = ?
    requires PartialEq[T]
    operation rel(a: T, b: T) -> Bool requires Sized[T]
  end
  sort Cmp
    sort T = ?
    requires PartialEq[T]
    provides Rel[T = T, rel = Cmp.above]
    operation cmp(a: T, b: T) -> Int64
    operation above(a: T, b: T) -> Bool requires Sized[T] = Int64.gt(Int64.add(cmp(a, b), Sized.size(a)), 0)
  end
  sort Pt
    import anthill.prelude.{Int64, Bool, PartialEq}
    entity pt(x: Int64)
    provides PartialEq[Pt]
    provides Cmp[Pt]
    provides Sized[Pt]
    operation eq(a: Pt, b: Pt) -> Bool =
      match a
        case pt(ax) -> match b case pt(bx) -> PartialEq.eq(ax, bx)
    operation cmp(a: Pt, b: Pt) -> Int64 =
      match a
        case pt(ax) -> match b case pt(bx) -> if Int64.gt(ax, bx) then 1 else 0
    operation size(x: Pt) -> Int64 = match x case pt(n) -> n
    operation above(a: Pt, b: Pt) -> Bool = Int64.gt(Sized.size(a), 100)
  end
  operation viaRel[A](a: A, b: A) -> Bool requires Rel[T = A], Sized[T = A] = Rel.rel(a, b)
  operation byRel() -> Bool = viaRel(pt(2), pt(1))
  operation direct() -> Bool = Rel.rel(pt(2), pt(1))
  rule goal(?r: Bool) :- Rel.rel(pt(2), pt(1), ?r)
  rule relR[A](?a: A, ?b: A, ?r: Bool) :- Rel[T = A], Sized[T = A], Rel.rel(?a, ?b, ?r)
  rule byRule(?r: Bool) :- relR(pt(2), pt(1), ?r)
end
"#;
    for entry in ["byRel", "direct"] {
        answers_bool(src, &format!("wi_r4g9v.ownreq.{entry}"), false);
    }
    let mut kb = crate::common::load_kb_with(src);
    for rule in ["goal", "byRule"] {
        let rows = crate::common::query_unary(&mut kb, &format!("wi_r4g9v.ownreq.{rule}"));
        assert!(
            matches!(rows.as_slice(), [(eval::Value::Bool(false), true)]),
            "`{rule}` answers by `Pt.above` and its `Sized`: {rows:?}"
        );
    }
}

/// A type writing an operation of `PartialOrd` beside the `PartialOrd` it has only through
/// `WeakOrd` runs it (kernel-language §5.1): `Pw`'s `gt` answers `false` where `PartialOrd`'s
/// default reads `compare` and answers `true` — through a caller holding `PartialOrd`, one holding
/// only `WeakOrd` (whose `PartialOrd` dictionary is built over its `WeakOrd` slot, before `Pw` is
/// known), the call at `Pw` and the infix. `Pw`'s `WeakOrd` holds `PartialOrd`'s operations
/// (decided with the user 2026-12-18, "spec + provided"), `PartialOrd.gt` as `Pw.gt`, and the
/// dispatch reads it there. R4G9V refused the program at load (found by /code-review: the member
/// was passed over for the default, silently); its repair, `provides PartialOrd` written on the
/// type, runs the member as well. `pGte` is no member of `Pw`'s and runs the default.
#[test]
fn a_comparison_of_its_own_beside_weak_ord_runs() {
    let program = |own_provision: &str| {
        format!(
            r#"
namespace wi_r4g9v.owngt
  import anthill.prelude.{{Int64, Bool, PartialEq, Eq, PartialOrd, WeakOrd}}
  sort Pw
    import anthill.prelude.{{Int64, Bool, PartialEq, Eq, PartialOrd, WeakOrd}}
    entity pw(x: Int64)
    provides PartialEq[Pw]
    provides Eq[Pw]
    provides WeakOrd[Pw]
{own_provision}    operation eq(a: Pw, b: Pw) -> Bool = match a case pw(ax) -> match b case pw(bx) -> PartialEq.eq(ax, bx)
    operation compare(a: Pw, b: Pw) -> Int64 = match a case pw(ax) -> match b case pw(bx) -> WeakOrd.compare(ax, bx)
    operation gt(a: Pw, b: Pw) -> Bool = false
  end
  operation pGt[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gt(a, b)
  operation pGte[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gte(a, b)
  operation wGt[A](a: A, b: A) -> Bool requires WeakOrd[T = A] = PartialOrd.gt(a, b)
  operation viaP() -> Bool = pGt(pw(2), pw(1))
  operation viaW() -> Bool = wGt(pw(2), pw(1))
  operation direct() -> Bool = PartialOrd.gt(pw(2), pw(1))
  operation infix() -> Bool = pw(2) > pw(1)
  operation gte() -> Bool = pGte(pw(2), pw(1))
end
"#
        )
    };
    for (written, src) in [
        ("through `WeakOrd`", program("")),
        (
            "with `provides PartialOrd` written",
            program("    provides PartialOrd[T = Pw, partialCompare = WeakOrd.partialCompareByCompare]\n"),
        ),
    ] {
        for entry in ["viaP", "viaW", "direct", "infix"] {
            match run(&src, &format!("wi_r4g9v.owngt.{entry}")) {
                Ok(eval::Value::Bool(false)) => {}
                other => panic!("{written}: `{entry}` runs `Pw.gt`: {other:?}"),
            }
        }
        answers_bool(&src, "wi_r4g9v.owngt.gte", true);
    }
}

/// A provision written twice, each clause with a condition of its own, gains its provider's
/// condition on both, and the clause record stays one entry per conditions: it loads and
/// answers. It panicked in a build with debug assertions — the record of the first clause,
/// widened, was not found for the second (found by /code-review).
#[test]
fn a_provision_written_twice_is_conditioned_once() {
    let src = cmp_program("wi_r4g9v.twice", "", "").replace(
        "    provides Rel[T = T, rel = Cmp.above]\n",
        "    provides Rel[T = T, rel = Cmp.above] :- PartialEq[T]\n    provides Rel[T = T, rel = Cmp.above] :- PartialEq[T]\n",
    );
    answers_bool(&src, "wi_r4g9v.twice.byRel", true);
}

/// A spec that supplies the target's operation by a member of the same name, WITH A BODY, is
/// the same provision as one binding it: it holds where the spec does. It was read as a
/// dictionary of `Rel` at every type, and `Rel.rel(2.5, 1.5)` loaded and died (found by
/// /code-review). A member WITHOUT a body is a redeclaration and supplies nothing
/// (`wi_x9rrn_…::the_provision_chain_is_transitive_and_the_nearest_level_wins`).
#[test]
fn a_provision_supplying_by_a_member_holds_where_the_spec_does() {
    let by_member = |ns: &str, tail: &str| {
        cmp_program(ns, "", tail)
            .replace("    provides Rel[T = T, rel = Cmp.above]\n", "    provides Rel[T = T]\n    operation rel(a: T, b: T) -> Bool = above(a, b)\n")
    };
    let src = by_member("wi_r4g9v.member", "");
    for entry in ["byRel", "byCmp", "direct"] {
        answers_bool(&src, &format!("wi_r4g9v.member.{entry}"), true);
    }
    let at_float = by_member("wi_r4g9v.memberf", "operation atFloat() -> Bool = viaRel(2.5, 1.5)");
    refused_with(&at_float, "wi_r4g9v.memberf.Cmp[T = anthill.prelude.Float]");
}

/// A provision binding an operation of a THIRD spec is that operation's call at the provision's
/// types, which runs on that spec's instance there: refused where the carrier provides no `Cmp`.
#[test]
fn a_third_specs_member_needs_its_instance() {
    let src = r#"
namespace wi_r4g9v.third
  import anthill.prelude.{Int64, Bool}
  sort Rel
    sort T = ?
    operation rel(a: T, b: T) -> Bool
  end
  sort Cmp
    sort T = ?
    operation cmp(a: T, b: T) -> Int64
    operation above(a: T, b: T) -> Bool = Int64.gt(cmp(a, b), 0)
  end
  sort Leaf
    entity leaf
  end
  namespace Leaf
    provides Rel[T = Leaf, rel = Cmp.above]
  end
end
"#;
    refused_with(src, "an operation of 'wi_r4g9v.third.Cmp'");
}

/// …and where the carrier writes that member itself, the binding is the call `Cmp.above(a, b)`
/// at `Leaf`, which runs `Leaf`'s own `above` (kernel-language §5.1): `false`, where the default
/// answers `true`. The entry `Rel`'s dictionary holds is read again in the `Cmp[T = Leaf]`
/// instance it carries (`BoundMemberFrame::Instance`). R4G9V refused it at load.
#[test]
fn a_third_specs_member_the_carrier_writes_runs() {
    let src = r#"
namespace wi_r4g9v.thirdown
  import anthill.prelude.{Int64, Bool}
  sort Rel
    sort T = ?
    operation rel(a: T, b: T) -> Bool
  end
  sort Cmp
    sort T = ?
    operation cmp(a: T, b: T) -> Int64
    operation above(a: T, b: T) -> Bool = Int64.gt(cmp(a, b), 0)
  end
  sort Leaf
    import anthill.prelude.{Int64, Bool}
    entity leaf(v: Int64)
    provides Cmp[T = Leaf]
    operation cmp(a: Leaf, b: Leaf) -> Int64 = 1
    operation above(a: Leaf, b: Leaf) -> Bool = false
  end
  namespace Leaf
    provides Rel[T = Leaf, rel = Cmp.above]
  end
  operation viaRel[A](a: A, b: A) -> Bool requires Rel[T = A] = Rel.rel(a, b)
  operation byRel() -> Bool = viaRel(leaf(v: 1), leaf(v: 2))
  operation direct() -> Bool = Rel.rel(leaf(v: 1), leaf(v: 2))
end
"#;
    for entry in ["byRel", "direct"] {
        answers_bool(src, &format!("wi_r4g9v.thirdown.{entry}"), false);
    }
}

/// The ordering tower: `Float`, `Int64`, `String`, `Pair`, a carrier writing only `compare` for
/// `WeakOrd` (`Pw`) and one providing only `Ord` (`Po`), each driven through generic callers that
/// hold `PartialOrd`, `WeakOrd` and `Ord`.
const TOWER: &str = r#"
namespace wi_r4g9v.tower
  import anthill.prelude.{Int64, Bool, Float, String, PartialEq, Eq, PartialOrd, WeakOrd, Ord, Pair}
  import anthill.prelude.Pair.{pair}

  sort Pw
    import anthill.prelude.{Int64, Bool, PartialEq, Eq, WeakOrd}
    entity pw(x: Int64)
    provides PartialEq[Pw]
    provides Eq[Pw]
    provides WeakOrd[Pw]
    operation eq(a: Pw, b: Pw) -> Bool = match a case pw(ax) -> match b case pw(bx) -> PartialEq.eq(ax, bx)
    operation compare(a: Pw, b: Pw) -> Int64 = match a case pw(ax) -> match b case pw(bx) -> WeakOrd.compare(ax, bx)
  end
  sort Po
    import anthill.prelude.{Int64, Bool, PartialEq, Eq, Ord, WeakOrd}
    entity po(x: Int64)
    provides PartialEq[Po]
    provides Eq[Po]
    provides Ord[Po]
    operation eq(a: Po, b: Po) -> Bool = match a case po(ax) -> match b case po(bx) -> PartialEq.eq(ax, bx)
    operation compare(a: Po, b: Po) -> Int64 = match a case po(ax) -> match b case po(bx) -> WeakOrd.compare(ax, bx)
  end

  operation pGt[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gt(a, b)
  operation pGte[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gte(a, b)
  operation pLt[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.lt(a, b)
  operation pLte[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.lte(a, b)
  operation wGt[A](a: A, b: A) -> Bool requires WeakOrd[T = A] = PartialOrd.gt(a, b)
  operation wMax[A](a: A, b: A) -> A requires WeakOrd[T = A] = WeakOrd.max(a, b)
  operation wMin[A](a: A, b: A) -> A requires WeakOrd[T = A] = WeakOrd.min(a, b)
  operation oLt[A](a: A, b: A) -> Bool requires Ord[T = A] = PartialOrd.lt(a, b)
  operation oMax[A](a: A, b: A) -> A requires Ord[T = A] = WeakOrd.max(a, b)

  operation iW() -> Bool = wGt(2, 1)
  operation iMax() -> Int64 = wMax(3, 7)
  operation iOLt() -> Bool = oLt(1, 2)
  operation wpGt() -> Bool = pGt(pw(2), pw(1))
  operation wpLte() -> Bool = pLte(pw(2), pw(1))
  operation wpW() -> Bool = wGt(pw(2), pw(1))
  operation wpMax() -> Int64 = match wMax(pw(2), pw(5)) case pw(x) -> x
  operation wpMin() -> Int64 = match wMin(pw(2), pw(5)) case pw(x) -> x
  operation wpInfix() -> Bool = pw(2) > pw(1)
  operation opGt() -> Bool = pGt(po(2), po(1))
  operation opLt() -> Bool = oLt(po(1), po(2))
  operation opMax() -> Int64 = match oMax(po(4), po(1)) case po(x) -> x
  operation prGt() -> Bool = pGt(pair(fst: 1, snd: 2), pair(fst: 1, snd: 1))
  operation prMax() -> Int64 = match wMax(pair(fst: 1, snd: 2), pair(fst: 2, snd: 0)) case pair(f, s) -> f
  operation pfLt() -> Bool = pLt(pair(fst: 1.5, snd: 2), pair(fst: 1.5, snd: 3))
  operation pfNan() -> Bool = pLt(pair(fst: Float.nan, snd: 2), pair(fst: 1.5, snd: 3))
end
"#;

/// The host carriers through a caller holding `PartialOrd`, in a program of their own, so a
/// refusal of `TOWER`'s other callers does not reach them.
const HOST: &str = r#"
namespace wi_r4g9v.host
  import anthill.prelude.{Int64, Bool, Float, String, PartialOrd}
  operation pGt[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gt(a, b)
  operation pGte[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.gte(a, b)
  operation pLt[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.lt(a, b)
  operation pLte[A](a: A, b: A) -> Bool requires PartialOrd[T = A] = PartialOrd.lte(a, b)
  operation fGt() -> Bool = pGt(2.5, 1.5)
  operation fLteNan() -> Bool = pLte(Float.nan, 1.5)
  operation fGteNan() -> Bool = pGte(1.5, Float.nan)
  operation fInfix() -> Bool = 1.5 < 2.5
  operation iGt() -> Bool = pGt(2, 1)
  operation iInfix() -> Bool = 1 > 2
  operation sLt() -> Bool = pLt("a", "b")
end
"#;

/// `Float` and `Int64`/`String` keep their host comparisons, and `Float`'s `partialCompare`
/// makes a NaN operand unordered. CONTROL: these rows answered on the parent too (`Float`'s and
/// `Int64`'s comparisons are their own members); they pin that the tower change left them so.
#[test]
fn the_host_carriers_compare_as_before() {
    for (entry, want) in [
        ("fGt", true),
        ("fLteNan", false),
        ("fGteNan", false),
        ("fInfix", true),
        ("iGt", true),
        ("iInfix", false),
        ("sLt", true),
    ] {
        answers_bool(HOST, &format!("wi_r4g9v.host.{entry}"), want);
    }
}

/// A caller holding `WeakOrd` or `Ord` reaches `PartialOrd`'s comparisons through `WeakOrd`'s
/// provision of it, at `Int64` and at user carriers writing `compare` alone.
#[test]
fn a_total_order_is_a_partial_one() {
    for (entry, want) in [
        ("iW", true),
        ("iOLt", true),
        ("wpGt", true),
        ("wpLte", false),
        ("wpW", true),
        ("wpInfix", true),
        ("opGt", true),
        ("opLt", true),
        ("prGt", true),
    ] {
        answers_bool(TOWER, &format!("wi_r4g9v.tower.{entry}"), want);
    }
    for (entry, want) in [("iMax", 7), ("wpMax", 5), ("wpMin", 2), ("opMax", 4), ("prMax", 2)] {
        answers_int(TOWER, &format!("wi_r4g9v.tower.{entry}"), want);
    }
}

/// `Pair[Float, Int64]` is partially ordered, lexicographically, and a NaN component makes it
/// unordered. On the parent its `PartialOrd` was conditioned on `WeakOrd` of both components, so
/// these were load errors.
#[test]
fn a_pair_of_partial_orders_is_partially_ordered() {
    answers_bool(TOWER, "wi_r4g9v.tower.pfLt", true);
    answers_bool(TOWER, "wi_r4g9v.tower.pfNan", false);
}
