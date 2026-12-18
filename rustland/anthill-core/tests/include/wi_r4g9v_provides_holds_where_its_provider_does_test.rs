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
//! /code-review: the three `…_refused_until_p0r3n` rows load.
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
/// writes one (kernel-language §5.1). Not every reader of a dispatch took it, so until
/// WI-20261216-P0R3N chooses the member where the dictionary is built the program is refused at
/// load, naming the repair (decided with the user 2026-12-17). Found by /code-review: the eta
/// route, the SLD bridge and `frame_through_dictionary` ended in an internal error where the
/// main evaluator route ran `Pt.above`.
#[test]
fn a_carriers_own_member_is_refused_until_p0r3n() {
    let src = cmp_program("wi_r4g9v.own", "operation above(a: Pt, b: Pt) -> Bool = false", "");
    refused_with(&src, "'wi_r4g9v.own.Pt' writes its own `above`, and has 'wi_r4g9v.own.Rel' only through");
}

/// A type writing an operation of `PartialOrd` beside the `PartialOrd` it has only through
/// `WeakOrd` — the member would be passed over for `PartialOrd`'s default, silently (found by
/// /code-review). Refused until P0R3N; the repair the error names, `provides PartialOrd`
/// written on the type, loads and runs the member.
#[test]
fn a_comparison_of_its_own_beside_weak_ord_is_refused_until_p0r3n() {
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
  operation viaP() -> Bool = pGt(pw(2), pw(1))
end
"#
        )
    };
    refused_with(
        &program(""),
        "'wi_r4g9v.owngt.Pw' writes its own `gt`, and has 'anthill.prelude.PartialOrd' only through",
    );
    let repaired = program("    provides PartialOrd[T = Pw, partialCompare = WeakOrd.partialCompareByCompare]\n");
    answers_bool(&repaired, "wi_r4g9v.owngt.viaP", false);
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

/// …and where the carrier writes that member itself, the binding would run the third spec's
/// default and not the carrier's own: refused until P0R3N, naming the binding to write.
#[test]
fn a_third_specs_member_the_carrier_writes_is_refused_until_p0r3n() {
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
end
"#;
    refused_with(src, "and writes its own `above`, which that binding does not run yet");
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
