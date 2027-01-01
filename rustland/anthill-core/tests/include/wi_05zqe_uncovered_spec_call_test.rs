//! WI-20260929-05ZQE — A SPEC-OPERATION CALL AT A TYPE NO PROVISION COVERS IS REFUSED AT LOAD.
//!
//! Most of the ticket's spellings were closed on the way by other tickets (WI-20261105-P0QGF
//! re-measured them, 2026-11-13; the four rows of part 3 were measured refused on 98f63b20). Two
//! still loaded clean and failed at run time, and are this file's two parts:
//!
//!  1. A PROVISION HOLDS AT EVERY CHOICE OF ITS PROVIDER'S TYPE-VARS (decided with the user
//!     2026-12-15; kernel-language §8.7, replacing the 2026-10-01 reading of a binding at the
//!     receiver's own slots): `C = Car[V = Int64, W = V]` is every `Car` whose `V` is `Int64`. The
//!     member rule met the binding with the carrier at its own parameters, which read `V` off the
//!     receiver's `V` slot and covered `Car[V = Int64, W = Int64]` only, so the ticket's member
//!     `peek(c: Car[V = Int64, W = Int64])` was admitted — while the provider matcher answered a
//!     goal at `Car[V = Int64, W = String]` at `V := String`, and the call added a `String`. The
//!     member rule (`member_narrower_than_spec`, typing/signature.rs) now reads the binding as
//!     written, the provider's type-vars any type, and refuses that member; the projection reader
//!     (`own_provision_member_at`, typing/carrier.rs) reads a member at the argument's slots only
//!     for a type-var the carrier binding writes at its own slot. BACKED OUT (the meeting
//!     restored), MEASURED: part 1's three refusal rows fail, loading clean, and so do the rows
//!     this reading flipped in `wi_0rp29_member_rule_test` (three) and `wi_80zv8_written_carrier_test`
//!     (one); the two projection rows (a type-var at another slot, a higher-kinded head there) fail
//!     with the own-slot guard backed out, and nothing else does; the two spec-projection rows fail
//!     with the rule's reading at the choice (`ProjectionReader::declared_view`) backed out; the
//!     twins pass either way. The readers that still took a binding at the receiver's slots — the
//!     call binder (WI-593's `substitute_carrier_params`), the provider matcher's bare carrier at
//!     the carrier column, a projection off a concrete carrier — read it at the choice since
//!     WI-20261215-AEZR4 (`wi_aezr4_choice_at_receiver_test`).
//!  2. A SPEC OPERATION WITH A RESOLVER BUILTIN (`Additive.add`, `Multiplicative.mul`,
//!     `Divisible.div`, `EuclideanDomain.mod`, and `Additive.sub` beside its default body) at a
//!     carrier that provides its spec by no route: the builtin was read as a host implementation
//!     at every carrier, so `true + false` loaded and died "operation has no body", where
//!     `Additive.neg(true)` was refused. Every refusal in an operation body of such a carrier
//!     now asks `host_implements_at_any_carrier` (typing/dict.rs). BACKED OUT (`host_implements`
//!     asked in `unprovided_spec_at_carrier` again), MEASURED: the three rows of part 2 that
//!     name a builtin operator at `Bool` fail, loading clean, and the tuple row fails with
//!     `unprovided_spec_at_former` backed out; the controls pass either way. A RULE BODY, A QUERY
//!     AND A CONSTRAINT ask the same (decided with the user 2026-12-15, in this ticket): a
//!     builtin's call at the carriers it fixes is checked once the clause is walked, by the
//!     provider search, and refused as the operation body's is (`CarrierApplication::at_a_builtin`,
//!     typing/rule_requirements.rs), and the query route asks it of a goal it types for nothing
//!     else (`builtin_calls_at_fixed_carriers`). Each fails with its own site backed out. At a sort
//!     that IS an instance of the spec at other arguments the builtin answers nothing either, so
//!     there the call's own types must find a row (`builtin_finds_no_row`); the row for it fails
//!     with that question backed out.
//!
//! Part 3 pins the spellings the ticket listed as unmeasured, each refused with its covered twin
//! running — on the tree before this change too, by design: they guard the class against coming
//! back.

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, one_definite_int, pattern_last_ints,
    query_pattern_refusals, run_int64,
};

// ── part 1: a provision holds at every choice of its provider's type-vars ──────────────────

/// `Holder { peek(c: C) }` at `Car provides Holder[C = Car[V = Int64, W = V]]`, the member
/// `MEMBER`; `go` passes a `Car` typed `RECV`, built `VALUE`.
fn holder_program(member: &str, recv: &str, value: &str) -> String {
    format!(
        r#"
namespace wi05zqe.holder
  import anthill.prelude.{{Int64, String}}
  sort Holder
    sort C = ?
    operation peek(c: C) -> Int64
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Holder[C = Car[V = Int64, W = V]]
    {member}
  end
  operation g[X](b: Car[V = Int64, W = X]) -> Int64 requires Holder[C = Car[V = Int64, W = X]] = Holder.peek(b)
  operation go() -> Int64 =
    let b: {recv} = {value}
    Holder.peek(b)
  operation viaBracket() -> Int64 =
    let b: {recv} = {value}
    Holder[C = {recv}].peek(b)
  operation viaRequirement() -> Int64 = g({value})
end
"#
    )
}

/// The member the ticket's program writes: it takes only the `Car` whose `W` is `Int64`.
const NARROW: &str =
    "operation peek(c: Car[V = Int64, W = Int64]) -> Int64 = match c case car(v, w) -> v + w";
/// A member written as the binding: every `Car` whose `V` is `Int64`.
const WIDE: &str = "operation peek(c: Car[V = Int64, W = V]) -> Int64 = match c case car(v, w) -> v";

/// THE TICKET'S PROGRAM: `C = Car[V = Int64, W = V]` is every `Car` whose `V` is `Int64` — at `V =
/// String`, `Car[V = Int64, W = String]` — so a member taking `Car[V = Int64, W = Int64]` takes less
/// than its provision, and is refused at its declaration, whichever `Car` the program then passes.
/// FAILS with the meeting restored: the binding read at the receiver's own `V` slot covered only
/// `Car[V = Int64, W = Int64]`, the member was admitted, `go` ran to 7 over `car(v: 3, w: 4)` and,
/// over `car(v: 3, w: "s")` — which the provider matcher covers at `V = String` — added a `String`
/// at run time (MEASURED).
#[test]
fn a_member_narrower_than_its_provision_is_refused() {
    for (recv, value) in [
        ("Car[V = Int64, W = Int64]", "car(v: 3, w: 4)"),
        ("Car[V = Int64, W = String]", r#"car(v: 3, w: "s")"#),
    ] {
        assert_refused_naming(
            &load_errors_of(&holder_program(NARROW, recv, value)),
            &[
                "its own member 'peek' does not fit",
                "parameter 1 (`c: Car[V = Int64, W = Int64]`) takes less than the spec's",
            ],
            recv,
        );
    }
}

/// … AND ITS TWIN, a member as wide as the provision: it answers 3 over a `Car[V = Int64, W =
/// String]` and over a `Car[V = Int64, W = Int64]`, through the spec, a bracket, and a caller's
/// `requires`. Passes either way by design: the matcher reads the row at each choice, as before.
#[test]
fn a_member_as_wide_as_its_provision_runs_at_each_choice() {
    for (recv, value) in [
        ("Car[V = Int64, W = Int64]", "car(v: 3, w: 4)"),
        ("Car[V = Int64, W = String]", r#"car(v: 3, w: "s")"#),
    ] {
        let src = holder_program(WIDE, recv, value);
        for entry in ["go", "viaBracket", "viaRequirement"] {
            assert_eq!(run_int64(&src, &format!("wi05zqe.holder.{entry}")), Ok(3), "{recv}: {entry}");
        }
    }
}

/// `Holder { peek(c: C) }` at `P2 provides Holder[C = P2[A = B, B = A]]`, the member `MEMBER`; `go`
/// passes a `P2[A = Int64, B = String]`.
fn permuted_program(member: &str) -> String {
    format!(
        r#"
namespace wi05zqe.perm
  import anthill.prelude.{{Int64, String}}
  sort Holder
    sort C = ?
    operation peek(c: C) -> Int64
  end
  sort P2
    sort A = ?
    sort B = ?
    entity p2(a: A, b: B)
    provides Holder[C = P2[A = B, B = A]]
    {member}
  end
  operation go() -> Int64 =
    let b: P2[A = Int64, B = String] = p2(a: 1, b: "s")
    Holder.peek(b)
end
"#
    )
}

/// A PERMUTED BINDING, `C = P2[A = B, B = A]`, is every `P2` — at `A = a, B = b` the one holding
/// `b` then `a` — so a member taking only the `P2` whose two slots agree is refused, and one
/// written as the binding, or as `Self`, answers over a `P2[A = Int64, B = String]`. The refusal
/// FAILS with the meeting restored: read at the receiver's slots the binding covered only such a
/// `P2`, and that member was admitted.
#[test]
fn a_permuted_binding_covers_every_pair() {
    assert_refused_naming(
        &load_errors_of(&permuted_program("operation peek(c: P2[A = A, B = A]) -> Int64 = 1")),
        &["its own member 'peek' does not fit", "parameter 1 (`c: P2[A = A, B = A]`) takes less"],
        "a member at the diagonal only",
    );
    for (member, want) in [
        ("operation peek(c: P2[A = B, B = A]) -> Int64 = 2", 2),
        ("operation peek(c: Self) -> Int64 = 3", 3),
    ] {
        assert_eq!(run_int64(&permuted_program(member), "wi05zqe.perm.go"), Ok(want), "{member}");
    }
}

/// `Storage { C, Val; get(s: C) -> Val }` and `Wrap { T; wrap(v: T) }` providing it at `C =
/// CARRIER, Val = T`, with `get(s: Self) -> T = s.v`; `go` reads a `Wrap[T = Int64]`.
fn wrap_program(carrier: &str) -> String {
    format!(
        r#"
namespace wi05zqe.wrapped
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(s: C) -> Val
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    provides Storage[C = {carrier}, Val = T]
    operation get(s: Self) -> T = s.v
  end
  operation go() -> Int64 = Storage.get(wrap(v: 1))
end
"#
    )
}

/// A BARE PROVIDER BESIDE ITS OWN TYPE-VAR, `Storage[C = Wrap, Val = T]`, is every `Wrap` (proposal
/// 070: a bare name is the sort at `?`) with a `Val` of its own at each choice — so the provision
/// says `Storage.get` over a `Wrap[T = Int64]` may answer a `String`, and `get(s: Self) -> T`, the
/// wrap's own element, takes less: refused (decided with the user 2026-12-15). `C = Self` ties the
/// two, and the same member answers 1. The refusal FAILS with the meeting restored, which took the
/// bare name's `?` for the receiver's own `T`.
#[test]
fn a_bare_provider_beside_its_own_type_var_is_every_provider() {
    assert_refused_naming(
        &load_errors_of(&wrap_program("Wrap")),
        &["'wi05zqe.wrapped.Wrap' provides 'wi05zqe.wrapped.Storage' but its own member 'get' does not fit"],
        "C = Wrap beside Val = T",
    );
    assert_eq!(run_int64(&wrap_program("Self"), "wi05zqe.wrapped.go"), Ok(1));
}

/// `Storage { C, Val }` (no operation) at `Car provides Storage[C = Car[V = Int64, W = V], Val =
/// V]`, and `k[P](x: P, s: P.Val) requires Storage[C = P]`; `go` calls `k(car(v: 1, w: "s"), ARG)`.
fn projection_program(arg: &str) -> String {
    format!(
        r#"
namespace wi05zqe.proj
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Storage[C = Car[V = Int64, W = V], Val = V]
  end
  operation k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3
  operation go() -> Int64 = k(car(v: 1, w: "s"), {arg})
end
"#
    )
}

/// A MEMBER READ OFF THE PROVISION AT THE ARGUMENT is the type-var at the choice the argument is:
/// over a `Car[V = Int64, W = String]`, `V` is `String` (it stands in `W`'s slot), so `P.Val` is a
/// `String` — `k(…, "t")` runs, `k(…, 5)` is refused. FAILS with the projection reader's own-slot
/// guard (`names_only_own_slotted_params`, typing/carrier.rs) backed out: read at the receiver's `V`
/// slot, `P.Val` was its `Int64`, and the two verdicts were the other way round (MEASURED).
#[test]
fn a_member_read_at_the_argument_is_the_type_var_at_that_choice() {
    assert_eq!(run_int64(&projection_program(r#""t""#), "wi05zqe.proj.go"), Ok(3));
    assert_refused_naming(
        &load_errors_of(&projection_program("5")),
        &["k.s (op-arg)", "expected String, got Int64"],
        "P.Val at a Car whose W is a String",
    );
}

/// … AND A HIGHER-KINDED TYPE-VAR WRITTEN AT ANOTHER SLOT is not the receiver's argument for it
/// either: under `C = Wrap2[G = Option, H = G]`, at a `Wrap2[G = Option, H = List]` the choice is
/// `G = List`, so `Val = G[T = Int64]` is `List[T = Int64]` — `k(mkw(), [5])` runs, and `k(mkw(),
/// some(5))` is refused for it. FAILS with the reader's own-slot guard backed out, which read `G`
/// off the receiver's `G` slot and ran `some(5)` to 3 (MEASURED; found by /code-review: the first
/// guard saw no higher-kinded head). (Until WI-20261215-AEZR4 read the provider's type-vars at the
/// choice the carrier binding matched against the receiver says, the guard left `P.Val` unread
/// here, and `[5]` was refused too, "`P.Val` does not read at this call".)
#[test]
fn a_higher_kinded_type_var_read_at_the_argument_is_not_its_slot() {
    let src = |arg: &str| {
        r#"
namespace wi05zqe.hk
  import anthill.prelude.{Int64, String, List, Option}
  import anthill.prelude.Option.{some}
  sort Storage
    sort C = ?
    sort Val = ?
  end
  sort Wrap2[G[T], H[T]]
    entity wrap2(v: G[T = Int64], w: H[T = Int64])
    provides Storage[C = Wrap2[G = Option, H = G], Val = G[T = Int64]]
  end
  operation k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3
  operation mkw() -> Wrap2[G = Option, H = List] = wrap2(v: some(1), w: [2])
  operation go() -> Int64 = k(mkw(), ARG)
end
"#
        .replace("ARG", arg)
    };
    assert_refused_naming(
        &load_errors_of(&src("some(5)")),
        &["k.s (op-arg)", "expected List[T = Int64], got Option[T = Int64]"],
        "a higher-kinded type-var written at another slot",
    );
    assert_eq!(run_int64(&src("[5]"), "wi05zqe.hk.go"), Ok(3));
}

/// `Storage { C, Val; get(c: C, k: c.Val) }` at `Car provides Storage[C = Car[V = Int64, W = V],
/// Val = V]`, its member taking `K`, and a caller `kk[P](x: P, s: P.Val) requires Storage[C = P]`
/// calling the spec; `go` is `kk(car(v: 1, w: "s"), "t")`.
fn spec_projection_program(k: &str) -> String {
    format!(
        r#"
namespace wi05zqe.specproj
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(c: C, k: c.Val) -> Int64
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Storage[C = Car[V = Int64, W = V], Val = V]
    operation get(c: Car[V = Int64, W = V], k: {k}) -> Int64 = 1
  end
  operation kk[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = Storage.get(x, s)
  operation go() -> Int64 = kk(car(v: 1, w: "s"), "t")
end
"#
    )
}

/// … AND THE SPEC'S OWN PROJECTION OF IT, compared with a member: `k: c.Val` behind `C = Car[V =
/// Int64, W = V], Val = V` is `V` at each choice, so a member taking `k: Int64` takes less and is
/// refused, and one taking `k: V` answers `kk(car(v: 1, w: "s"), "t")` — `P.Val` the `W` slot's
/// `String` — with 1. The refusal FAILS with the rule's own-provision reading at the choice
/// (`ProjectionReader::declared_view`, typing/signature.rs) backed out: read at the receiver's `V`
/// slot on the spec's side too, the `Int64` member was admitted and the call handed it the `"t"`
/// (found by /code-review, MEASURED). (A member written `k: c.Val` itself is admitted since
/// WI-20261215-AEZR4, its own projection read at the choice as its body reads it.)
#[test]
fn a_spec_projection_is_read_at_the_choice() {
    assert_refused_naming(
        &load_errors_of(&spec_projection_program("Int64")),
        &["its own member 'get' does not fit", "parameter 2 (`k: Int64`) takes less than the spec's"],
        "a member fixing the projection's type",
    );
    assert_eq!(run_int64(&spec_projection_program("V"), "wi05zqe.specproj.go"), Ok(1));
}

/// … THE SAME BESIDE A SELF-RECEIVER: in `op(s: Self, c: C, k: c.Val)` the projected `c` is
/// declared at `C`, so `c.Val` is `V` at each choice there too — the member taking `k: Int64` is
/// refused and the one taking `k: V` loads, as at a carrier-param receiver. Keyed on the
/// operation's receiver, the rule read `c.Val` at the slot here and gave the two the opposite
/// verdicts (found by /code-review, MEASURED). FAILS with the receiver's declaration no view
/// (`ProjectionReader::declared_view`) backed out. The call reads it so too since
/// WI-20261215-AEZR4 (`ProjectionOwner::column`): `Storage.op(s, car(v: 1, w: "s"), "t")` answers
/// 4 and `5` is refused there. FAILS with that column backed out: `c.Val` read at the slot, "op.k
/// (op-arg): expected Int64, got String" for the `"t"` (MEASURED).
/// (`s`, the provider itself, is the choice its own slots say: at `car(v: "a", w: 3)` it is `V =
/// String`, so `C` is `Car[V = Int64, W = String]`; a `car(v: 2, w: 3)` would hold `c` to `W =
/// Int64`.)
#[test]
fn a_spec_projection_beside_a_self_receiver_is_read_at_the_choice() {
    let program = |k: &str, arg: &str| {
        format!(
            r#"
namespace wi05zqe.selfproj
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
    operation op(s: Self, c: C, k: c.Val) -> Int64
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Storage[C = Car[V = Int64, W = V], Val = V]
    operation op(s: Self, c: Car[V = Int64, W = V], k: {k}) -> Int64 = 4
  end
  operation go() -> Int64 = Storage.op(car(v: "a", w: 3), car(v: 1, w: "s"), {arg})
end
"#
        )
    };
    assert_refused_naming(
        &load_errors_of(&program("Int64", r#""t""#)),
        &["its own member 'op' does not fit", "parameter 3 (`k: Int64`) takes less than the spec's"],
        "beside a self-receiver",
    );
    assert_eq!(run_int64(&program("V", r#""t""#), "wi05zqe.selfproj.go"), Ok(4));
    assert_refused_naming(
        &load_errors_of(&program("V", "5")),
        &["op.k (op-arg)", "expected String, got Int64"],
        "the spec call at the choice",
    );
}

// Two own provisions at two applications of the carrier (`Show[T = Box[E = Int64]]` beside
// `Show[T = Box[E = String]]`) are two rows, each grounded at its own goal:
// `wi_cxr5b_one_provider_test::own_provisions_the_provider_heads_apart_are_two_carriers`
// answers 2 and 21, and is the control that the grounding reads one row at a time.

// ── part 2: a resolver builtin at a carrier that provides its spec by no route ─────────────

/// `go2()` written `BODY` at the result type `TY`, and `go` reading it.
fn bool_program(ty: &str, body: &str) -> String {
    format!(
        r#"
namespace wi05zqe.builtin
  import anthill.prelude.{{Int64, String, Bool, Additive, Multiplicative, Divisible, EuclideanDomain}}
  operation go2() -> {ty} = {body}
  operation go() -> Int64 = 0
end
"#
    )
}

fn assert_refused_at_bool(body: &str, spec: &str) {
    assert_refused_naming(
        &load_errors_of(&bool_program("Bool", body)),
        &[
            &format!("`anthill.prelude.Bool` provides no `anthill.prelude.{spec}`"),
            &format!("declare `provides anthill.prelude.{spec}[T = anthill.prelude.Bool]`"),
        ],
        body,
    );
}

/// `Additive.add(true, false)` and `true + false`, with nothing providing `Additive` at `Bool`:
/// refused at load naming `Bool` and the provision to declare. Both loaded clean before and
/// died at run time, "operation has no body: anthill.prelude.Additive.add" (MEASURED). FAIL when
/// part 2 is backed out.
#[test]
fn an_addition_at_a_carrier_providing_no_additive_is_refused() {
    assert_refused_at_bool("Additive.add(true, false)", "Additive");
    assert_refused_at_bool("true + false", "Additive");
}

/// `sub` carries the builtin AND the spec's default body: it loaded clean and died inside the
/// body, "internal evaluator error: var_ref(__req_self) unbound in requirement position"
/// (MEASURED). FAILS when part 2 is backed out.
#[test]
fn a_subtraction_at_a_carrier_providing_no_additive_is_refused() {
    assert_refused_at_bool("Additive.sub(true, false)", "Additive");
    assert_refused_at_bool("true - false", "Additive");
}

/// The other three operators with a builtin, each at the spec its operator names. FAILS when
/// part 2 is backed out.
#[test]
fn the_other_builtin_operators_at_a_carrier_providing_no_spec_are_refused() {
    assert_refused_at_bool("true * false", "Multiplicative");
    assert_refused_at_bool("true / false", "Divisible");
    assert_refused_at_bool("true % false", "EuclideanDomain");
}

/// A TUPLE OPERAND, `(1, 2) + (3, 4)`: no provision of `Additive` answers at the tuple, and the
/// builtin computes none. Loaded and died "operation has no body: Additive.add" (MEASURED,
/// found by /code-review). FAILS with `unprovided_spec_at_former` asking `host_implements` again.
#[test]
fn an_addition_at_a_tuple_is_refused() {
    assert_refused_naming(
        &load_errors_of(&bool_program("(Int64, Int64)", "(1, 2) + (3, 4)")),
        &["Additive[T = (_1: Int64, _2: Int64)]", "a tuple or an arrow"],
        "(1, 2) + (3, 4)",
    );
}

/// IN A RULE BODY AS IN AN OPERATION BODY: `?x = Additive.add(true, false)`, `?x = true +
/// false` and `?x <=> (1, 2) + (3, 4)` are refused at load naming the carrier, as `?x =
/// Additive.neg(true)` already was. Each loaded and answered a residual goal, `eq(?_, add(true,
/// false))` (MEASURED). FAILS with the rule-body pass exempting the builtin again
/// (`check_one_spec_op_requirement`); `neg`'s row passes either way.
#[test]
fn a_builtin_operator_at_a_non_instance_in_a_rule_body_is_refused() {
    // An operand of `=` takes a value whose type is proven, so the head writes the type of `?x`.
    for (x, body, carrier) in [
        ("?x: Bool", "?x = Additive.add(true, false)", "`anthill.prelude.Bool` provides no `anthill.prelude.Additive`"),
        ("?x: Bool", "?x = true + false", "`anthill.prelude.Bool` provides no `anthill.prelude.Additive`"),
        ("?x", "?x <=> (1, 2) + (3, 4)", "Additive[T = (_1: Int64, _2: Int64)]"),
        ("?x: Bool", "?x = Additive.neg(true)", "`anthill.prelude.Bool` provides no `anthill.prelude.Additive`"),
    ] {
        let program = format!(
            r#"
namespace wi05zqe.rule
  import anthill.prelude.{{Int64, Bool, Additive}}
  rule s({x}) :- {body}
end
"#
        );
        assert_refused_naming(&load_errors_of(&program), &[carrier], body);
    }
}

/// IN A QUERY AND A CONSTRAINT TOO: `?x <=> true + false` and `?x <=> (1, 2) + (3, 4)` asked
/// as queries, and a constraint `?y = true + false`, are refused where they are read. The two
/// queries answered a residual goal (MEASURED): the query route types a goal for the calls
/// owing a dictionary, which a builtin's is not. FAILS with either backed out, MEASURED: the
/// queries with the route's builtin check (`builtin_calls_at_fixed_carriers`) asked nowhere, the
/// constraint — typed as a clause is — with the rule-body pass's.
#[test]
fn a_builtin_operator_at_a_non_instance_in_a_query_or_constraint_is_refused() {
    let mut kb = load_kb_with(
        r#"
namespace wi05zqe.query
  import anthill.prelude.{Int64, Bool}
  fact flag(true)
end
"#,
    );
    for (pattern, carrier) in [
        ("?x <=> true + false", "`anthill.prelude.Bool` provides no `anthill.prelude.Additive`"),
        ("?x <=> (1, 2) + (3, 4)", "Additive[T = (_1: Int64, _2: Int64)]"),
    ] {
        assert_refused_naming(&query_pattern_refusals(&mut kb, pattern), &[carrier], pattern);
    }
    assert_eq!(pattern_last_ints(&mut kb, "2 + 3 <=> ?x"), [5]);
    assert_refused_naming(
        &load_errors_of(
            r#"
namespace wi05zqe.constraint
  import anthill.prelude.{Int64, Bool}
  fact flag(true)
  constraint never: ?y = true + false :- flag(?y)
end
"#,
        ),
        &["`anthill.prelude.Bool` provides no `anthill.prelude.Additive`"],
        "a constraint's `true + false`",
    );
}

/// CONTROL: arithmetic over the variables of a rule head computes, each with its type written
/// (WI-20261221-KRBX3: with no type written the rule is refused). Passes either way by design.
#[test]
fn rule_body_arithmetic_over_variables_computes() {
    let mut kb = load_kb_with(
        r#"
namespace wi05zqe.open_rule
  import anthill.prelude.{Int64}
  rule sum(?a: Int64, ?b: Int64, ?c) :- ?c <=> ?a + ?b
  rule prod(?a: Int64, ?b: Int64, ?c) :- ?c <=> ?a * ?b
  rule five(?c: Int64) :- sum(2, 3, ?c)
  rule twenty(?c: Int64) :- prod(4, 5, ?c)
end
"#,
    );
    assert_eq!(one_definite_int(&mut kb, "wi05zqe.open_rule.five"), Some(5));
    assert_eq!(one_definite_int(&mut kb, "wi05zqe.open_rule.twenty"), Some(20));
}

/// A WITNESS AT EVERY TYPE (`AnyAdd provides Additive[T = E]`) is an instance at `Bool` too:
/// `true + false` loads in an operation body and runs the witness's member, and loads in a rule
/// body, the refusal reaching only a carrier the resolution finds no provider at. Passes either
/// way by design: it guards the refusal against a carrier no carrier reader sees as an
/// instance.
#[test]
fn a_witness_at_every_type_answers_a_builtin_operator() {
    let program = r#"
namespace wi05zqe.anyadd
  import anthill.prelude.{Int64, Bool, Additive}
  sort AnyAdd
    sort E = ?
    provides Additive[T = E]
    operation add(a: E, b: E) -> E = a
    operation neg(a: E) -> E = a
    operation zero() -> E = zero()
  end
  rule s(?x: Bool) :- ?x <=> true + false
  operation go2() -> Bool = true + false
  operation go() -> Int64 = if go2() then 1 else 0
end
"#;
    assert_eq!(run_int64(program, "wi05zqe.anyadd.go"), Ok(1));
}

/// … BUT A WITNESS'S OWN `requires` holds where it answers: under `AnyAdd requires Numeric[T =
/// E]`, `true + false` is refused in a rule body as in an operation body — `Numeric[T = Bool]`
/// holds nowhere. A first cut read such a witness off its row's shape and let the rule load
/// (found by /code-review). Passes either way by design (refused on the tree before too, at the
/// dispatch the rule is typed with).
#[test]
fn a_witness_whose_requirement_fails_answers_nothing() {
    let program = r#"
namespace wi05zqe.condadd
  import anthill.prelude.{Int64, Bool, Additive, Numeric}
  sort AnyAdd
    sort E = ?
    requires Numeric[T = E]
    provides Additive[T = E]
    operation add(a: E, b: E) -> E = a
    operation neg(a: E) -> E = a
    operation zero() -> E = zero()
  end
  rule s(?x: Bool) :- ?x <=> true + false
end
"#;
    assert_refused_naming(&load_errors_of(program), &["Numeric[T = anthill.prelude.Bool]"], "AnyAdd's requires");
}

/// CONTROL: a spec operation with no builtin was refused before and is refused the same way —
/// `Additive.neg(true)`, and the ticket's `Additive.zero[T = String]()`, whose argument-less call
/// names its carrier only in the bracket. Passes either way by design.
#[test]
fn a_spec_operation_with_no_builtin_is_refused_as_before() {
    assert_refused_at_bool("Additive.neg(true)", "Additive");
    assert_refused_naming(
        &load_errors_of(&bool_program("String", "Additive.zero[T = String]()")),
        &[
            "`anthill.prelude.String` provides no `anthill.prelude.Additive`",
            "declare `provides anthill.prelude.Additive[T = anthill.prelude.String]`",
        ],
        "Additive.zero[T = String]()",
    );
}

/// CONTROL: the carriers the builtins compute, and a user carrier that provides `Additive` with
/// members of its own, run as before. Passes either way by design: it guards the refusal against
/// reaching a carrier that IS an instance.
#[test]
fn arithmetic_at_carriers_that_provide_the_spec_runs() {
    let program = r#"
namespace wi05zqe.ctrl
  import anthill.prelude.{Int64, Float, BigInt, Additive}
  import anthill.prelude.BigInt.{to_bigint, to_int}
  import anthill.prelude.Option.{some, none}
  sort Money
    entity money(c: Int64)
    provides Additive[T = Money]
    operation add(a: Money, b: Money) -> Money =
      match a case money(x) -> match b case money(y) -> money(c: x + y)
    operation neg(a: Money) -> Money = match a case money(x) -> money(c: 0 - x)
    operation zero() -> Money = money(c: 0)
  end
  operation cents() -> Int64 = match money(c: 700) + money(c: 25) case money(c) -> c
  operation big() -> Int64 =
    match to_int(to_bigint(40) * to_bigint(2) - to_bigint(80) / to_bigint(4))
      case some(n) -> n
      case none -> 0
  operation go() -> Int64 =
    (2 + 3) * 4 - 7 / 7 + 10 % 3 + cents() + big() + (if 1.5 + 2.5 > 3.9 then 1000 else 0)
end
"#;
    // 20 - 1 + 1 + 725 + 60 + 1000
    assert_eq!(run_int64(program, "wi05zqe.ctrl.go"), Ok(1805));
}

/// `Box` providing `Additive` at `Box[T = Int64]` only, with `addi` adding two of those, then
/// `EXTRA`; `go` runs `addi`.
fn box_additive_program(extra: &str) -> String {
    format!(
        r#"
namespace wi05zqe.boxadd
  import anthill.prelude.{{Int64, Bool}}
  sort Box
    sort T = ?
    entity box(v: T)
    provides anthill.prelude.Additive[T = Box[T = Int64]]
    operation add(a: Box[T = Int64], b: Box[T = Int64]) -> Box[T = Int64] =
      match a case box(x) -> match b case box(y) -> box(v: x + y)
    operation neg(a: Box[T = Int64]) -> Box[T = Int64] = match a case box(x) -> box(v: 0 - x)
    operation zero() -> Box[T = Int64] = box(v: 0)
  end
{extra}
  operation addi(a: Box[T = Int64], b: Box[T = Int64]) -> Box[T = Int64] = a + b
  operation go() -> Int64 = match addi(box(v: 2), box(v: 3)) case box(v) -> v
end
"#
    )
}

/// A BUILTIN OPERATOR AT A SORT THAT PROVIDES ITS SPEC ONLY AT OTHER ARGUMENTS: `a + b` over
/// `Box[T = Bool]`, `Box` providing `Additive` at `Box[T = Int64]`, is refused at load — in an
/// operation body and in a rule body alike — and the `Box[T = Int64]` twin answers 5. The builtin
/// computes the host carriers only, so the call's own types must find a row; the leniency for a
/// carrier that is an instance at some binding holds only where the search cannot decide
/// (`builtin_finds_no_row`, typing/dict.rs). FAILS with that question backed out: both loaded, and
/// a call of `addb` died "operation has no body" (found by /code-review, MEASURED).
#[test]
fn a_builtin_operator_at_a_sort_providing_its_spec_elsewhere_is_refused() {
    for (what, extra) in [
        ("an operation body", "  operation addb(a: Box[T = Bool], b: Box[T = Bool]) -> Box[T = Bool] = a + b"),
        ("a rule body", "  rule twice(?z) :- ?a <=> box(v: true), ?z <=> ?a + ?a"),
    ] {
        assert_refused_naming(
            &load_errors_of(&box_additive_program(extra)),
            &["Additive.add.requires", "Box[T = anthill.prelude.Bool]"],
            what,
        );
    }
    assert_eq!(run_int64(&box_additive_program(""), "wi05zqe.boxadd.go"), Ok(5));
}

// ── part 3: the spellings the ticket listed unmeasured — pinned, each with its twin ─────────

/// A self-receiver whose other parameter is bound to the carrier at OTHER arguments,
/// `Coll[C = Car[V = Int64]]`: `Coll.mix(k1, 5)` and `Coll.mix(k1, car(v: "s"))` refused, the
/// covered `car(v: 6)` answering 7. Passes either way by design (measured refused on 98f63b20).
#[test]
fn a_binding_at_other_arguments_holds_the_call() {
    let program = |arg: &str| {
        format!(
            r#"
namespace wi05zqe.coll
  import anthill.prelude.{{Int64, String}}
  sort Coll
    sort C = ?
    operation size(c: C, k: Int64) -> Int64
    operation mix(s: Self, c: C) -> Int64
  end
  sort Car
    sort V = ?
    entity car(v: V)
    provides Coll[C = Car[V = Int64]]
    operation size(c: Car[V = Int64], k: Int64) -> Int64 = c.v + k
    operation mix(s: Self, c: Car[V = Int64]) -> Int64 = c.v + 1
  end
  operation go() -> Int64 =
    let k1: Car[V = Int64] = car(v: 1)
    Coll.mix(k1, {arg})
end
"#
        )
    };
    assert_refused_naming(
        &load_errors_of(&program("5")),
        &["expected Car[V = Int64], got Int64"],
        "Coll.mix(k1, 5)",
    );
    assert_refused_naming(
        &load_errors_of(&program(r#"car(v: "s")"#)),
        &["expected Car[V = Int64], got Car[V = String]"],
        "Coll.mix over another instance",
    );
    assert_eq!(run_int64(&program("car(v: 6)"), "wi05zqe.coll.go"), Ok(7));
}

/// A WRITTEN WILDCARD, `Sp[T = Car[V = ?]]`, is any `Car` and nothing else: `Sp.both(k1, 5)`
/// refused, `Sp.both(k1, car(v: "s"))` answering 2. Passes either way by design.
#[test]
fn a_written_wildcard_admits_any_instance_and_nothing_else() {
    let program = |arg: &str| {
        format!(
            r#"
namespace wi05zqe.wild
  import anthill.prelude.{{Int64, String}}
  sort Sp
    sort T = ?
    operation both(s: Self, o: T) -> Int64
  end
  sort Car
    sort V = ?
    entity car(v: V)
    provides Sp[T = Car[V = ?]]
    operation both(s: Self, o: Car[V = ?]) -> Int64 = match o case car(_) -> 2
  end
  operation go() -> Int64 =
    let k1: Car[V = Int64] = car(v: 1)
    Sp.both(k1, {arg})
end
"#
        )
    };
    assert_refused_naming(&load_errors_of(&program("5")), &["got Int64"], "Sp.both(k1, 5)");
    assert_eq!(run_int64(&program(r#"car(v: "s")"#), "wi05zqe.wild.go"), Ok(2));
}

/// A FOREIGN SORT'S BARE NAME, `Zip[A = List]`, is any `List`: `Zip.zz(k1, 5)` refused,
/// `Zip.zz(k1, ["a", "b"])` answering 2. Passes either way by design.
#[test]
fn a_foreign_bare_name_admits_any_instance_of_that_sort() {
    let program = |arg: &str| {
        format!(
            r#"
namespace wi05zqe.foreign
  import anthill.prelude.{{Int64, String, List}}
  sort Zip
    sort A = ?
    operation zz(s: Self, a: A) -> Int64
  end
  sort Car
    sort V = ?
    entity car(v: V)
    provides Zip[A = List]
    operation zz(s: Self, a: List) -> Int64 = List.length(a)
  end
  operation go() -> Int64 =
    let k1: Car[V = Int64] = car(v: 1)
    Zip.zz(k1, {arg})
end
"#
        )
    };
    assert_refused_naming(
        &load_errors_of(&program("5")),
        &["expected List[T = ?T], got Int64"],
        "Zip.zz(k1, 5)",
    );
    assert_eq!(run_int64(&program(r#"["a", "b"]"#), "wi05zqe.foreign.go"), Ok(2));
}

/// AN OPERATION WITH NO RECEIVER, `Mon2.pair(a: T, b: T)` at `Mon2[T = Car[V = Int64]]`: over two
/// `Car[V = String]`s refused, naming the requirement at that instance; over two `Car[V =
/// Int64]`s answering 7. Passes either way by design.
#[test]
fn a_receiverless_operation_is_held_to_its_provision() {
    let program = |a: &str, b: &str| {
        format!(
            r#"
namespace wi05zqe.mon
  import anthill.prelude.{{Int64, String}}
  sort Mon2
    sort T = ?
    operation pair(a: T, b: T) -> Int64
  end
  sort Car
    sort V = ?
    entity car(v: V)
    provides Mon2[T = Car[V = Int64]]
    operation pair(a: Car[V = Int64], b: Car[V = Int64]) -> Int64 = a.v + b.v
  end
  operation go() -> Int64 = Mon2.pair({a}, {b})
end
"#
        )
    };
    assert_refused_naming(
        &load_errors_of(&program(r#"car(v: "a")"#, r#"car(v: "b")"#)),
        &["pair", "Car[V = ", "String]"],
        "Mon2.pair over two instances the clause does not cover",
    );
    assert_eq!(run_int64(&program("car(v: 3)", "car(v: 4)"), "wi05zqe.mon.go"), Ok(7));
}
