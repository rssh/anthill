//! WI-20261215-AEZR4 — A RECEIVER IS THE CHOICE OF ITS PROVIDER'S TYPE-VARS ITS CARRIER BINDING
//! SAYS.
//!
//! A provision holds at every choice of its provider's type-vars (kernel-language §8.7, since
//! WI-20260929-05ZQE). Which choice a call's receiver is, is the carrier binding — the binding of
//! the spec parameter the receiver is typed by — matched against the receiver's type
//! (`ProviderChoice`, typing/signature.rs): under `To = Pair[A = B, B = A]` a `Pair[A = String, B
//! = Int64]` is `A = Int64, B = String`. Three readers took the type-vars off the receiver's own
//! slots by name instead — the choice only where the binding writes each at its own slot
//! (`Self`) — and each refused calls the provision covers:
//!
//!  1. THE CALL BINDER (`bind_spec_params_from_carrier_param`, WI-593's substitution): part 1.
//!  2. THE PROVIDER MATCHER, whose arm (2.5) aligned a bare provider head at the spec's carrier
//!     column with the goal's slots: part 2. A bare name is any instance (proposal 070 §1.3). The
//!     rows that leaned on the arm — the derived `PartialEq`/`Eq`/`Hash`/`NonEq`/`TypeValue`/
//!     `SortDomain`, whose conditions name the provider's type-vars — are written at the carrier's
//!     own parameters (`eq_derive::carrier_at_own_params`). The ticket's own row for this reader
//!     (`k(wrap(v: 1), "s")` under an operation-free `Storage`) never reached the arm — such a spec
//!     has no carrier column — and its refusal was the call binder's; decided with the user
//!     2026-12-15 that it stays refused, as the same call is behind a written `Val = ?` (G36KK):
//!     nothing at the call says which type `P.Val` is.
//!  3. A PROJECTION OFF A CONCRETE CARRIER (`provision_lends_binding`, and the member's own reading
//!     `ProjectionReader::read_unowned`, which move together): part 3.
//!
//! BACKED OUT, MEASURED (each alone):
//!  * the call binder at the receiver's slots — `swap_rows` (`unswap`: "requirement … cannot be
//!    supplied"), `rel_rows` ("op.d (op-arg): expected Int64, got String"), `bare_carrier_rows`
//!    (the binder read the bare `Wrap`'s `T` off the receiver too: "get.k (op-arg): expected Int64,
//!    got String"), `member_projection_rows` (the spec call's requirement at `Val = Int64` "cannot
//!    be supplied") and `open_member_rows` (the ticket's "k.s (op-arg): expected Int64, got String")
//!    fail;
//!  * the matcher's arm (2.5) restored — `bare_carrier_rows` ("no row of it answers at these
//!    bindings") fails;
//!  * the projection readers at the receiver's slots — `projection_rows` ("f.k (op-arg): expected
//!    Int64, got String") and `member_projection_rows` ("takes less than the spec's") fail; the
//!    call's reading at the column a receiver is declared at (`ProjectionOwner::column`) alone —
//!    `member_projection_rows` ("get.k (op-arg): expected Int64, got String") and
//!    `wi_05zqe_uncovered_spec_call_test`'s self-receiver row fail.
//!
//! A type-var no binding contains, refused at an unbracketed call by the named-provider rule
//! (`a_type_var_no_binding_contains_is_fixed_by_a_bracket`), fails with `open_parameters_read`'s
//! exemption of a provider with values of its own restored, and arm (2a)'s reading
//! of a provider at a spec's column (`a_list_of_lists_is_a_stream`, `wi_rdns4`) with its own.
//!
//! Passing either way by design: `Swap.swap(p)` (a `Self` binding reads the slots), the `Val =
//! ?` row of `open_member_rows`, `a_type_var_a_binding_writes_is_the_calls_to_fix` and
//! `two_bindings_containing_one_type_var_fix_it_once`.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

// ── part 1: the call binder ────────────────────────────────────────────────────────────────

/// `Swap { From, To; swap(x: From) -> To; unswap(y: To) -> From }` at `Pair provides Swap[From =
/// Self, To = Pair[A = B, B = A]]`; `go` is `GO`.
fn swap_program(go: &str) -> String {
    r#"
namespace aezr4.swap
  import anthill.prelude.{Int64, String}
  sort Swap
    sort From = ?
    sort To = ?
    operation swap(x: From) -> To
    operation unswap(y: To) -> From
  end
  sort Pair
    sort A = ?
    sort B = ?
    entity pair(a: A, b: B)
    provides Swap[From = Self, To = Pair[A = B, B = A]]
    operation swap(x: Self) -> Pair[A = B, B = A] = match x case pair(a, b) -> pair(a: b, b: a)
    operation unswap(y: Pair[A = B, B = A]) -> Self = match y case pair(a, b) -> pair(a: b, b: a)
  end
  GO
end
"#
    .replace("GO", go)
}

/// `Swap.unswap(q)` over a `Pair[A = String, B = Int64]`: under `To = Pair[A = B, B = A]` that `q`
/// is the choice `A = Int64, B = String`, so `From` is `Pair[A = Int64, B = String]` and the
/// result's `a` the `9`. FAILS with the binder at the receiver's slots: `From` read as `q`'s own
/// type, "requirement `Swap[From = Pair[A = String, B = Int64], To = …]` cannot be supplied".
/// `Swap.swap(p)` is the control: its receiver's binding is `Self`, read at the slots either way.
#[test]
fn swap_rows() {
    let swap = swap_program(
        r#"operation go() -> Int64 =
    let p: Pair[A = Int64, B = String] = pair(a: 7, b: "s")
    match Swap.swap(p) case pair(s, n) -> n"#,
    );
    assert_eq!(run_int64(&swap, "aezr4.swap.go"), Ok(7));
    let unswap = swap_program(
        r#"operation go() -> Int64 =
    let q: Pair[A = String, B = Int64] = pair(a: "s", b: 9)
    match Swap.unswap(q) case pair(n, s) -> n"#,
    );
    assert_eq!(run_int64(&unswap, "aezr4.swap.go"), Ok(9));
}

/// `Rel { C, D; op(c: C, d: D) }` at `Car provides Rel[C = Car[V = Int64, W = V], D = V]`; `go`
/// calls `Rel.op(car(v: 1, w: "s"), ARG)`.
fn rel_program(arg: &str) -> String {
    r#"
namespace aezr4.rel
  import anthill.prelude.{Int64, String}
  sort Rel
    sort C = ?
    sort D = ?
    operation op(c: C, d: D) -> Int64
  end
  sort Car
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Rel[C = Car[V = Int64, W = V], D = V]
    operation op(c: Car[V = Int64, W = V], d: V) -> Int64 = 4
  end
  operation go() -> Int64 = Rel.op(car(v: 1, w: "s"), ARG)
end
"#
    .replace("ARG", arg)
}

/// At a `Car[V = Int64, W = String]` the choice is `V = String` (it stands in `W`'s slot), so `D` is
/// a `String`: `"t"` answers 4 and `5` is refused. FAILS with the binder at the receiver's slots:
/// `D` read at the `V` slot's `Int64`, the two verdicts the other way round.
#[test]
fn rel_rows() {
    assert_eq!(run_int64(&rel_program(r#""t""#), "aezr4.rel.go"), Ok(4));
    assert_refused_naming(
        &load_errors_of(&rel_program("5")),
        &["op.d (op-arg)", "expected String, got Int64"],
        "D at the choice the receiver is",
    );
}

// ── part 2: the provider matcher's bare carrier ────────────────────────────────────────────

/// `Storage { C, Val; get(s: C, k: Val) }` — with an operation, so `C` is its carrier column — at
/// `Wrap[T] provides Storage[C = Wrap, Val = T]`, the member generic in its `Val`; `go` is `GO`.
fn bare_carrier_program(go: &str) -> String {
    r#"
namespace aezr4.wrapop
  import anthill.prelude.{Int64, String}
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(s: C, k: Val) -> Int64
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    provides Storage[C = Wrap, Val = T]
    operation get[X](s: Wrap, k: X) -> Int64 = 3
  end
  operation kk[P, V](x: P, s: V) -> Int64 requires Storage[C = P, Val = V] = Storage.get(x, s)
  GO
end
"#
    .replace("GO", go)
}

/// A BARE PROVIDER AT THE CARRIER COLUMN IS ANY INSTANCE: `C = Wrap` with `Val = T` answers a
/// `Wrap[T = Int64]` at every `Val` — `Storage.get(wrap(v: 1), "s")` and, through a caller's
/// requirement, `kk(wrap(v: 1), "s")` answer 3, as `5` does. FAILS with the matcher's arm (2.5)
/// restored: the bare `Wrap` aligned with the goal's `T = Int64`, and both `"s"` rows were refused,
/// "no row of it answers at these bindings". FAILS with the call binder at the receiver's slots
/// too, which read `Val` there as the receiver's `T`.
#[test]
fn bare_carrier_rows() {
    for go in [
        r#"operation go() -> Int64 = Storage.get(wrap(v: 1), "s")"#,
        r#"operation go() -> Int64 = kk(wrap(v: 1), "s")"#,
        "operation go() -> Int64 = Storage.get(wrap(v: 1), 5)",
    ] {
        assert_eq!(run_int64(&bare_carrier_program(go), "aezr4.wrapop.go"), Ok(3), "{go}");
    }
}

/// `Storage { C, Val }` (no operation) at `Wrap provides Storage[C = CARRIER, Val = VAL]`, and `k[P](x:
/// P, s: P.Val) requires Storage[C = P]` called at `k(wrap(v: 1), "s")`.
fn open_member_program(carrier: &str, val: &str) -> String {
    format!(
        r#"
namespace aezr4.open
  import anthill.prelude.{{Int64, String}}
  sort Storage
    sort C = ?
    sort Val = ?
  end
  sort Wrap
    sort T = ?
    entity wrap(v: T)
    provides Storage[C = {carrier}, Val = {val}]
  end
  operation k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3
  operation go() -> Int64 = k(wrap(v: 1), "s")
end
"#
    )
}

/// AN OPEN MEMBER DOES NOT READ OFF `P` (decided with the user 2026-12-15): under `C = Wrap, Val =
/// T` a `Wrap[T = Int64]` is a `Storage` at every `Val`, so nothing at `k(wrap(v: 1), "s")` says
/// which type `P.Val` is — refused as the same call is behind a written `Val = ?` (the control,
/// WI-20261104-G36KK), "write it in the requirement". The ticket wanted 3 here; written in the
/// requirement (`kk` above) it is. FAILS for `C = Wrap` with the call binder at the receiver's
/// slots, as on the tree before: `Val` read at the receiver's `T`, "k.s (op-arg): expected Int64,
/// got String".
#[test]
fn open_member_rows() {
    for (carrier, val) in [("Wrap", "T"), ("Self", "?")] {
        assert_refused_naming(
            &load_errors_of(&open_member_program(carrier, val)),
            &["`P.Val` does not read at this call", "write it in the requirement"],
            &format!("C = {carrier}, Val = {val}"),
        );
    }
}

/// `Tag { T; tag(x: T) }` provided at `String`, `Rel { A, B; mix(a: A, b: B) }`, and `Car[V]`
/// providing `Rel` by `PROVISION` (with `REQUIRES` at the sort's level), its members taking any two
/// `Car`s or any two `Other`s; `go` calls `CALL` over a `Car[V = String]` and a `Car[V = Int64]` (a
/// second `Car[V = String]` under `REQUIRES`).
fn bare_head_program(provision: &str, requires: &str, call: &str) -> String {
    r#"
namespace aezr4.cond
  import anthill.prelude.{Int64, String}
  sort Tag
    sort T = ?
    operation tag(x: T) -> Int64
  end
  sort StrTag
    import aezr4.cond.Tag
    provides Tag[T = String]
    operation tag(x: String) -> Int64 = 0
  end
  sort Rel
    sort A = ?
    sort B = ?
    operation mix(a: A, b: B) -> Int64
  end
  sort Other
    entity other(n: Int64)
  end
  sort Car
    import aezr4.cond.{Rel, Tag, Other}
    sort V = ?
    REQUIRES
    entity car(v: V, n: Int64)
    PROVISION
    MEMBER
  end
  operation go() -> Int64 =
    let x: Car[V = String] = car(v: "s", n: 1)
    let y: Car[V = Int64] = car(v: 2, n: 6)
    CALL
end
"#
    .replace(
        "MEMBER",
        if provision.contains("A = Other") {
            "operation mix(a: Other, b: Other) -> Int64 = 7"
        } else {
            "operation mix[X, Y](a: Car[V = X], b: Car[V = Y]) -> Int64 = b.n + 1"
        },
    )
    .replace("PROVISION", provision)
    .replace("REQUIRES", requires)
    .replace("CALL", call)
    // Under the sort's own `requires Tag[T = V]` a `Car` is built only at a `V` with a `Tag`.
    .replace(
        "let y: Car[V = Int64] = car(v: 2, n: 6)",
        if requires.is_empty() {
            "let y: Car[V = Int64] = car(v: 2, n: 6)"
        } else {
            "let y: Car[V = String] = car(v: \"t\", n: 6)"
        },
    )
}

/// A TYPE-VAR NO BINDING CONTAINS IS FIXED ONLY BY A BRACKET NAMING THE PROVIDER AT IT (decided with
/// the user 2026-12-16; kernel-language §8.7): where one of a provision's conditions, or a
/// `requires` of its sort, contains a type-var of the provider that none of its bindings contains —
/// the bindings naming the provider bare (`A = Car`, any `Car`, proposal 070 §1.3) or another sort
/// (`A = Other`) — the provision holds at every one, a call that names none is refused, and one
/// whose bracket names the provider at it runs: `Rel.mix[Rel = Car[V = String]](…)` asks `Tag[T =
/// String]`, which `StrTag` answers, 7 — the named provider of WI-20260930-5CZ9F. At `A = Self` the
/// condition reads the receiver's `V`, and the call names nothing: 7. The refusal is
/// `open_parameters_read`'s (typing/synth.rs), "leaves `V` open … chosen only where a bracket names
/// it: `Rel = Car[V = …]`". It read "unresolved: `Tag[T = Car.V]` … declare `provides Tag[…]`"
/// about a provision that is there, the provider exempt as one "whose value's type fixes its
/// parameters" (found by /code-review; MEASURED) — FAILS with that exemption restored. With arm
/// (2.5) restored the first row's unbracketed call is refused at `Tag[T = Int64]` instead, `V`
/// read off `y`'s slot.
#[test]
fn a_type_var_no_binding_contains_is_fixed_by_a_bracket() {
    for (provision, requires, args) in [
        ("provides Rel[A = Car, B = Car] :- Tag[T = V]", "", "x, y"),
        ("provides Rel[A = Car, B = Car]", "requires Tag[T = V]", "x, y"),
        ("provides Rel[A = Other, B = Other] :- Tag[T = V]", "", "other(n: 1), other(n: 2)"),
        ("provides Rel[A = Other, B = Other]", "requires Tag[T = V]", "other(n: 1), other(n: 2)"),
    ] {
        assert_refused_naming(
            &load_errors_of(&bare_head_program(provision, requires, &format!("Rel.mix({args})"))),
            &[
                "`aezr4.cond.Car` provides it but leaves `V` open",
                "chosen only where a bracket names it: `Rel = Car[V = …]`",
            ],
            provision,
        );
        let bracketed = format!("Rel.mix[Rel = Car[V = String]]({args})");
        assert_eq!(
            run_int64(&bare_head_program(provision, requires, &bracketed), "aezr4.cond.go"),
            Ok(7),
            "{provision}: {bracketed}"
        );
    }
    let at_self = bare_head_program("provides Rel[A = Self, B = Car] :- Tag[T = V]", "", "Rel.mix(x, y)");
    assert_eq!(run_int64(&at_self, "aezr4.cond.go"), Ok(7));
}

/// TWO BINDINGS CONTAINING ONE TYPE-VAR ARE ONE TYPE-VAR: `Rel[A = Car[V = V], B = Car[V = V]] :-
/// Tag[T = V]` is admitted, and a call fixes `V` to one type — `Rel.mix(car(v: "s"), car(v: "t"))`
/// asks `Tag[T = String]` and answers 7 — while a call at which the two would disagree is refused
/// there, "mix.b (op-arg): expected Car[V = String], got Car[V = Int64]". Passes either way by
/// design.
#[test]
fn two_bindings_containing_one_type_var_fix_it_once() {
    let program = |y: &str| {
        bare_head_program("provides Rel[A = Car[V = V], B = Car[V = V]] :- Tag[T = V]", "", "Rel.mix(x, y)")
            .replace("let y: Car[V = Int64] = car(v: 2, n: 6)", y)
    };
    assert_eq!(
        run_int64(&program(r#"let y: Car[V = String] = car(v: "t", n: 6)"#), "aezr4.cond.go"),
        Ok(7)
    );
    assert_refused_naming(
        &load_errors_of(&program("let y: Car[V = Int64] = car(v: 2, n: 6)")),
        &["mix.b (op-arg)", "expected Car[V = String], got Car[V = Int64]"],
        "two bindings that disagree on V",
    );
}

/// … AND A TYPE-VAR A BINDING WRITES IS NOT REFUSED: `C = Wrap, Val = T` beside the sort's
/// `requires Tag[T = T]` is a `Storage` at every `T` with a `Tag`, whichever `Wrap` — `kk(wrap(v:
/// 1), "s")` asks `Tag[T = String]`, which `StrTag` answers, 3. Passes either way by design.
#[test]
fn a_type_var_a_binding_writes_is_the_calls_to_fix() {
    let src = r#"
namespace aezr4.written
  import anthill.prelude.{Int64, String}
  sort Tag
    sort T = ?
    operation tag(x: T) -> Int64
  end
  sort StrTag
    import aezr4.written.Tag
    provides Tag[T = String]
    operation tag(x: String) -> Int64 = 0
  end
  sort Storage
    sort C = ?
    sort Val = ?
  end
  sort Wrap
    import aezr4.written.{Storage, Tag}
    sort T = ?
    requires Tag[T = T]
    entity wrap(v: Int64)
    provides Storage[C = Wrap, Val = T]
  end
  operation kk[P, V](x: P, s: V) -> Int64 requires Storage[C = P, Val = V] = 3
  operation go() -> Int64 = kk(wrap(v: 1), "s")
end
"#;
    assert_eq!(run_int64(src, "aezr4.written.go"), Ok(3));
}

/// A PROVIDER ITS PROVISION PUTS AT ONE OF A SPEC'S OWN PARAMETERS IS NO VALUE OF THE SPEC — and
/// that is read off the provision as written. A `List[T = List[T = Int64]]` is a `Stream` (`List
/// provides Stream[T = T]` names no `List`), so `Iterable.find` over a list of lists answers
/// through `Stream provides Iterable[C = Self]`, 2. Read off the view at the argument, its `T` a
/// `List`, the list was taken for a `List` at `Stream`'s own parameter and `Iterable` was refused
/// (found by /code-review, MEASURED). (`rdns4`'s `TypeValue[T = Shape]` is the other side: `Shape
/// provides SortDomain[T = Shape]` puts `Shape` at `T`, and read as a `SortDomain` it met that
/// sort's derived `TypeValue` row at `T = Shape` and asked itself.)
#[test]
fn a_list_of_lists_is_a_stream() {
    let src = r#"
namespace aezr4.lists
  import anthill.prelude.{Int64, Bool, List, Option, Iterable}
  import anthill.prelude.Option.{some, none}
  operation nonempty(xs: List[T = Int64]) -> Bool = List.length(xs) > 0
  operation go() -> Int64 =
    let xss: List[T = List[T = Int64]] = [[], [1, 2]]
    match Iterable.find(xss, nonempty)
      case some(ys) -> List.length(ys)
      case none() -> 0
end
"#;
    assert_eq!(run_int64(src, "aezr4.lists.go"), Ok(2));
}

// ── part 3: a projection off a concrete carrier ────────────────────────────────────────────

/// `Storage { C, Val }` at `Car provides Storage[C = Car[V = Int64, W = V], Val = V]`, and `f(c:
/// Car[V = Int64, W = String], k: c.Val)` called at `f(car(v: 1, w: "s"), ARG)`.
fn projection_program(arg: &str) -> String {
    r#"
namespace aezr4.proj
  import anthill.prelude.{Int64, String}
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
  operation f(c: Car[V = Int64, W = String], k: c.Val) -> Int64 = 6
  operation go() -> Int64 = f(car(v: 1, w: "s"), ARG)
end
"#
    .replace("ARG", arg)
}

/// `c.Val` off a `c: Car[V = Int64, W = String]` is `V` at the choice that `Car` is — its `W`'s
/// `String`: `"t"` answers 6 and `5` is refused. FAILS with the projection reader at the receiver's
/// slots: read at its `V` slot, `c.Val` was an `Int64`, the verdicts the other way round.
#[test]
fn projection_rows() {
    assert_eq!(run_int64(&projection_program(r#""t""#), "aezr4.proj.go"), Ok(6));
    assert_refused_naming(
        &load_errors_of(&projection_program("5")),
        &["f.k (op-arg)", "expected String, got Int64"],
        "c.Val at the choice the receiver is",
    );
}

/// `Storage { C, Val; get(c: C, k: c.Val) }` at the same provision, its member written as the spec
/// with `k: K`; `go` is `GO`.
fn member_projection_program(k: &str, go: &str) -> String {
    r#"
namespace aezr4.memproj
  import anthill.prelude.{Int64, String}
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
    operation get(c: Car[V = Int64, W = V], k: KTYPE) -> Int64 = 8
  end
  GO
end
"#
    .replace("KTYPE", k)
    .replace("GO", go)
}

/// A MEMBER WRITTEN AS THE SPEC IS ADMITTED: `get(c: Car[V = Int64, W = V], k: c.Val)` reads its own
/// `c.Val` at the choice, as the spec's side does since WI-20260929-05ZQE, and `Storage.get(car(v:
/// 1, w: "s"), "t")` answers 8 — `5` refused. The member typing `k` at the slot, `k: Int64`, stays
/// refused (05ZQE's row). FAILS with the member's reading at the receiver's slots
/// (`ProjectionReader::read_unowned`): "parameter 2 (`k: c.Val`) takes less than the spec's"; and
/// with the call binder at them, which asks the spec call's requirement at `Val = Int64`.
#[test]
fn member_projection_rows() {
    let go = |arg: &str| format!("operation go() -> Int64 = Storage.get(car(v: 1, w: \"s\"), {arg})");
    assert_eq!(
        run_int64(&member_projection_program("c.Val", &go(r#""t""#)), "aezr4.memproj.go"),
        Ok(8)
    );
    assert_refused_naming(
        &load_errors_of(&member_projection_program("c.Val", &go("5"))),
        &["get.k (op-arg)", "expected String, got Int64"],
        "the spec call at the choice",
    );
    assert_refused_naming(
        &load_errors_of(&member_projection_program("Int64", &go(r#""t""#))),
        &["its own member 'get' does not fit", "parameter 2 (`k: Int64`) takes less than the spec's"],
        "a member at the slot",
    );
}

// ── the second /code-review's rows: each measured against the base (7017a8800) ─────────────

/// A SPEC RECEIVING ON ITSELF IS PROVIDED BY ITS PROVIDER'S VALUES EVEN WHERE THE PROVISION PUTS THE
/// PROVIDER AT ITS ELEMENT: `Tree provides Coll[T = Tree]` is a collection of trees, so `Coll provides
/// Holder[C = Coll[T = T]]` answers `Holder.peek(node(n: 1))`, 42 — as on the base. Refused,
/// "`Tree` provides no `Holder`", with arm (2a)'s provider-at-a-column test asked of such a spec.
#[test]
fn a_provider_at_its_own_element_is_a_value_of_a_spec_receiving_on_itself() {
    let src = r#"
namespace aezr4.tree
  import anthill.prelude.{Int64}
  sort Holder
    sort C = ?
    operation peek(c: C) -> Int64
  end
  sort Coll
    import aezr4.tree.Holder
    sort T = ?
    operation size(s: Self) -> Int64
    provides Holder[C = Coll[T = T]]
    operation peek(c: Coll[T = T]) -> Int64 = Coll.size(c) + 1
  end
  sort Tree
    import aezr4.tree.Coll
    entity node(n: Int64)
    provides Coll[T = Tree]
    operation size(s: Tree) -> Int64 = 41
  end
  operation go() -> Int64 = Holder.peek(node(n: 1))
end
"#;
    assert_eq!(run_int64(src, "aezr4.tree.go"), Ok(42));
}

/// `Rel { C, D; op(c: C, d: D) }` at `Car provides Rel[C = Car[V = Int64, W = V], D = V]` beside a
/// witness `Wit provides Rel[C = Car[V = String, W = Int64], D = Bool]`; `go` calls `Rel.op(car(v:
/// "a", w: 2), ARG)` — a `Car` the witness covers and the own provision does not.
fn witness_rel_program(arg: &str) -> String {
    r#"
namespace aezr4.wit
  import anthill.prelude.{Int64, String, Bool}
  sort Rel
    sort C = ?
    sort D = ?
    operation op(c: C, d: D) -> Int64
  end
  sort Car
    import aezr4.wit.Rel
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Rel[C = Car[V = Int64, W = V], D = V]
    operation op(c: Car[V = Int64, W = V], d: V) -> Int64 = 4
  end
  sort Wit
    import aezr4.wit.{Rel, Car}
    provides Rel[C = Car[V = String, W = Int64], D = Bool]
    operation op(c: Car[V = String, W = Int64], d: Bool) -> Int64 = if d then 8 else 9
  end
  operation go() -> Int64 = Rel.op(car(v: "a", w: 2), ARG)
end
"#
    .replace("ARG", arg)
}

/// A RECEIVER THE OWN PROVISION DOES NOT COVER IS THE WITNESS'S: `Rel.op(car(v: "a", w: 2), true)`
/// runs the witness, 8, and `5` is refused at load ("no row … answers"). On the base the own
/// provision was read at the receiver's slots, `D` its `V`'s `String`, and both were refused,
/// "op.d (op-arg): expected String, got Bool".
#[test]
fn a_receiver_only_a_witness_covers_is_the_witnesss() {
    assert_eq!(run_int64(&witness_rel_program("true"), "aezr4.wit.go"), Ok(8));
    assert_refused_naming(
        &load_errors_of(&witness_rel_program("5")),
        &["cannot be supplied", "no row of it answers at these bindings"],
        "D = Int64 at a Car the witness covers",
    );
}

/// … AND A PROJECTION OFF IT IS THE WITNESS'S MEMBER: `get(c: C, k: c.Val)` over a `Car[V = String,
/// W = Int64]` that only `W2 provides Storage[C = Car[V = String, W = Int64], Val = Bool]` covers
/// takes a `Bool`, 2. Read off the own provision at the slots on the base ("expected String, got
/// Bool"), and as no member with the own provision's mismatch returning early (found by
/// /code-review, MEASURED).
#[test]
fn a_projection_off_a_receiver_only_a_witness_covers_is_the_witnesss() {
    let src = r#"
namespace aezr4.witproj
  import anthill.prelude.{Int64, String, Bool}
  sort Storage
    sort C = ?
    sort Val = ?
    operation get(c: C, k: c.Val) -> Int64
  end
  sort Car
    import aezr4.witproj.Storage
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Storage[C = Car[V = Int64, W = V], Val = V]
    operation get(c: Car[V = Int64, W = V], k: V) -> Int64 = 1
  end
  sort W2
    import aezr4.witproj.{Storage, Car}
    provides Storage[C = Car[V = String, W = Int64], Val = Bool]
    operation get(c: Car[V = String, W = Int64], k: Bool) -> Int64 = 2
  end
  operation go() -> Int64 = Storage.get(car(v: "a", w: 2), true)
end
"#;
    assert_eq!(run_int64(src, "aezr4.witproj.go"), Ok(2));
}

/// `Storage { C, Val }` at `Car provides Storage[C = Car[V = Int64, W = V], Val = V]`, and `DECL`.
fn self_and_alias_program(decl: &str, go: &str) -> String {
    r#"
namespace aezr4.recv
  import anthill.prelude.{Int64, String}
  sort Storage
    sort C = ?
    sort Val = ?
  end
  sort Car
    import aezr4.recv.Storage
    sort V = ?
    sort W = ?
    entity car(v: V, w: W)
    provides Storage[C = Car[V = Int64, W = V], Val = V]
    DECL
  end
  sort IntCar = Car[V = Int64, W = String]
  operation f(c: IntCar, k: c.Val) -> Int64 = 6
  GO
end
"#
    .replace("DECL", decl)
    .replace("GO", go)
}

/// AN ALIAS RECEIVER IS THE TYPE IT STANDS FOR, AT THE CHOICE: `f(c: IntCar, k: c.Val)` under `sort
/// IntCar = Car[V = Int64, W = String]` reads `c.Val` as `String`, and `f(car(v: 1, w: "s"), "t")`
/// answers 6 — on the base it was read at the `V` slot, "expected Int64, got String". AND A `Self`
/// RECEIVER INSIDE THE CARRIER FIXES NOTHING THE PROVISION NEEDS: `peek(c: Self, k: c.Val)` — `Self`
/// at every `V`, the provision only at `V = Int64` — has no `c.Val` to read, refused at the
/// declaration (on the base it read the `V` slot, a member the provision does not cover).
#[test]
fn an_alias_receiver_reads_at_the_choice_and_a_self_receiver_fixes_nothing() {
    let alias = self_and_alias_program("", r#"operation go() -> Int64 = f(car(v: 1, w: "s"), "t")"#);
    assert_eq!(run_int64(&alias, "aezr4.recv.go"), Ok(6));
    let at_self = self_and_alias_program(
        "operation peek(c: Self, k: c.Val) -> Int64 = 3",
        "operation go() -> Int64 = 0",
    );
    assert_refused_naming(
        &load_errors_of(&at_self),
        &["peek.k (op-arg)", "type 'aezr4.recv.Car' has no member 'Val'"],
        "c.Val off a Self receiver",
    );
}
