//! WI-20261103-G5FK3 — a projection off a value whose type is a type parameter a `requires`
//! bounds reads as the rigid projection off the parameter. `operation k[P](x: P, s: x.Key) ->
//! Bool requires Storage[C = P]` says `P` is a `Storage` carrier, and `Storage` declares `Key`,
//! so `x.Key` is `P.Key`. It was refused "type mismatch in k.s (op-arg): expected a well-formed
//! type projection, got cannot project 'Key' off an abstract receiver with no concrete sort",
//! under `Storage[C = P, Key = Int64]` too, while `s: P.Key` loaded — and the same in a sort
//! (`g(p: P, k: p.Key)` under the sort's `requires Storage[C = P]`), in a `let`'s annotation and
//! at a lambda's binder (MEASURED on a5eea324b): the abstract-receiver arm of
//! `project_type_member` asks the `requires` of the sort declaring a FIELD the receiver path reads
//! (`s.provider.K`, WI-430), and a value typed by a parameter reads none.
//!
//! Now it is read as the written `P.Key` is: through the bounds of the declaration that declares
//! the parameter — the operation's own `requires` for its bracket's, the sort's chain for the
//! sort's — of which only one whose carrier is the parameter lends a member. Open, it is the rigid
//! `P.Key`, the very term the written one is, so the two spellings are one type and both are the
//! member the instance at `P` leaves open; fixed by the bound, the binding. A body reads it off the
//! receiver's type, the body's rigid for the parameter (`bounded_param_member`); a declared
//! signature and a call off the type the operation declares for the receiver
//! (`declared_param_member`), so a call reads the callee's `P.Key` at what it binds `P` to.
//!
//! BACK-OUTS, MEASURED — each ONE part put back, over this file's 12 rows and the 3 742 of
//! `wi_tests -- projection wi_95s43 wi_sg16k wi_80zv8 … key call sibling spec carrier` beside them:
//!
//!  * The reading removed (`project_off_receiver`'s arm) — 11: every row of this file but the
//!    three controls, each refused "cannot project 'Key' off an abstract receiver" (`Nope` for
//!    [`a_member_no_bound_declares_is_refused_naming_it`]: refused for the projection, not through
//!    the bound; a field row through `Box`'s bounds, WI-430's arm; the key rows at the lambda),
//!    and `wi_95s43_own_carrier_projection_test`'s two rebound rows.
//!  * A call not read off the callee's declaration (`Receivers::Call` left to the argument's type)
//!    — 3: [`a_call_reads_the_callees_projection`] and [`a_field_typed_by_the_parameter_is_the_parameter`],
//!    refused at the call, "k.return (op-return): … cannot project 'Key'" (through `Box`'s bounds
//!    for the field), and `wi_95s43_own_carrier_projection_test`'s
//!    `a_sibling_call_reads_through_the_same_gate`, refused at `look.return` for the projection.
//!  * A declared signature not read (`Receivers::Own(None)` left as it was) — 1:
//!    [`a_key_is_judged_as_the_rigid_projection_is`], each loading key refused as not judged.
//!  * The gate on a bound that names the parameter removed — 7:
//!    [`an_unbounded_parameter_and_another_carriers_bound_lend_nothing`] (the unbounded program
//!    loads, on the written `T.Key`'s self-carrier licence, WI-383), and six refusals then read
//!    through a declaration no bound of which names the parameter, whose text changes:
//!    [`a_sort_parameter_is_read_through_the_sorts_chain`]'s value row, four rows of
//!    `wi_95s43_own_carrier_projection_test` and `wi_80zv8_sibling_call_test`'s
//!    `an_element_typed_receiver_has_no_instance_to_read`.
//!  * A field path left to WI-430's arm (the reading asked only of a receiver that reads no field)
//!    — 1: [`a_field_typed_by_the_parameter_is_the_parameter`], refused "no `requires` bound on
//!    'Box' whose carrier is this abstract type parameter declares a member 'Key'".
//!  * The sort's parameter not checked to be the receiver's (`bounded_param_projection`) — 1:
//!    [`a_field_typed_by_another_sorts_parameter_is_that_sorts`] loads, `State`'s `P` read through
//!    `H`'s bound on its own `P`.
//!
//! FOUND BY WI-20261104-G36KK'S REVIEW, and fixed there, each with a row: `x.Self` off a bounded
//! parameter was refused through the bound ([`self_off_a_bounded_parameter_is_the_receivers_type`];
//! backed out — the bound asked of `Self` — it fails alone); and at a call a field read off a bare
//! `t: State` was read at the sort's own `P` ([`a_field_off_another_instance_of_the_sort_is_that_instances`];
//! backed out — no check that the head is this instance — it fails alone).
//!
//! PASS EITHER WAY BY DESIGN, with the whole reading removed: the three controls —
//! [`a_field_typed_by_another_sorts_parameter_is_that_sorts`],
//! [`an_unbounded_parameter_and_another_carriers_bound_lend_nothing`] (an unbounded parameter's
//! projection was refused before) and [`a_sort_parameter_is_read_through_the_sorts_chain`] (the value
//! spelling asks the bounds the written one asks and no other: a sort's parameter that only an
//! operation's `requires` bounds is refused in both spellings).

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// A program declaring `decls` beside `Storage`, a spec with a carrier, a member `Key` and an
/// operation over both, and `Mem`, which provides it at `Key = Int64` and has `k` when `k` is
/// over its `n`. `decls` declares `go() -> Int64`, the entry point.
fn program(ns: &str, decls: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, Bool, String, Option, Set, Float}}
  import anthill.prelude.Option.{{some, none}}
  sort Storage
    sort C = ?
    sort Key = ?
    operation has(c: C, k: Key) -> Bool
  end
  sort Mem
    entity mem(n: Int64)
    provides Storage[C = Self, Key = Int64]
    operation has(c: Self, k: Int64) -> Bool = k > c.n
  end
{decls}
end
"#
    )
}

/// Each `(tag, decls)` runs to 42.
#[track_caller]
fn assert_runs(rows: &[(&str, &str)]) {
    for (tag, decls) in rows {
        let ns = format!("wi_g5fk3.{tag}");
        assert_eq!(run_int64(&program(&ns, decls), &format!("{ns}.go")), Ok(42), "{tag}");
    }
}

/// `decls` is refused, naming each of `tokens`.
#[track_caller]
fn assert_refused(tag: &str, decls: &str, tokens: &[&str]) {
    let errs = load_errors_of(&program(&format!("wi_g5fk3.{tag}"), decls));
    assert_refused_naming(&errs, tokens, tag);
}

/// The ticket's four spellings under a bound that leaves `Key` open: a parameter's type, a
/// `let`'s annotation, a lambda's binder, and a sort's operation's parameter. Each is the member
/// the instance at the parameter leaves open, which `Storage.has` takes, and runs at `Mem`.
#[test]
fn an_open_member_is_the_instances() {
    assert_runs(&[
        (
            "open.signature",
            "  operation k[P](x: P, s: x.Key) -> Bool requires Storage[C = P] = Storage.has(x, s)
  operation go() -> Int64 = if k(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "open.let",
            "  operation k[P](x: P, s: P.Key) -> Bool requires Storage[C = P] =
    let z: Option[T = x.Key] = some(s)
    match z
      case some(v) -> Storage.has(x, v)
      case none -> false
  operation go() -> Int64 = if k(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "open.lambda",
            "  operation k[P](x: P, s: P.Key) -> Bool requires Storage[C = P] =
    let h = lambda (v: x.Key) -> Storage.has(x, v)
    h(s)
  operation go() -> Int64 = if k(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "open.pattern",
            "  operation k[P](x: P, s: P.Key) -> Bool requires Storage[C = P] =
    let (v: x.Key, n) = (s, 1)
    Storage.has(x, v)
  operation go() -> Int64 = if k(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "open.sort",
            "  sort H
    sort P = ?
    requires Storage[C = P]
    operation g(p: P, k: p.Key) -> Bool = Storage.has(p, k)
  end
  sort Hm
    entity hm
    provides H[P = Mem]
  end
  operation go() -> Int64 = if H.g(mem(n: 40), 41) then 42 else 0",
        ),
    ]);
}

/// A bound that fixes the member makes the projection its binding: under `Key = Int64` the body's
/// `s + 1` types and runs; under `Key = String` it is refused, `s` a `String` and `1` no `String`.
#[test]
fn a_member_the_bound_fixes_is_its_binding() {
    assert_runs(&[(
        "fixed.int",
        "  operation k[P](x: P, s: x.Key) -> Int64 requires Storage[C = P, Key = Int64] = s + 1
  operation go() -> Int64 = k(mem(n: 1), 41)",
    )]);
    assert_refused(
        "fixed.string",
        "  operation k[P](x: P, s: x.Key) -> Int64 requires Storage[C = P, Key = String] = s + 1
  operation go() -> Int64 = 0",
        &["type mismatch in add.b (op-arg): expected String, got Int64"],
    );
}

/// `x.Key` is `P.Key`, and so is `y.Key` off another value of `P`: a parameter typed by the one is
/// bound by a `let` at the other and returned as the third, and the program runs.
#[test]
fn the_two_spellings_are_one_type() {
    assert_runs(&[(
        "one_type",
        "  operation k[P](x: P, y: P, s: x.Key) -> y.Key requires Storage[C = P] =
    let t: P.Key = s
    t
  operation go() -> Int64 = if Storage.has(mem(n: 40), k(mem(n: 1), mem(n: 2), 41)) then 42 else 0",
    )]);
}

/// A CALL READS IT AS THE CALLEE'S `P.Key`, at what it binds `P` to — as it reads a written one,
/// through the callee's bound: `k(y, j)` in `c[Q](y: Q, j: y.Key) requires Storage[C = Q]` passes
/// `c`'s `Q.Key` where `k` declares `s: x.Key`; a sort's sibling call alike, off the sort's
/// parameter; and at a concrete argument whose sort provides two specs declaring a `Key`, the one
/// the bound names is read — `Storage`'s `Int64`, not `Other`'s `String`. Read off the argument's
/// type by name, that call was refused, "type 'Mem' has a member 'Key' by two specs it provides,
/// which bind it differently", where `s: P.Key` ran (MEASURED).
#[test]
fn a_call_reads_the_callees_projection() {
    assert_runs(&[
        (
            "call.operation",
            "  operation k[P](x: P, s: x.Key) -> Bool requires Storage[C = P] = Storage.has(x, s)
  operation c[Q](y: Q, j: y.Key) -> Bool requires Storage[C = Q] = k(y, j)
  operation go() -> Int64 = if c(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "call.sibling",
            "  sort H
    sort P = ?
    requires Storage[C = P]
    operation g(p: P, k: p.Key) -> Bool = Storage.has(p, k)
    operation h(p: P, k: p.Key) -> Bool = g(p, k)
  end
  sort Hm
    entity hm
    provides H[P = Mem]
  end
  operation go() -> Int64 = if H.h(mem(n: 40), 41) then 42 else 0",
        ),
        (
            "call.two_specs",
            "  sort Other
    sort C = ?
    sort Key = ?
  end
  sort Mem3
    entity mem3(n: Int64)
    provides Storage[C = Self, Key = Int64]
    provides Other[C = Self, Key = String]
    operation has(c: Self, k: Int64) -> Bool = k > c.n
  end
  operation k[P](x: P, s: x.Key) -> Bool requires Storage[C = P] = Storage.has(x, s)
  operation go() -> Int64 = if k(mem3(n: 40), 41) then 42 else 0",
        ),
    ]);
}

/// A FIELD TYPED BY THE PARAMETER is the parameter, whichever sort declares the field: `b.v` over
/// `b: Box[T = P]` is a `P`, and `b.v.Key` is `P.Key`, at a call from an abstract caller too.
/// Inside the sort that declares the field, off `s: Self`, `s.provider` and `t.provider` are both
/// this instance's `P`, so `s.provider.Key` and `t.provider.Key` are one type — the end-state
/// WI-430's record names for a neutral whose receiver's type is an instance variable.
#[test]
fn a_field_typed_by_the_parameter_is_the_parameter() {
    let boxed = |decls: &str| {
        format!(
            "  sort Box
    sort T = ?
    entity box(v: T)
  end
  operation k[P](b: Box[T = P], s: b.v.Key) -> Bool requires Storage[C = P] = Storage.has(b.v, s)
{decls}"
        )
    };
    let operation = boxed("  operation go() -> Int64 = if k(box(v: mem(n: 40)), 41) then 42 else 0");
    let caller = boxed(
        "  operation c[Q](w: Box[T = Q], j: Q.Key) -> Bool requires Storage[C = Q] = k(w, j)
  operation go() -> Int64 = if c(box(v: mem(n: 40)), 41) then 42 else 0",
    );
    assert_runs(&[
        ("field.operation", operation.as_str()),
        ("field.caller", caller.as_str()),
        (
            "field.self",
            "  sort State
    sort P = ?
    requires Storage[C = P]
    entity state(provider: P)
    operation check(s: Self, t: Self, k: s.provider.Key) -> Bool =
      let j: t.provider.Key = k
      Storage.has(t.provider, j)
  end
  operation go() -> Int64 =
    if State.check(state(provider: mem(n: 1)), state(provider: mem(n: 40)), 41) then 42 else 0",
        ),
    ]);
}

/// A FIELD TYPED BY ANOTHER SORT'S PARAMETER is that sort's: in `H`, which declares a `P` of its own
/// under `requires Storage[C = P, Key = String]`, `f`'s `k: s.provider.Key` over `s: State` is
/// `State`'s `P`'s member, read off the argument as WI-430 reads it — so `f(s, "x")` is refused, the
/// `String` no `s.provider.Key`. The parameter `H` names `P` is not the one `s.provider` is typed
/// by, and is not asked.
#[test]
fn a_field_typed_by_another_sorts_parameter_is_that_sorts() {
    assert_refused(
        "field.other_sort",
        "  sort State
    sort P = ?
    requires Storage[C = P]
    entity state(provider: P)
  end
  sort H
    sort P = ?
    requires Storage[C = P, Key = String]
    operation f(s: State, k: s.provider.Key) -> Bool = true
    operation g(s: State) -> Bool = f(s, \"x\")
  end
  operation go() -> Int64 = 0",
        &["f.k (op-arg): expected s.provider.Key, got String"],
    );
}

/// A CLAUSE THAT BINDS THE MEMBER beside a member of the sort's own of that name is read as the
/// written `S.Key` is: `s.Key` under `requires Storage[C = S, Key = Int64]` is `Int64`, not `H`'s
/// own `Key` (which `Mem2` provides at `String`), and `let j: s.Key = k` over `k: Int64` runs.
/// `wi_95s43_own_carrier_projection_test`'s `a_requires_that_binds_the_member_otherwise_is_its_binding`
/// is its refusal over `k: Key`.
#[test]
fn a_clause_that_binds_the_member_otherwise_is_read() {
    assert_runs(&[(
        "rebound",
        "  sort H
    sort S = ?
    sort Key = ?
    requires Storage[C = S, Key = Int64]
    operation g(s: S, k: Int64) -> Int64 =
      let j: s.Key = k
      j + 1
  end
  sort Mem2
    entity mem2(n: Int64)
    provides Storage[C = Self, Key = Int64]
    provides H[S = Self, Key = String]
    operation has(c: Self, k: Int64) -> Bool = k > c.n
  end
  operation go() -> Int64 = H.g(mem2(n: 1), 41)",
    )]);
}

/// A DECLARED ROW reads the same way: `effects x.E` under `requires Strm[C = P]` is the row the
/// instance at `P` leaves open, which the body incurs through `Strm.pull(x)` — the program runs —
/// and declared `{}` instead it is refused as undeclared, the control that the row is read.
#[test]
fn a_declared_row_is_the_instances() {
    let program = |ns: &str, row: &str| {
        format!(
            r#"
namespace {ns}
  import anthill.prelude.{{Int64}}
  sort Strm
    sort C = ?
    effects E = ?
    operation pull(c: C) -> Int64 effects E
  end
  sort Src
    entity src(n: Int64)
    provides Strm[C = Self, E = {{}}]
    operation pull(c: Self) -> Int64 = c.n
  end
  operation run[P](x: P) -> Int64 effects {row} requires Strm[C = P] = Strm.pull(x)
  operation go() -> Int64 = run(src(n: 42))
end
"#
        )
    };
    let ns = "wi_g5fk3.effects.read";
    assert_eq!(run_int64(&program(ns, "x.E"), &format!("{ns}.go")), Ok(42));
    let errs = load_errors_of(&program("wi_g5fk3.effects.undeclared", "{}"));
    assert_refused_naming(&errs, &["run.effects (op-effects)", "undeclared effect"], "`effects {}`");
}

/// THE `Eq` CHECK OF A KEY judges `Set[T = x.Key]` as it judges `Set[T = P.Key]`, reading the
/// operation's declared signature: at the member the bound fixes — `Int64` loads, `Float` is
/// refused as `Float` — and, open, as an abstract part, which loads; off an operation's parameter
/// and off a sort's. The capability is the judgement: nothing in the standard library provides
/// `Set`, so no set is built to apply the lambda to. Read off `x`'s declared type as before, each
/// was refused as not judged, "the projection does not read here" (MEASURED).
#[test]
fn a_key_is_judged_as_the_rigid_projection_is() {
    let operation = |key: &str| {
        format!(
            "  operation k[P](x: P) -> Bool requires Storage[C = P{key}] =
    let h = lambda (t: Set[T = x.Key]) -> true
    true
  operation go() -> Int64 = 0"
        )
    };
    let sort = |key: &str| {
        format!(
            "  sort H
    sort P = ?
    requires Storage[C = P{key}]
    operation g(p: P) -> Bool =
      let h = lambda (t: Set[T = p.Key]) -> true
      true
  end
  operation go() -> Int64 = 0"
        )
    };
    for (tag, decls) in [
        ("key.operation.open", operation("")),
        ("key.operation.int", operation(", Key = Int64")),
        ("key.sort.open", sort("")),
    ] {
        let errs = load_errors_of(&program(&format!("wi_g5fk3.{tag}"), &decls));
        assert!(errs.is_empty(), "{tag} should load: {errs:#?}");
    }
    for (tag, decls) in [
        ("key.operation.float", operation(", Key = Float")),
        ("key.sort.float", sort(", Key = Float")),
    ] {
        assert_refused(
            tag,
            &decls,
            &["`T = anthill.prelude.Float` binds a type that does not provide `Eq`"],
        );
    }
}

/// A member no bound declares is refused, naming it and the bound read — as the written `P.Nope`
/// is. Refused before too, for the projection, not through the bound.
#[test]
fn a_member_no_bound_declares_is_refused_naming_it() {
    assert_refused(
        "nope",
        "  operation k[P](x: P, s: x.Nope) -> Bool requires Storage[C = P] = true
  operation go() -> Int64 = 0",
        &["k.s (op-arg)", "mentioning 'P' declares a member 'Nope'"],
    );
}

/// CONTROL — only a bound whose carrier is the parameter lends it a member: off a parameter no
/// `requires` names, and off one whose only bound is about another parameter, `x.Key` stays
/// refused as it was. The written `P.Key` of an operation's own unbounded parameter is
/// self-licensed (WI-383); the value spelling is not.
#[test]
fn an_unbounded_parameter_and_another_carriers_bound_lend_nothing() {
    for (tag, decls) in [
        (
            "unbounded",
            "  operation k[P](x: P, s: x.Key) -> Bool = true\n  operation go() -> Int64 = 0",
        ),
        (
            "other_carrier",
            "  operation k[P, Q](x: P, s: x.Key) -> Bool requires Storage[C = Q] = true\n  operation go() -> Int64 = 0",
        ),
    ] {
        assert_refused(tag, decls, &["k.s (op-arg)", "cannot project 'Key' off an abstract receiver"]);
    }
}

/// CONTROL — the value spelling asks the bounds the written one asks, and no other: a sort's
/// parameter through the sort's chain, so one that only an operation's own `requires` bounds is
/// refused in both spellings (`H.P.Key` is read off `H`'s chain, which says nothing of `P`).
#[test]
fn a_sort_parameter_is_read_through_the_sorts_chain() {
    let decls = |k: &str| {
        format!(
            "  sort H
    sort P = ?
    operation g(p: P, k: {k}) -> Bool requires Storage[C = P] = true
  end
  operation go() -> Int64 = 0"
        )
    };
    assert_refused("sort_chain.type", &decls("P.Key"), &["g.k (op-arg)", "cannot project 'P.Key'"]);
    assert_refused(
        "sort_chain.value",
        &decls("p.Key"),
        &["g.k (op-arg)", "cannot project 'Key' off an abstract receiver"],
    );
}

/// `x.Self` is the receiver's whole type (§5.2), off a value of a bounded parameter as off any
/// value: no bound lends a member `Self`. Found by WI-20261104-G36KK's review: through the bound it
/// was refused "no `requires` bound … declares a member 'Self'; cannot project 'P.Self'" in a
/// signature, a `let` and a sort, where the unbounded twin loaded. The control: it IS the
/// receiver's type — a `5` there is refused.
#[test]
fn self_off_a_bounded_parameter_is_the_receivers_type() {
    assert_runs(&[
        (
            "self.signature",
            "  operation k[P](x: P, y: x.Self) -> Int64 requires Storage[C = P] = 42
  operation go() -> Int64 = k(mem(n: 1), mem(n: 2))",
        ),
        (
            "self.let",
            "  operation k[P](x: P, s: P.Key) -> Int64 requires Storage[C = P] =
    let z: x.Self = x
    if Storage.has(z, s) then 42 else 0
  operation go() -> Int64 = k(mem(n: 40), 41)",
        ),
        (
            "self.sort",
            "  sort H
    sort P = ?
    requires Storage[C = P]
    operation g(p: P, q: p.Self) -> Int64 = 42
  end
  operation go() -> Int64 = H.g(mem(n: 1), mem(n: 2))",
        ),
    ]);
    assert_refused(
        "self.control",
        "  operation k[P](x: P, y: x.Self) -> Int64 requires Storage[C = P] = 42
  operation go() -> Int64 = k(mem(n: 1), 5)",
        &["expected Mem, got Int64"],
    );
}

/// A field read off ANOTHER instance of the sort the operation is declared in is that instance's:
/// over `check(s: Self, t: State, k: t.provider.Key)`, a bare `t: State` is any `State`, and `k`
/// takes the `Key` of `t`'s own provider — a `String` where `t` holds an `SMem` — whatever `s`'s
/// is. Found by WI-20261104-G36KK's review: at a call `t.provider.Key` was read as the sort's own
/// `P.Key`, at what `s: Self` bound `P` to, so `41` was taken for `t`'s key and `"abc"` refused.
#[test]
fn a_field_off_another_instance_of_the_sort_is_that_instances() {
    let decls = |k: &str| {
        format!(
            "  sort SMem
    entity smem(s: String)
    provides Storage[C = Self, Key = String]
    operation has(c: Self, k: String) -> Bool = true
  end
  sort State
    sort P = ?
    requires Storage[C = P]
    entity state(provider: P)
    operation check(s: Self, t: State, k: t.provider.Key) -> Bool = true
  end
  operation go() -> Int64 =
    if State.check(state(provider: mem(n: 1)), state(provider: smem(s: \"ab\")), {k}) then 42 else 0"
        )
    };
    assert_runs(&[("field.other_instance", &decls("\"abc\""))]);
    assert_refused("field.other_instance.int", &decls("41"), &["expected String, got Int64"]);
}
