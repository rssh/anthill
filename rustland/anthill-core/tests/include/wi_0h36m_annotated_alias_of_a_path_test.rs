//! WI-20261221-0H36M, second part — `typing/elaborate.rs` `PathOpenings::slot`: A `let` THAT
//! WRITES ITS VARIABLE'S TYPE, OVER A STABLE PATH, STILL NAMES THE PATH'S VALUE (user,
//! 2026-12-24; kernel-language §8.1). `let t: Hold3 = k` over `k: hold3` makes `t.s.T` `k.s.T`,
//! as `let t = k` does and as a call's parameter `h: Hold3` given `k` does; and a `?` the
//! annotation writes is the value's own there, so `let s: Strm[T = List[T = ?]] = h.s` makes
//! `s.t` `h.s.t`.
//!
//! Before (MEASURED 2026-12-24, the debug CLI): the variable was bound at the written type and
//! read as an alias of the path, so the body's record met one holder at two types — `hold3`
//! and `Hold3`, or two `Strm`s each with an unknown of its own (the name closed the written
//! `?`) — and took it for a re-key: every program below panicked "the holder `k` was opened at
//! `Hold3` and is read at `hold3`: a re-key gave a path another value". A release build, by the
//! code (not run), opened the alias afresh, unrecorded, and so read `t.s.t` and `k.s.t` as two
//! unknowns. Now the body's record knows every type a path is named at — each name at the type
//! it is bound at (`env.rs` `bind_var`), each field's path at the type its reading opened it to,
//! and a path a binder over it names at the binder's type (`pattern.rs`,
//! `PathOpenings::aliased_at`); it keeps an opening per type a holder is read at, gives a field
//! read at the second type the first's where the two types give the field one type, and keeps
//! the holder's named variables once, for the value (`elaborate.rs`); and an annotated alias's
//! written `?` takes the value's slot (`build.rs` `LetAfterValue`, `open_slots_said_by`). Two
//! types that are not both ones the path is named at are still a re-key, a panic now in every
//! build (the unit rows, `kb/typing/tests.rs` `wi_0h36m_holder_read_at_two_types_tests`).
//!
//! ── WHICH ROWS FAIL WHEN A PART IS BACKED OUT (measured 2026-12-24) ──────
//!
//! 1. ALL FOUR FILES as at HEAD: seven FAIL, at the record's old assertion —
//!    [`a_let_writing_another_type_over_a_path_reads_the_path`],
//!    [`a_wildcard_an_alias_writes_is_the_paths_unknown`],
//!    [`a_call_reads_a_parameters_path_through_an_annotated_alias`],
//!    [`a_pattern_through_an_annotated_alias_reads_the_path`],
//!    [`a_field_two_types_give_apart_is_read_at_each_type`],
//!    [`a_let_writing_another_type_over_a_fields_path_reads_the_field`] and
//!    [`a_variable_two_fields_share_is_one_at_both_types`].
//! 2. A NAME NOT NAMED AT ITS OWN TYPE (`env.rs` as at HEAD): five FAIL, on the record's panic —
//!    the first, the third, the fourth, the fifth and the seventh of 1.
//! 3. A BINDER OVER A PATH NOT NAMING IT AT ITS TYPE (`pattern.rs` as at HEAD): six FAIL, the same
//!    way — all of 1 but the wildcard row.
//! 4. A FIELD'S PATH NOT NAMED AT ITS OPENED TYPE (`RecordSlot::name_the_field_at` a no-op): one
//!    FAILS, [`a_let_writing_another_type_over_a_fields_path_reads_the_field`].
//! 5. THE ALIAS'S WRITTEN `?` CLOSED AT ITS NAME (the `open_slots_said_by` fill removed): one
//!    FAILS, [`a_wildcard_an_alias_writes_is_the_paths_unknown`], refused — the alias read at a
//!    type of its own, its list an unknown of the name's.
//! 6. A FIELD READ AT THE SECOND TYPE GIVEN THE FIRST'S OPENING WHATEVER IT IS (the first cut,
//!    which admitted any related second type): two FAIL,
//!    [`a_field_two_types_give_apart_is_read_at_each_type`] — `k.v` read after `t.v` was an
//!    `Animal` — and [`a_let_writing_another_type_over_a_fields_path_reads_the_field`].
//! 7. THE NAMED VARIABLES KEPT PER TYPE (the second cut): one FAILS,
//!    [`a_variable_two_fields_share_is_one_at_both_types`] — `?x` opened afresh at the sort.
//!
//! The four controls pass under all seven, by design.

use crate::common::{assert_refused_naming, load_errors_of as load_errors, run_int64 as run_src};

const PRE: &str = r#"
  import anthill.prelude.{Int64, List}
  sort Strm
    sort T = ?
    entity strm(t: T)
  end
  sort Hold3
    entity hold3(s: Strm[T = List[T = ?]])
  end
  operation same_list[A](x: A, y: A) -> Int64 = 42
  operation takes_ints(l: List[T = Int64]) -> Int64 = 0
  operation mk3() -> Hold3 = hold3(s: strm(t: [1]))
"#;

fn program(ns: &str, body: &str) -> String {
    format!("namespace wi_0h36m_alias.{ns}\n{PRE}\n{body}\nend\n")
}

/// A PATTERN read through the alias and an expression read of the path take one opening — `match
/// t case hold3(s)` beside `k.s.t` — and so do a binder over the path read beside the alias, and
/// a binder over the alias.
#[test]
fn a_pattern_through_an_annotated_alias_reads_the_path() {
    let src = program(
        "pattern",
        "  operation m1(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    match t\n      case hold3(s) -> same_list(s.t, k.s.t)\n  \
         operation m4(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    match k\n      case hold3(s) -> same_list(s.t, t.s.t)\n  \
         operation m5(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    match t\n      case x -> same_list(x.s.t, k.s.t)\n  \
         operation go() -> Int64 = m1(hold3(s: strm(t: [1]))) + m4(hold3(s: strm(t: [1]))) + m5(hold3(s: strm(t: [1]))) - 84",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.pattern.go"), Ok(42));
}

/// `t`, written `Hold3`, and `k`, a `hold3`, are one value: `t.s.t` and `k.s.t` are one list,
/// read in either order, and through two aliases written at the two types.
#[test]
fn a_let_writing_another_type_over_a_path_reads_the_path() {
    let src = program(
        "wider",
        "  operation a1(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    same_list(t.s.t, k.s.t)\n  \
         operation a2(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    same_list(k.s.t, t.s.t)\n  \
         operation a3(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    let u: hold3 = k\n    same_list(t.s.t, u.s.t)\n  \
         operation go() -> Int64 = a1(hold3(s: strm(t: [1]))) + a2(hold3(s: strm(t: [1]))) + a3(hold3(s: strm(t: [1]))) - 84",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.wider.go"), Ok(42));
}

/// A `?` the annotation writes is the path's unknown, not one of the name's own — for one alias
/// beside the path, and for two aliases of it.
#[test]
fn a_wildcard_an_alias_writes_is_the_paths_unknown() {
    let src = program(
        "wildcard",
        "  operation b1(h: Hold3) -> Int64 =\n    let s: Strm[T = List[T = ?]] = h.s\n    same_list(s.t, h.s.t)\n  \
         operation b2(h: Hold3) -> Int64 =\n    let s: Strm[T = List[T = ?]] = h.s\n    let u: Strm[T = List[T = ?]] = h.s\n    same_list(s.t, u.t)\n  \
         operation go() -> Int64 = b1(mk3()) + b2(mk3()) - 42",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.wildcard.go"), Ok(42));
}

/// At a call, a parameter's path read through an annotated alias is the aliased path: `f(t,
/// k.s.t)` and `f(k, t.s.t)` both pass a read of `k.s` for `f`'s `h.s.T`.
#[test]
fn a_call_reads_a_parameters_path_through_an_annotated_alias() {
    let src = program(
        "call",
        "  operation f(h: Hold3, x: h.s.T) -> Int64 = 42\n  \
         operation a(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    f(t, k.s.t) + f(k, t.s.t) - 42\n  \
         operation go() -> Int64 = a(hold3(s: strm(t: [1])))",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.call.go"), Ok(42));
}

/// CONTROL — the alias's list is still the path's unknown, not a `List[T = Int64]`: through a
/// wider annotation and through a written `?`; and an annotation that writes `Int64` there is
/// refused at the `let`.
#[test]
fn an_annotated_alias_is_still_the_paths_unknown() {
    assert_refused_naming(
        &load_errors(&program(
            "wider_not_int",
            "  operation a(k: hold3) -> Int64 =\n    let t: Hold3 = k\n    takes_ints(t.s.t)",
        )),
        &["takes_ints.l (op-arg): expected List[T = Int64], got List[T = ?T]"],
        "an alias's nested slot taken for an Int64",
    );
    assert_refused_naming(
        &load_errors(&program(
            "wildcard_not_int",
            "  operation a(h: Hold3) -> Int64 =\n    let s: Strm[T = List[T = ?]] = h.s\n    takes_ints(s.t)",
        )),
        &["takes_ints.l (op-arg): expected List[T = Int64], got List[T = ?T]"],
        "an alias's written `?` taken for an Int64",
    );
    assert_refused_naming(
        &load_errors(&program(
            "written_int",
            "  operation a(h: Hold3) -> Int64 =\n    let s: Strm[T = List[T = Int64]] = h.s\n    takes_ints(s.t)",
        )),
        &["s.annotation (let-binding): expected Strm[T = List[T = Int64]], got Strm[T = List[T = ?T]]"],
        "an annotation writing Int64 over the path's unknown admitted",
    );
}

/// CONTROL — what stays apart, through an annotation too: two holders (`h`, and `t` written over
/// `k`), and a value that is no path (`mk3().s`), whose written `?` the name closes.
#[test]
fn two_values_stay_apart_through_an_annotated_let() {
    for (ns, body) in [
        ("two_holders", "  operation a(h: Hold3, k: Hold3) -> Int64 =\n    let t: Hold3 = k\n    same_list(h.s.t, t.s.t)"),
        ("no_path", "  operation a() -> Int64 =\n    let s: Strm[T = List[T = ?]] = mk3().s\n    same_list(s.t, mk3().s.t)"),
    ] {
        assert_refused_naming(
            &load_errors(&program(ns, body)),
            &["no common type for type parameter `A` of `same_list`"],
            "two values taken for one",
        );
    }
}

// ── a field the two types give apart is read at each type on its own (review) ─────────────

const COVARIANT: &str = r#"
  import anthill.prelude.{Int64}
  import anthill.reflect.typing.{Covariant}
  sort Animal
    entity cat
    entity dog
  end
  sort Box
    sort T = ?
    entity box(v: T)
  end
  fact Covariant(sort: Box, param: T)
  operation takes_cat(c: cat) -> Int64 = 7
  operation takes_animal(c: Animal) -> Int64 = 7
"#;

fn covariant(ns: &str, body: &str) -> String {
    format!("namespace wi_0h36m_alias.{ns}\n{COVARIANT}\n{body}\nend\n")
}

/// `t: Box[T = Animal]` over `k: Box[T = cat]` is one value whose field `v` the two types give
/// apart, `Animal` and `cat`: each reading is at its own type, whichever comes first — `k.v` is
/// a `cat` after `t.v` was read, and before. (Review: the first cut gave the second type the
/// first's opening, so `k.v` read after `t.v` was an `Animal`.)
#[test]
fn a_field_two_types_give_apart_is_read_at_each_type() {
    let src = covariant(
        "apart",
        "  operation alias_first(k: Box[T = cat]) -> Int64 =\n    let t: Box[T = Animal] = k\n    let x = t.v\n    takes_cat(k.v)\n  \
         operation path_first(k: Box[T = cat]) -> Int64 =\n    let t: Box[T = Animal] = k\n    let x = k.v\n    takes_cat(k.v) + takes_animal(t.v)\n  \
         operation go() -> Int64 = alias_first(box(v: cat())) + path_first(box(v: cat())) + 21",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.apart.go"), Ok(42));
}

/// A FIELD'S path is named at the type its reading opened it to: `w: Box[T = Animal]` over the
/// field `k.b`, a `Box[T = cat]`, reads `k.b` at both types, and `k.b.v` is still a `cat`.
#[test]
fn a_let_writing_another_type_over_a_fields_path_reads_the_field() {
    let src = covariant(
        "field_path",
        "  sort Holder\n    entity holder(b: Box[T = cat])\n  end\n  \
         operation f(k: holder) -> Int64 =\n    let w: Box[T = Animal] = k.b\n    let x = w.v\n    takes_cat(k.b.v) + takes_animal(w.v)\n  \
         operation go() -> Int64 = f(holder(b: box(v: cat()))) + 28",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.field_path.go"), Ok(42));
}

/// CONTROL — the alias's own reading is at the type it writes: `t.v` is an `Animal`, no `cat`.
#[test]
fn an_alias_reads_a_field_at_the_type_it_writes() {
    assert_refused_naming(
        &load_errors(&covariant(
            "alias_type",
            "  operation f(k: Box[T = cat]) -> Int64 =\n    let t: Box[T = Animal] = k\n    takes_cat(t.v)",
        )),
        &["takes_cat.c (op-arg): expected cat, got Animal"],
        "an alias's field read at the path's type",
    );
}

// ── a named variable two fields share is the value's, at both types (review) ───────────────

const SHARED: &str = r#"
  import anthill.prelude.{Int64}
  sort Box
    sort T = ?
    entity box(v: T)
  end
  sort Two
    entity two(a: Box[T = ?x], b: Box[T = ?x])
  end
  operation same[A](x: A, y: A) -> Int64 = 42
  operation takes_int(n: Int64) -> Int64 = 0
"#;

fn shared(ns: &str, body: &str) -> String {
    format!("namespace wi_0h36m_alias.{ns}\n{SHARED}\n{body}\nend\n")
}

/// `two(a: Box[T = ?x], b: Box[T = ?x])` holds one `?x`, so `k.a.v` and `k.b.v` are one type
/// though `b` was first read through `t: Two`, at the sort — the holder's named variables are
/// the value's, one for every type it is read at. (Review: kept per type, the second type opened
/// `?x` afresh, and `same(k.a.v, k.b.v)` was refused.)
#[test]
fn a_variable_two_fields_share_is_one_at_both_types() {
    let src = shared(
        "named",
        "  operation f(k: two) -> Int64 =\n    let t: Two = k\n    let x = k.a\n    let y = t.b\n    same(k.a.v, k.b.v)\n  \
         operation g(k: two) -> Int64 =\n    let t: Two = k\n    let y = t.b\n    same(k.a.v, k.b.v) + same(t.a.v, k.b.v)\n  \
         operation go() -> Int64 = f(two(a: box(v: 1), b: box(v: 2))) + g(two(a: box(v: 1), b: box(v: 2))) - 84",
    );
    assert_eq!(run_src(&src, "wi_0h36m_alias.named.go"), Ok(42));
}

/// CONTROL — that one variable is the path's unknown, no `Int64`, read through the alias too.
#[test]
fn a_shared_variable_read_through_an_alias_is_the_paths_unknown() {
    assert_refused_naming(
        &load_errors(&shared(
            "named_not_int",
            "  operation f(k: two) -> Int64 =\n    let t: Two = k\n    takes_int(t.a.v)",
        )),
        &["takes_int.n (op-arg): expected Int64, got k.a.T"],
        "a shared variable read through an alias taken for an Int64",
    );
}
