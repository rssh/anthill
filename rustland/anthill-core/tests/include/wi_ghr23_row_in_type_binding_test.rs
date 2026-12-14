//! WI-20261214-GHR23 — a row bound to a sort's effect parameter keeps its constructors
//! through the typer.
//!
//! `b.g` is typed through the `FieldOf` type constructor, and its reduction walked every
//! binding of `b`'s type. At `b = box(g: lambda (z) -> put(q, 5))` the typer binds that type
//! as `Box[EB = {Modify[q]}]`, the row a bare `merge(left: present(…), right: empty_row)`
//! term, which the walk read as an application and rebuilt through `make_sort_ref`: the row
//! came back as `merge†(left: present†(…), …)`, each constructor on its TYPE FACE. The row
//! readers took it only while `KnowledgeBase::effect_ctor` read a face as its constructor
//! (WI-20260930-K5KQ9); `merge†` is the variant type of `merge`, not a row, and the
//! classifier now says so. So the walk returns what it reduced nothing under as it read it,
//! and does not enter a row.
//!
//! The call `w(q)` reads the row: its incurred row is `g`'s `@ {EB}` at the projected type,
//! held to `use`'s declared effects.
//!
//! ── WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT ─────────────────────────────
//!
//! The walk as it was (every level rebuilt, a row entered) beside the classifier that refuses
//! a face fails [`a_row_the_typer_binds_reaches_the_call`] ("undeclared effect: merge[left =
//! present[label = Modify[T = q]], right = ]"), and three `wi_n2yek` rows with it. The
//! classifier face-agnostic again fails [`a_type_face_is_no_row_constructor`], and the
//! program row then passes either way — a reader that takes a face for its constructor hides
//! the walk's defect, which is what this ticket was. MEASURED, each back-out alone.
//!
//! PASSES EITHER WAY, BY DESIGN: [`a_row_written_in_the_bracket_reaches_the_call`], the
//! ticket's own example, which was wrong — a row the program WRITES in the annotation's
//! bracket was never re-headed. MEASURED: a probe on the walk met the inferred program's row,
//! a bare `merge` term, and no row at all in the written one.

use crate::common::run_int64;
use anthill_core::kb::effect_ctor::EffectCtor;
use anthill_core::kb::load;
use anthill_core::kb::KnowledgeBase;

/// `Box` over the field `g` with the row parameter `EB`; `use(q)` declares `{declares}` and
/// binds `b` with `{bind}`, then calls the projected `b.g` on `q`; `go()` answers
/// `use(c) * 10 + Cell.get(c)` over a cell holding 1.
fn program(ns: &str, declares: &str, bind: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String, Error, Cell, Modify}}
  operation put(c: Cell[V = Int64], n: Int64) -> Int64 effects Modify[c] =
    let _ = Cell.set(c, n)
    n
  sort Box
    effects EB = ?
    entity box(g: (z: Cell[V = Int64]) -> Int64 @ {{EB}})
  end
  operation use(q: Cell[V = Int64]) -> Int64 effects {declares} =
    {bind}
    let w = b.g
    w(q)
  operation go() -> Int64 effects {{Error[String]}} =
    let c: Cell[V = Int64] = Cell.new(1)
    use(c) * 10 + Cell.get(c)
end
"#
    )
}

/// The row written in the annotation's bracket, `{Error[String]}`: the lambda can raise and
/// does not, so `use` answers 41 and the cell keeps 1. The control: see the module doc.
#[test]
fn a_row_written_in_the_bracket_reaches_the_call() {
    let ns = "wighr23.written";
    let src = program(
        ns,
        "{Error[String]}",
        "let b: Box[EB = {Error[String]}] = box(g: lambda (z: Cell[V = Int64]) -> \
         if Cell.get(z) < 0 then Error.raise(\"boom\") else 41)",
    );
    assert_eq!(run_int64(&src, &format!("{ns}.go")), Ok(411));
}

/// The row the typer binds from the lambda, `{Modify[q]}`, with no annotation: the lambda
/// writes 5 to the cell in scope, so `use` answers 5 and the cell holds 5.
#[test]
fn a_row_the_typer_binds_reaches_the_call() {
    let ns = "wighr23.inferred";
    let src = program(
        ns,
        "Modify[q]",
        "let b = box(g: lambda (z: Cell[V = Int64]) -> put(q, 5))",
    );
    assert_eq!(run_int64(&src, &format!("{ns}.go")), Ok(55));
}

/// Each constructor's own symbol classifies as it, and its type face — the variant type a
/// pattern over a row is typed at — as none.
#[test]
fn a_type_face_is_no_row_constructor() {
    let mut kb = KnowledgeBase::new();
    load::register_prelude(&mut kb);
    for &ctor in EffectCtor::ALL {
        let sym = kb.effect_ctor_sym(ctor);
        assert_eq!(kb.effect_ctor(sym), Some(ctor), "`{}`", ctor.qualified_name());
        let face = kb.type_face_of(sym);
        assert!(face.is_type_face(), "`{}` has a type face", ctor.qualified_name());
        assert_eq!(kb.effect_ctor(face), None, "`{}`'s type face", ctor.qualified_name());
    }
}
