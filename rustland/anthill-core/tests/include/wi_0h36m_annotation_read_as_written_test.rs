//! WI-20261221-0H36M, second part — a pattern's annotation is read as written, whatever its
//! head (`node_occurrence.rs` `param_occurrence`).
//!
//! WI-819 changed how a pattern's `type_ann` is encoded: it was present always and wrapped
//! in `Option` (`type_ann: none()` / `some(value: T)`), and it is now present only when the
//! pattern is annotated, unwrapped. The reader then refused a payload headed `Option.none` /
//! `Option.some` as the old shape — by its SPELLING. MEASURED 2026-12-22 (the debug CLI): a
//! written type headed so (`let y: none = 1`, `let y: Option.some = 1`, a lambda's binder) and
//! a program's own reflect data in a rule body (`lambda_expr(param: wildcard(type_ann:
//! none()), …)`, where `type_ann: Term` holds any term) each reached it and a debug build
//! panicked; a release build, by the code (not run), returned no annotation, so the binder read
//! as unannotated and `let y: none = some(1)` would have loaded. Neither is the retired
//! encoding, which nothing writes any more. An entity is a type, so `none` is an annotation a
//! program may write.
//!
//! ── WHICH ROWS FAIL WHEN THE CHANGE IS BACKED OUT (measured 2026-12-22) ──────
//!
//! With `param_occurrence` as at HEAD, the first three rows fail, each panicking at the debug
//! assertion ("pattern `type_ann` carries the retired Option-wrapped encoding"). The control,
//! `an_annotation_naming_another_constructor_is_read`, passes either way, by design: its heads
//! are not spelled `none` or `some`.

use crate::common::{assert_refused_naming, load_errors_of, run_int64, try_load_kb_with};
use anthill_core::kb::node_occurrence::{Expr, Pattern};
use anthill_core::kb::term_view::{TermView, ViewHead};

const HEADER: &str = "  import anthill.prelude.{Int64, Option, List}
  import anthill.prelude.Option.{none, some}
  import anthill.prelude.List.{nil, cons}
  import anthill.reflect.Expr.{lambda_expr, let_expr}
  import anthill.reflect.Pattern.{wildcard}
";

fn program(ns: &str, decls: &str) -> String {
    format!("namespace wi0h36m.ann.{ns}\n{HEADER}{decls}\nend\n")
}

/// A binder annotated with a constructor of `Option` takes that type: the value a `let` or an
/// application gives it is compared with it.
#[test]
fn an_annotation_naming_a_constructor_of_option_holds_its_binder() {
    let errs = load_errors_of(&program(
        "letnone",
        "  operation go() -> Option[T = Int64] =\n    let y: none = some(1)\n    y",
    ));
    assert_refused_naming(
        &errs,
        &["y.annotation", "expected none, got some"],
        "`let y: none = some(1)`",
    );
    let errs = load_errors_of(&program(
        "lambdasome",
        "  operation go() -> Option[T = Int64] =\n    \
           let f = lambda (y: Option.some) -> y\n    f(none())",
    ));
    assert_refused_naming(
        &errs,
        &["expected some, got none"],
        "a lambda's binder annotated `Option.some`, applied to `none()`",
    );
}

/// The annotation `none` admits a `none()`, and the program runs.
#[test]
fn an_annotation_naming_none_admits_none_and_runs() {
    let src = program(
        "admits",
        "  operation pick(o: Option[T = Int64]) -> Int64 =\n    \
           match o\n      case none() -> 7\n      case some(v) -> v\n  \
         operation go() -> Int64 =\n    let y: none = none()\n    pick(y)",
    );
    assert_eq!(run_int64(&src, "wi0h36m.ann.admits.go"), Ok(7));
}

/// A pattern written as reflect data keeps the annotation the program put there.
///
/// Then a `let_expr` written so: its `some`-headed annotation is read as a `String`-headed one
/// is (the control's second half). That a BINDING form written as reflect data is typed at all,
/// its annotation compared with its value, is not this row's to say and was so before it —
/// `rule_dispatch.rs` types a form with a binder as a compound expression however it was
/// written, where an `if_expr(cond: 3, …)` written as a call is data (WI-20261011-2S5FP).
/// Found here (MEASURED 2026-12-22), and a bug: WI-20261222-FVYY9 makes such data load.
#[test]
fn a_pattern_in_reflect_data_keeps_its_annotation() {
    let ns = "data";
    let kb = try_load_kb_with(&program(
        ns,
        "  rule value(?y) :- ?y <=> lambda_expr(param: wildcard(type_ann: none()), body: 2)",
    ))
    .unwrap_or_else(|errs| panic!("must load: {errs:?}"));
    let qn = format!("wi0h36m.ann.{ns}.value");
    let sym = kb.try_resolve_symbol(&qn).expect("the rule's name");
    let rid = *kb.rules_by_functor(sym).first().expect("its clause");
    let [goal] = kb.rule_body_nodes(rid) else {
        panic!("one goal");
    };
    let Some(Expr::Apply { pos_args, .. }) = goal.as_expr() else {
        panic!("the `<=>` goal, got {:?}", goal.kind);
    };
    let Some(Expr::Lambda { param, .. }) = pos_args[1].as_expr() else {
        panic!("the lambda, got {:?}", pos_args[1].kind);
    };
    assert!(matches!(param.as_pattern(), Some(Pattern::Wildcard)));
    let ann = param
        .pattern_type_ann()
        .expect("the wildcard keeps its written annotation");
    let ViewHead::Functor { functor, .. } = ann.head(&kb) else {
        panic!("the annotation is `none()`, got {:?}", ann.kind);
    };
    assert_eq!(kb.qualified_name_of(functor), "anthill.prelude.Option.none");

    assert_refused_naming(
        &data_let_errors("datasome", "some(value: Int64)"),
        &["annotation", "expected some[value = Int64], got Int64"],
        "a `let_expr` in reflect data annotated `some(value: Int64)`",
    );
}

/// The refusals of a rule binding `?y` to a `let_expr` written as reflect data, its wildcard
/// annotated `ann` and its value `1`.
fn data_let_errors(ns: &str, ann: &str) -> Vec<String> {
    load_errors_of(&format!(
        "namespace wi0h36m.ann.{ns}\n{HEADER}  import anthill.prelude.{{String}}\n  \
         rule value(?y) :- ?y <=> let_expr(pattern: wildcard(type_ann: {ann}), value: 1, body: 2)\nend\n"
    ))
}

/// THE CONTROL, passes either way: an annotation whose head is not spelled `none` or `some`
/// was always read — a written type naming another constructor, compared by the typer; and
/// the same `let_expr` in reflect data, annotated `String`.
#[test]
fn an_annotation_naming_another_constructor_is_read() {
    let errs = load_errors_of(&program(
        "letnil",
        "  operation go() -> List[T = Int64] =\n    let y: nil = cons(1, nil())\n    y",
    ));
    assert_refused_naming(
        &errs,
        &["y.annotation", "expected nil, got cons"],
        "`let y: nil = cons(1, nil())`",
    );
    assert_refused_naming(
        &data_let_errors("datastring", "String"),
        &["annotation", "expected String, got Int64"],
        "a `let_expr` in reflect data annotated `String`",
    );
}
