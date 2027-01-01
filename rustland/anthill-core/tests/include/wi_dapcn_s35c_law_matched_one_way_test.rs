//! 077 S3.5c item 5, found building it (WI-20261127-DAPCN) — THE TYPER MATCHES A LAW ONE WAY.
//! A logic variable in a call belongs to the call. Matching a `@[simp]` law's left side binds the
//! law's variables to the call's parts. It never binds a variable of the call to a part of the law.
//!
//! The typer's firing matched both ways (`simp_rewrite::equation_at`, `match_view`), as the
//! resolver matches a goal against a clause head. So a variable of the call took what the law had
//! at its place:
//!
//! - a variable of the law: that one was left unbound. Under `g(?a, ?b) <=> ?a`, the call
//!   `g(?x, 7)` bound `?x` to `?a`, the right side's `?a` was spliced as `⊥`, and the load refused
//!   the body at the law: "expected surface expression, got bottom".
//! - a constructor: the law fired on a call it does not match. Under `size(nil()) <=> 0`, the call
//!   `size(?xs)` was rewritten to `0`, whatever list `xs` is.
//!
//! The resolver's rewriter matched one way already (`fire_simp_equation`, `match_view_oneway`).
//!
//! A variable reaches a call the typer fires at in two places. One is an operation body: a
//! parameter, a `let`, `lambda` or `match` binder written as `?x` (WI-487), or an anonymous `?`
//! written as an argument (WI-20261020-VQPRP). The other is a term handed to `kb.simplify`. A
//! rule body's variable does not: it is a De Bruijn index, and neither matcher binds one.
//!
//! BACK-OUT, MEASURED 2026-12-07 (`equation_at` matching with `match_view`, as before):
//!
//! | back out | red | green |
//! |---|---|---|
//! | the typer matches a law both ways | the six rows | the three controls |

use anthill_core::eval::{HostValue, Interpreter, Value};
use anthill_core::kb::term::{Literal, Term, Var};
use smallvec::SmallVec;

/// A law that passes its first argument through, and a law that matches a constructor.
const BASE: &str = r#"
namespace s35co.free
  import anthill.prelude.{Int64, List}
  import anthill.prelude.List.{nil, cons}

  operation g(a: Int64, b: Int64) -> Int64
  rule pk: g(?a, ?b) <=> ?a @[simp]

  operation size(xs: List[T = Int64]) -> Int64 = List.length(xs)
  rule size_nil: size(nil()) <=> 0 @[simp]

  operation byName(x: Int64) -> Int64 = g(x, 7)
  operation sizeByName(xs: List[T = Int64]) -> Int64 = size(xs)

  rule r(?r, ?q: Int64) :- ?r <=> g(?q, 7)
"#;

/// The interpreter over `BASE` and `extra`. A load error fails the row, naming it.
fn interp_with(extra: &str) -> Interpreter {
    let src = format!("{BASE}{extra}end\n");
    let refused = crate::common::load_errors_of(&src);
    assert!(refused.is_empty(), "the file loads: {refused:?}");
    crate::common::interp_for(&src)
}

/// `op(arg)`, run.
fn call(interp: &mut Interpreter, op: &str, arg: Value) -> Value {
    interp
        .call(&format!("s35co.free.{op}"), &HostValue::all(&[arg]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("`{op}` runs: {e:?}"))
}

/// `v` is the int `n`.
fn assert_int(v: Value, n: i64, what: &str) {
    assert!(matches!(v, Value::Int(m) if m == n), "{what} is {n}: got {v:?}");
}

/// A list of ints, as a value.
fn int_list(interp: &mut Interpreter, items: &[i64]) -> Value {
    let kb = interp.kb_mut();
    let items: Vec<_> = items
        .iter()
        .map(|&n| kb.alloc(Term::Const(Literal::Int(n))))
        .collect();
    Value::term(kb.build_list(&items))
}

/// THE ROW. `g(?x, 7)`, where `?x` names the parameter: the law binds `?a` to `?x`, and the body
/// is `?x`. `g` has no body, so the call runs only where the law rewrote it. Both ways, the load
/// refused the body: "expected surface expression, got bottom".
#[test]
fn a_parameter_written_as_a_variable_is_rewritten() {
    let mut interp = interp_with("  operation byParam(x: Int64) -> Int64 = g(?x, 7)\n");
    assert_int(call(&mut interp, "byParam", Value::Int(3)), 3, "`byParam(3)`");
}

/// A `let` binder written `?y`, as the parameter above.
#[test]
fn a_let_binder_written_as_a_variable_is_rewritten() {
    let mut interp = interp_with(
        "  operation byLet(x: Int64) -> Int64 =\n    let y = x\n    g(?y, 7)\n",
    );
    assert_int(call(&mut interp, "byLet", Value::Int(3)), 3, "`byLet(3)`");
}

/// A `match` binder written `?h`, as the parameter above.
#[test]
fn a_match_binder_written_as_a_variable_is_rewritten() {
    let mut interp = interp_with(
        "  operation byArm(x: Int64) -> Int64 =\n    match [x]\n      case nil() -> 0\n      case cons(h, t) -> g(?h, 7)\n",
    );
    assert_int(call(&mut interp, "byArm", Value::Int(3)), 3, "`byArm(3)`");
}

/// A variable is not taken for a constructor of the law. `size(?xs)` is no `size(nil())`, so the
/// law leaves the call, and `sizeByVariable([1, 2])` runs `size`'s body: 2. Both ways, `?xs` took
/// `nil()`, the law fired, and the body was `0` whatever the list.
#[test]
fn a_variable_is_not_taken_for_a_constructor_the_law_matches() {
    let mut interp = interp_with(
        "  operation sizeByVariable(xs: List[T = Int64]) -> Int64 = size(?xs)\n",
    );
    let two = int_list(&mut interp, &[1, 2]);
    assert_int(call(&mut interp, "sizeByVariable", two), 2, "`sizeByVariable([1, 2])`");
}

/// An anonymous `?` is not taken for a constructor of the law either. `size(?)` is no
/// `size(nil())`, so the law leaves the call, and the `?` stands where the body reads a value:
/// the load refuses it there, as it refuses any `?` read for a value (WI-20261020-VQPRP). Both
/// ways, the `?` took `nil()`, the law fired, and `sizeOfAny()` was `0`.
#[test]
fn an_anonymous_variable_is_not_taken_for_a_constructor_the_law_matches() {
    let refused = crate::common::load_errors_of(&format!(
        "{BASE}  operation sizeOfAny() -> Int64 = size(?)\nend\n"
    ));
    assert!(
        refused.iter().any(|e| e.contains("got `?`, which is no value")),
        "the `?` is refused where it is read: {refused:?}"
    );
}

/// `kb.simplify(g(?q, 7))` is `?q`. Both ways, the term was refused, as the body above was.
#[test]
fn simplify_passes_a_variable_through_the_law() {
    let mut kb = crate::common::load_kb_with(&format!("{BASE}end\n"));
    let g = kb.try_resolve_symbol("s35co.free.g").expect("g");
    let name = kb.intern("q");
    let q = kb.fresh_var(name);
    let q = kb.alloc(Term::Var(Var::Global(q)));
    let seven = kb.alloc(Term::Const(Literal::Int(7)));
    let term = kb.alloc(Term::Fn {
        functor: g,
        pos_args: SmallVec::from_slice(&[q, seven]),
        named_args: SmallVec::new(),
    });
    let out = kb.simplify(term).expect("`g(?q, 7)` types");
    assert_eq!(out, q, "the law passes `?q` through: got {:?}", kb.get_term(out));
}

/// THE CONTROL, passing either way by design: a parameter written bare is no variable, so the law
/// fires on `g(x, 7)` whichever way it matches. `g` has no body: 3 says the law fired.
#[test]
fn control_a_parameter_written_bare_fires_either_way() {
    let mut interp = interp_with("");
    assert_int(call(&mut interp, "byName", Value::Int(3)), 3, "`byName(3)`");
}

/// THE CONTROL, passing either way by design: `size(xs)` with `xs` bare is no `size(nil())`
/// whichever way the law matches, and runs `size`'s body.
#[test]
fn control_a_bare_parameter_is_not_taken_for_a_constructor_either_way() {
    let mut interp = interp_with("");
    let two = int_list(&mut interp, &[1, 2]);
    assert_int(call(&mut interp, "sizeByName", two), 2, "`sizeByName([1, 2])`");
}

/// THE CONTROL, passing either way by design: a rule body's `?q` is a De Bruijn index, which
/// neither matcher binds, so the law rewrites `?r <=> g(?q, 7)` to `?r <=> ?q` at load.
#[test]
fn control_a_rule_body_variable_fires_either_way() {
    let mut kb = crate::common::load_kb_with(&format!("{BASE}end\n"));
    let rows = crate::common::pattern_unary(&mut kb, "s35co.free.r(?r, 5)");
    assert!(
        matches!(rows.as_slice(), [(Value::Int(5), true)]),
        "`r(?r, 5)` answers 5: {rows:?}"
    );
}
