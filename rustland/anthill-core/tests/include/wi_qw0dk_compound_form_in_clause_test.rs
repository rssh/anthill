//! WI-20261222-QW0DK — a compound expression (`if`, `let`, `match`, `lambda`) in a `requires`
//! or `ensures` clause or in an effect guard is refused at load as not implemented (decided
//! with the user 2026-12-22; the ticket, PreOpened, is to lower it as an operation body does).
//!
//! What it did before (MEASURED 2026-12-22, the debug CLI): a clause is converted as a term,
//! which kept the parser's positional layout of the form, while every reader of the clause
//! reads the named layout an operation body builds — so each part read `⊥`. `requires eq(b, if
//! true then 0 else 1)` was refused at 1:1 as comparing `if bottom then bottom else bottom`,
//! the same in an `ensures` and a guard; a `match` read `match bottom { }`, a `let`
//! `let let_expr(pattern_var(y), 1, y) = bottom in bottom`; and a `lambda` nothing compared
//! loaded and ran with its body `⊥`.
//!
//! ── WHICH ROWS FAIL WHEN THE REFUSAL IS BACKED OUT (measured 2026-12-22) ──────
//!
//! With `Loader::compound_expression_in_clause` answering `None`, the three refusal rows fail,
//! each at its first program, on the old message — `1:1: type mismatch … expected `eq(b, if
//! bottom then bottom else bottom)` …` for the `requires`, the `ensures` and the ground-label
//! guard. The two controls pass either way, by design.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

const HEADER: &str = "  import anthill.prelude.{Unit, Int64, Cell}
  import anthill.prelude.PartialEq.{eq}
  import anthill.prelude.Option.{some, none}
  rule known(?x, ?f) :- true
  sort Boom
    entity boom
  end
";

fn program(ns: &str, decls: &str) -> String {
    format!("namespace qw0dk.{ns}\n{HEADER}{decls}\nend\n")
}

/// The one refusal `decls` gets, which names the form and where it is written.
fn refused_once(ns: &str, decls: &str, form: &str, position: &str) {
    let errs = load_errors_of(&program(ns, decls));
    assert_refused_naming(
        &errs,
        &[
            &format!("`{form}` in {position} is not implemented"),
            "WI-20261222-QW0DK",
        ],
        ns,
    );
    assert_eq!(
        errs.len(),
        1,
        "{ns}: refused once, by the form, and nothing after it: {errs:?}"
    );
}

#[test]
fn each_compound_form_in_a_requires_clause_is_refused() {
    for (ns, clause, form) in [
        ("rif", "requires eq(b, if true then 0 else 1)", "if"),
        (
            "rmatch",
            "requires eq(b, match some(0) case some(x) -> x case none() -> 1)",
            "match",
        ),
        ("rlet", "requires eq(b, let y = 1\n      y)", "let"),
        (
            "rlambda",
            "requires known(b, lambda (y: Int64) -> y + b)",
            "lambda",
        ),
    ] {
        let decls = format!("  operation f(b: Int64) -> Int64\n    {clause}\n    = b");
        refused_once(ns, &decls, form, "a `requires` clause");
    }
}

#[test]
fn a_compound_form_in_an_ensures_clause_is_refused() {
    refused_once(
        "ens",
        "  operation f(b: Int64) -> Int64\n    ensures eq(result, if true then 0 else 1)\n    = b",
        "if",
        "an `ensures` clause",
    );
}

/// Both carriers of a guarded effect: a ground label's guard is a term list, a denoted label's
/// (`Modify[c]`) a value list.
#[test]
fn a_compound_form_in_an_effect_guard_is_refused() {
    refused_once(
        "gground",
        "  operation f(b: Int64) -> Unit\n    effects { Error[Boom] :- eq(b, if true then 0 else 1) } = ()",
        "if",
        "an effect guard",
    );
    refused_once(
        "gdenoted",
        "  operation f(c: Cell, b: Int64) -> Unit\n    effects { Modify[c] :- eq(b, if true then 0 else 1) } = ()",
        "if",
        "an effect guard",
    );
}

/// CONTROL: the same `if` in the operation's body is an expression the body lowers, and runs.
#[test]
fn the_form_in_the_body_runs() {
    let src = program(
        "body",
        "  operation f(b: Int64) -> Int64 = if eq(b, 0) then 10 else 20\n  operation go() -> Int64 = f(0)",
    );
    assert_eq!(run_int64(&src, "qw0dk.body.go"), Ok(10));
}

/// CONTROL: inside a quote a clause holds the form as written — data, which is not refused.
#[test]
fn the_form_in_a_quote_is_not_refused() {
    let src = r#"
namespace qw0dk.quoted
  import anthill.prelude.{Int64}
  import anthill.reflect.{Term, quoted}
  entity Pattern(t: Term)
  rule holds(?x, ?p) :- true
  operation h(x: Int64) -> Int64
    requires holds(x, Pattern(t: quoted(term: if true then 1 else 2)))
    = x + 6
  operation go() -> Int64 = h(1)
end
"#;
    assert_eq!(run_int64(src, "qw0dk.quoted.go"), Ok(7));
}
