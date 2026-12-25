//! WI-20261221-0H36M, second part — a type naming an unresolved name, written with a binding
//! the call fills with a type that holds a value, is refused naming the name, and the typer
//! does not stop on it (`typing/result.rs` `sort_application_value`, and the splice into a type
//! occurrence in `rewrite_occ_deep`).
//!
//! σ splices a binding the term walk cannot hold — a type holding a value, such as `Foo[T =
//! Int64, N = 3]` — back into the type that names its variable, and rebuilds the application
//! around it through the type builders, which took a head only if it was a sort or a sort's
//! constructor. A name the loader resolved to nothing and reported is neither, and the typer
//! stopped before the load could report it: under a return type that holds a value, at the
//! debug assertion in `rewrite_occ_deep` (a release build kept the term walk's answer, the
//! binding dropped, and the load was refused naming the name); in a callback's parameter, at the
//! panic in `value_to_type_child` that is in every build. Now the application of such a name is
//! rebuilt as written, as the bare name already was, and the load is refused by the loader's
//! report.
//!
//! Back-out (MEASURED 2026-12-25, `result.rs` restored by hash, each alone):
//!   1. as at HEAD — the three refusal rows fail, the first at `rewrite_occ_deep`'s debug
//!      assertion, the other two at `value_to_type_child`'s panic;
//!   2. the unresolved head not admitted (`sort_application_value`) — the same three fail, the
//!      first at the panic that replaced the assertion;
//!   3. that panic taken out, the term walk's answer kept as a release build did — none here: the
//!      head is admitted before it; `kb/typing/tests.rs`'s `should_panic` row fails.
//!
//! The CONTROL row passes under all three: `Option` is a sort.

use anthill_core::eval;

/// One of the three shapes, `head` written where the type names a sort.
fn program(case: &str, shape: &str, head: &str) -> String {
    let ops = match shape {
        "ret" => format!(
            "  operation ret[A](x: A) -> Foo[T = {head}[T = A], N = 3] = foo(v: some(x))\n  \
             operation go() -> Int64 =\n    let f = ret(mk(1))\n    2"
        ),
        "after" => format!(
            "  operation cb[A](x: A, f: (y: {head}[T = A]) -> Int64) -> Int64 = 1\n  \
             operation go() -> Int64 = cb(mk(1), lambda (y) -> 2)"
        ),
        "before" => format!(
            "  operation cb[A](f: (y: {head}[T = A]) -> Int64, x: A) -> Int64 = 1\n  \
             operation go() -> Int64 = cb(lambda (y) -> 2, mk(1))"
        ),
        other => panic!("no shape {other}"),
    };
    format!(
        r#"
namespace test.n0h36m_unres.{case}
  import anthill.prelude.{{Int64, Option}}
  import anthill.prelude.Option.{{some}}
  sort Foo
    sort T = ?
    sort N = ?
    entity foo(v: T)
  end
  operation mk(x: Int64) -> Foo[T = Int64, N = 3] = foo(v: x)
{ops}
end
"#
    )
}

/// The load is refused, and one of its errors is the loader's report of `Bogus`.
fn refused_naming_bogus(case: &str, shape: &str) {
    let errors = crate::common::load_errors_of(&program(case, shape, "Bogus"));
    assert!(
        errors.iter().any(|e| e.contains("unresolved name 'Bogus'")),
        "`{shape}` should be refused naming `Bogus`: {errors:#?}"
    );
}

/// `Foo[T = Bogus[T = A], N = 3]` returned, `A` a `Foo[T = Int64, N = 3]`.
#[test]
fn an_unresolved_type_under_a_return_that_holds_a_value_is_refused_naming_it() {
    refused_naming_bogus("ret", "ret");
}

/// `(y: Bogus[T = A]) -> Int64` a callback's type, `A` fixed by the argument before it.
#[test]
fn an_unresolved_type_in_a_callbacks_parameter_is_refused_naming_it() {
    refused_naming_bogus("after", "after");
}

/// The same, the callback first and `A` fixed after it.
#[test]
fn an_unresolved_type_in_a_callback_before_its_argument_is_refused_naming_it() {
    refused_naming_bogus("before", "before");
}

/// CONTROL — `Option` in `Bogus`'s place: each shape loads and runs. Passes either way.
#[test]
fn a_sort_in_its_place_loads_and_runs() {
    for (shape, want) in [("ret", 2), ("after", 1), ("before", 1)] {
        let case = format!("ok_{shape}");
        let src = program(&case, shape, "Option");
        let mut interp = crate::common::interp_for(&src);
        let got = interp
            .call(
                &format!("test.n0h36m_unres.{case}.go"),
                &eval::HostValue::all(&[]),
            )
            .map(|h| h.value);
        assert!(
            matches!(got, Ok(eval::Value::Int(n)) if n == want),
            "`{shape}` should answer {want}: {got:?}"
        );
    }
}
