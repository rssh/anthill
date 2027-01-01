//! WI-20261221-0H36M, second part — a provision whose binding names, in the spec, a `const` or
//! a relation rather than an operation is refused at load, and the typer, which reads the
//! provision before that refusal, passes the key by (`typing/requires.rs`
//! `bound_member_requirements_of_row`).
//!
//! A provision binds its spec's type parameters and operations, and a binding of any other name
//! is a load error (§8.7, WI-20261126-DHB0C). The typer reads a provision's members before that
//! check runs, in the same load, and resolved the key as a NAME of the spec: a `const` or a
//! relation of that name was met as an operation with no record — a debug build's stop, on a
//! program the load refuses. A release build skipped the binding and the load was refused naming
//! the key, as it is now. The member is a third sort's with a requirement, the one kind of member
//! the typer reads a record for there (WI-20261105-0BD56).
//!
//! Back-out (MEASURED 2026-12-24, `typing/requires.rs` restored by hash):
//!   1. as at HEAD — the two refusal rows fail at its debug assertion ("one of the two has no
//!      operation record");
//!   2. the fix without its test that the name is an operation — the same two rows fail at the
//!      panic that replaced the assertion.
//!
//! The CONTROLS pass under both, by design: a key naming nothing of the spec never resolved, and a
//! key naming the spec's operation has its record.

use anthill_core::eval;

/// The program, with `member` written into the spec and `binding` into the provision.
fn program(case: &str, member: &str, binding: &str) -> String {
    format!(
        r#"
namespace test.n0h36m.{case}
  import anthill.prelude.{{Int64}}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
{member}
  end
  sort Tag
    sort G = ?
    operation tagval(x: G) -> Int64
  end
  sort Leaf
    entity leaf
    provides Tag[G = Leaf]
    operation tagval(x: Leaf) -> Int64 = 7
  end
  sort LeafDesc
    sort L = ?
    requires Tag[G = L]
    operation describeLeaf(x: L) -> Int64 = Tag.tagval(x)
    operation cc() -> Int64 = 2
  end
  namespace Leaf
    provides Desc[T = Leaf, describe = LeafDesc.describeLeaf{binding}]
  end
  operation go() -> Int64 = Desc.describe(leaf())
end
"#
    )
}

/// The load's one error, which names the binding `key` as no parameter and no operation of `Desc`.
fn refused_naming(src: &str, key: &str) {
    let errors = crate::common::load_errors_of(src);
    let want = format!("binds `{key}`, which is no parameter of");
    assert!(
        errors.len() == 1 && errors[0].contains(&want) && errors[0].contains("and no operation of it"),
        "the load should be refused once, naming `{key}` as no parameter or operation of `Desc`: {errors:#?}"
    );
}

/// A `const` of the spec bound as if an operation.
#[test]
fn a_key_naming_a_const_of_the_spec_is_refused_at_load() {
    let src = program("konst", "    const c: Int64", ", c = LeafDesc.cc");
    refused_naming(&src, "c");
}

/// A relation of the spec bound as if an operation.
#[test]
fn a_key_naming_a_relation_of_the_spec_is_refused_at_load() {
    let src = program(
        "relation",
        "    rule rel(?x: anthill.prelude.Int64) :- ?x = 1",
        ", rel = LeafDesc.cc",
    );
    refused_naming(&src, "rel");
}

/// CONTROL — a key naming nothing of the spec: refused as it always was, and the typer never
/// resolved it. Passes either way.
#[test]
fn a_key_naming_nothing_of_the_spec_is_refused_as_before() {
    let src = program("nothing", "", ", nosuch = LeafDesc.cc");
    refused_naming(&src, "nosuch");
}

/// CONTROL — the spec's own operation bound to the third sort's member: it loads, and the call
/// enters the member with its requirement at the binding (`Tag[G = Leaf]`, whose `tagval` is 7).
/// Passes either way.
#[test]
fn a_key_naming_the_specs_operation_binds_the_member() {
    let src = program("operation", "", "");
    let mut interp = crate::common::interp_for(&src);
    let got = interp
        .call("test.n0h36m.operation.go", &eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(
        matches!(got, Ok(eval::Value::Int(7))),
        "`go()` should answer 7: {got:?}"
    );
}
