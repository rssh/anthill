//! Kernel-language §5.1 (user, 2026-12-21: "let use secondary entries instead facts") — a
//! provision is written with `provides`, and the loader records it as an
//! `anthill.reflect.SortProvidesInfo` row and its conditions as `ProvidesConditionInfo` rows:
//! the loader is the one writer of both. A program's own `fact` or `rule` at either is refused
//! at load (`LoadError::ClauseOfProvisionRecord`). A provision for a type declared elsewhere,
//! one a library declares, is written in a `namespace <Type> … end` entry at its address, or as
//! a witness.
//!
//! MEASURED before (2026-12-21): `fact SortProvidesInfo(sort_ref: W, spec: Shows[T = Foo])`
//! loaded clean, and stored its spec as `Shows[T = Foo]` where `provides Shows[T = Foo]` in
//! `W` stores `SortView(Shows, T: Foo)`. The typer's two readings of a row's carrier then
//! disagreed about the one row: `row_about` took it for a provision at `W`, reading no binding
//! off a view that is no `SortView`, and `row_dispatches_at` for one at `Foo`. Over the whole
//! workspace and the generated families, no row the loader writes had that shape (a temporary
//! probe in both readers, live: ~1 860 calls in wi_05zqe's 24 rows alone).
//!
//! BACK-OUT (MEASURED 2026-12-21, `refuse_if_head_is_a_provision_record` answering `false`):
//! the three refusal rows fail. The three `provides` rows pass either way by design: they are
//! the control that the spelling the refusal names runs — in a witness, at the address of a
//! type another file declares, and at the address of a type of the standard library, which the
//! product loads and seals before the program (reviewed: the second alone never met a sealed
//! library).

use crate::common::{assert_refused_naming, interp_for, interp_for_files, try_load_kb_with};
use anthill_core::eval::{HostValue, Value};

const SHOWS_AND_FOO: &str = r#"
  sort Shows
    sort T = ?
    operation show(x: T) -> String
  end

  sort Foo
    entity foo(n: Int64)
  end
"#;

/// A program of `SHOWS_AND_FOO` and a sort `W` that writes `show` for a `Foo`: `in_w` written
/// in `W`'s body, `after` beside it.
fn program(in_w: &str, after: &str) -> String {
    format!(
        r#"
namespace hand.prov
  import anthill.prelude.{{Int64, String}}
  import anthill.reflect.{{SortProvidesInfo, ProvidesConditionInfo}}
{SHOWS_AND_FOO}
  sort W
    entity w
    operation show(x: Foo) -> String = "by W"
{in_w}
  end
{after}

  operation main() -> String = Shows.show(foo(n: 1))
end
"#
    )
}

fn refusals_of(source: &str) -> Vec<String> {
    try_load_kb_with(source)
        .err()
        .unwrap_or_else(|| panic!("the load must be refused:\n{source}"))
}

fn main_of(mut interp: anthill_core::eval::Interpreter, entry: &str) -> String {
    match interp.call(entry, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Str(s)) => s,
        other => panic!("`{entry}` must run to a String: {other:?}"),
    }
}

#[test]
fn a_provision_written_as_the_relations_own_fact_is_refused() {
    let errs = refusals_of(&program(
        "",
        "  fact SortProvidesInfo(sort_ref: W, spec: Shows[T = Foo])",
    ));
    assert_refused_naming(
        &errs,
        &[
            "a fact whose head is `anthill.reflect.SortProvidesInfo` is refused",
            "the loader's record of a `provides` clause",
            "provides Spec[…]",
            "namespace <Type> … end",
        ],
        "a provision written as `SortProvidesInfo`'s own fact",
    );
}

#[test]
fn a_provision_written_as_the_relations_own_rule_is_refused() {
    let errs = refusals_of(&program(
        "",
        "  rule SortProvidesInfo(sort_ref: W, spec: Shows[T = Foo]) :- true",
    ));
    assert_refused_naming(
        &errs,
        &["a rule whose head is `anthill.reflect.SortProvidesInfo` is refused"],
        "a provision written as `SortProvidesInfo`'s own rule",
    );
}

#[test]
fn a_condition_written_as_the_relations_own_rule_is_refused() {
    let errs = refusals_of(&program(
        "    provides Shows[T = Foo]",
        "  rule ProvidesConditionInfo(sort_ref: W, provided: Shows[T = Foo], condition: Shows[T = Int64], \
         clause: 0) :- true",
    ));
    assert_refused_naming(
        &errs,
        &["a rule whose head is `anthill.reflect.ProvidesConditionInfo` is refused"],
        "a condition written as `ProvidesConditionInfo`'s own rule",
    );
}

/// THE CONTROL: the same provision, `W` a witness for `Foo`, written with `provides`.
#[test]
fn the_same_provision_written_with_provides_runs() {
    let interp = interp_for(&program("    provides Shows[T = Foo]", ""));
    assert_eq!(main_of(interp, "hand.prov.main"), "by W");
}

/// THE CONTROL for a type another file declares, one the program does not edit, loaded with
/// the program as the product loads every file but the standard library's: `Foo` provides
/// `Shows` in an entry at `Foo`'s address, in the program's own file.
#[test]
fn a_provision_for_a_type_declared_elsewhere_is_written_at_its_address() {
    let library = format!(
        "\nnamespace hand.lib\n  import anthill.prelude.{{Int64, String}}\n{SHOWS_AND_FOO}end\n"
    );
    let program = r#"
namespace hand.lib.Foo
  import anthill.prelude.{String}
  import hand.lib.{Shows}

  operation show(x: Foo) -> String = "by the entry"
  provides Shows[T = Foo]
end

namespace hand.app
  import anthill.prelude.{String}
  import hand.lib.{Shows}
  import hand.lib.Foo.{foo}

  operation main() -> String = Shows.show(foo(n: 1))
end
"#;
    let interp = interp_for_files(&[&library, program]);
    assert_eq!(main_of(interp, "hand.app.main"), "by the entry");
}

/// THE CONTROL for a library loaded, and sealed, before the program — the standard library, as
/// the product loads it (kernel-language §8.3): the program's own spec `Shows`, provided at the
/// library's `Int64` in an entry at its address.
#[test]
fn a_provision_at_a_sealed_librarys_type_is_written_at_its_address() {
    let interp = interp_for(
        r#"
namespace anthill.prelude.Int64
  import anthill.prelude.{String}
  import hand.own.{Shows}

  operation show(x: Int64) -> String = "by the entry"
  provides Shows[T = Int64]
end

namespace hand.own
  import anthill.prelude.{Int64, String}

  sort Shows
    sort T = ?
    operation show(x: T) -> String
  end

  operation main() -> String = Shows.show(7)
end
"#,
    );
    assert_eq!(main_of(interp, "hand.own.main"), "by the entry");
}
