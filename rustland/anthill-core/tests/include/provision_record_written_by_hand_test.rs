//! Kernel-language §5.1 (user, 2026-12-21: "let use secondary entries instead facts") — a
//! provision is written with `provides`, and the loader records it as an
//! `anthill.reflect.SortProvidesInfo` row and its conditions as `ProvidesConditionInfo` rows:
//! the loader is the one writer of both. A program's own `fact` or `rule` at either is refused
//! at load (`LoadError::ClauseOfLoaderRecord`). A provision for a type declared elsewhere,
//! one a library declares, is written in a `namespace <Type> … end` entry at its address, or as
//! a witness. So is a program's own clause STORED AS A FACT of `SortRequiresInfo` and
//! `SortGoalInfo`, the loader's records of a `requires` clause — a `fact`, or a `rule` whose
//! body is `true`. A guarded `rule SortRequiresInfo(…) :- …` is not: the typer reads none, and
//! `anthill run` finds an entry point that holds only where its guard does through one (user,
//! 2026-12-21, "A").
//!
//! MEASURED before (2026-12-21): `fact SortProvidesInfo(sort_ref: W, spec: Shows[T = Foo])`
//! loaded clean, and stored its spec as `Shows[T = Foo]` where `provides Shows[T = Foo]` in
//! `W` stores `SortView(Shows, T: Foo)`. The typer's two readings of a row's carrier then
//! disagreed about the one row: `row_about` took it for a provision at `W`, reading no binding
//! off a view that is no `SortView`, and `row_dispatches_at` for one at `Foo`. Over the whole
//! workspace and the generated families, no row the loader writes had that shape (a temporary
//! probe in both readers, live: ~1 860 calls in wi_05zqe's 24 rows alone). A program's own
//! `SortRequiresInfo` row whose spec was `Other[T = Int64]` (no `SortView`), `42`, `"text"` or
//! `box(n: 1)` loaded clean and required nothing: `Foo provides MySpec` loaded with nothing
//! providing the `Other` the row stated.
//!
//! BACK-OUT (MEASURED 2026-12-21, `refuse_if_head_is_a_loader_record` answering `false`):
//! the seven refusal rows fail. The six other rows pass either way by design: they are the
//! control that the spelling the refusal names is read — `provides` in a witness, at the
//! address of a type another file declares, and at the address of a type of the standard
//! library, which the product loads and seals before the program (reviewed: the second alone
//! never met a sealed library); `requires Spec[…]`, refused where nothing provides it;
//! `requires <goal>`, held at an instance it refutes — and that a guarded rule is left alone.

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

/// `MySpec`, which a sort `Foo` provides, and nothing providing `Other`; `in_spec` written in
/// `MySpec`'s body, `after` beside the sorts.
fn requiring_program(in_spec: &str, after: &str) -> String {
    format!(
        r#"
namespace hand.req
  import anthill.prelude.{{Int64, Eq}}
  import anthill.reflect.{{SortRequiresInfo}}

  sort Other
    sort T = ?
    operation other(x: T) -> Int64
  end

  sort MySpec
    sort T = ?
{in_spec}
    operation get(x: T) -> Int64
  end

  sort Foo
    entity foo(n: Int64)
    operation get(x: Foo) -> Int64 = 1
    provides MySpec[T = Foo]
  end
{after}
end
"#
    )
}

#[test]
fn a_requirement_written_as_the_relations_own_fact_is_refused() {
    let errs = refusals_of(&requiring_program(
        "",
        "  fact SortRequiresInfo(sort_ref: MySpec, spec: Other[T = Int64])",
    ));
    assert_refused_naming(
        &errs,
        &[
            "a fact whose head is `anthill.reflect.SortRequiresInfo` is refused",
            "the loader's record of a `requires` clause",
            "requires Spec[…]",
        ],
        "a requirement written as `SortRequiresInfo`'s own fact",
    );
}

/// THE CONTROL: the same requirement written with `requires` is read — `Foo`'s provision of
/// `MySpec` is refused, nothing providing the `Other[T = Int64]` it requires.
#[test]
fn the_same_requirement_written_with_requires_is_read() {
    let errs = refusals_of(&requiring_program("    requires Other[T = Int64]", ""));
    assert_refused_naming(
        &errs,
        &["'hand.req.Foo' provides 'hand.req.MySpec', which requires 'hand.req.Other'"],
        "a requirement written with `requires` that nothing provides",
    );
}

/// A `rule` whose body is `true` is stored as a fact, and the typer read one as the spec's
/// requirement (MEASURED 2026-12-21: `rule SortRequiresInfo(sort_ref: MySpec, spec: Other) :-
/// true` refused `Foo`'s provision of `MySpec` for the `Other` it stated).
#[test]
fn a_requirement_written_as_a_rule_that_holds_outright_is_refused() {
    let errs = refusals_of(&requiring_program(
        "",
        "  rule SortRequiresInfo(sort_ref: MySpec, spec: Other[T = Int64]) :- true",
    ));
    assert_refused_naming(
        &errs,
        &["a rule whose head is `anthill.reflect.SortRequiresInfo` is refused"],
        "a requirement written as a rule of `SortRequiresInfo` whose body is `true`",
    );
}

/// THE CONTROL that a guarded rule is left alone: the typer reads no rule of the relation
/// (`stated_sort_requires` asks `is_fact`), so `Foo`'s provision loads, and `anthill run`'s
/// entry discovery resolves such a row (anthill-cli's run fixtures).
#[test]
fn a_guarded_requirement_rule_is_left_alone() {
    let src = requiring_program(
        "",
        "  entity enabled(value: Int64)\n  fact enabled(value: 1)\n  \
         rule SortRequiresInfo(sort_ref: MySpec, spec: Other[T = Int64]) :- enabled(value: 1)",
    );
    if let Err(errs) = try_load_kb_with(&src) {
        panic!("a guarded rule of `SortRequiresInfo` must load: {errs:#?}");
    }
}

/// `Text`, whose parameter `Trust` must be an entity of `TrustLevel`; `in_text` written in
/// `Text`'s body, `after` beside it.
fn goal_program(in_text: &str, after: &str) -> String {
    format!(
        r#"
namespace hand.goal
  import anthill.prelude.{{String, Int64, Unit, todo}}
  import anthill.reflect.{{SortGoalInfo}}
  import anthill.reflect.typing.{{is_entity_of}}

  enum TrustLevel
    entity Public
    entity Untrusted
  end

  enum Text
    sort Trust = ?
{in_text}
    entity text(raw: String)
  end
{after}
end
"#
    )
}

/// `SortGoalInfo` records a `requires <goal>` clause (proposal 062), and a program's own row
/// of it skipped the check a written goal is held to where it is declared (found by review).
#[test]
fn a_goal_requirement_written_as_the_relations_own_fact_is_refused() {
    let errs = refusals_of(&goal_program(
        "",
        "  fact SortGoalInfo(sort_ref: Text, goal: is_entity_of(Text.Trust, TrustLevel))",
    ));
    assert_refused_naming(
        &errs,
        &[
            "a fact whose head is `anthill.reflect.SortGoalInfo` is refused",
            "the loader's record of a `requires` clause",
            "requires <goal>",
        ],
        "a goal written as `SortGoalInfo`'s own fact",
    );
}

/// THE CONTROL: the same goal written with `requires` is held at an instance it refutes.
#[test]
fn the_same_goal_written_with_requires_is_held() {
    let errs = refusals_of(&goal_program(
        "    requires is_entity_of(Trust, TrustLevel)",
        "  operation f(t: Text[Trust = Int64]) -> Unit = todo()",
    ));
    assert_refused_naming(
        &errs,
        &["requires `is_entity_of(Trust, TrustLevel)` of its parameters, and at `Trust = Int64` it does not hold"],
        "a goal written with `requires`, at an instance it refutes",
    );
}

/// A rule whose only goal is a guard the loader folds into a head bound is stored as a fact
/// too, its body empty once folded; so it is refused where the body is known (found by
/// /code-review: the raw body's emptiness let it through, and the typer read it as `MySpec`'s
/// requirement — MEASURED 2026-12-21, `MySpec.get`'s dispatch then wanted an `Other`).
#[test]
fn a_requirement_rule_whose_guard_folds_away_is_refused() {
    let errs = refusals_of(&requiring_program(
        "",
        "  rule SortRequiresInfo[T](sort_ref: MySpec, spec: Other) :- Eq[T]",
    ));
    assert_refused_naming(
        &errs,
        &["a rule whose head is `anthill.reflect.SortRequiresInfo` is refused"],
        "a requirement written as a rule whose guard folds away",
    );
}
