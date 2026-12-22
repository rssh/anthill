//! WI-20261221-0H36M (058 §3.6) — a `fact DefaultProvider(…)` whose `spec` or `provider` names
//! no sort is refused at load (`LoadError::MalformedDefaultProvider`), naming the mark.
//!
//! MEASURED before (2026-12-21, the debug CLI): `provider: 42`, `provider: "Rival"` and a
//! `provider` left out each crashed the load at a debug assertion in the defaults pass, which
//! runs before the typer's field-type check was expected to refuse them; a release build
//! dropped the mark without a word. The typer refuses the literal later ("expected Symbol, got
//! Int64"), and nothing refused the left-out field, a fresh variable: that mark did nothing.
//!
//! BACK-OUT (MEASURED 2026-12-21, the refusal replaced by the skip a release build made): the
//! three refusal rows fail. The control passes either way by design: a well-formed mark picks
//! its provider. The positional row has its own back-out, at its site.

use crate::common::{assert_refused_naming, run_int64, try_load_kb_with};

/// `Desc` at `Leaf`, provided by `Rival` (7) and `Other` (9) — a tie a mark settles — with
/// `mark` written beside them.
fn program(mark: &str) -> String {
    format!(
        r#"
namespace defmark.p
  import anthill.prelude.{{Int64}}
  import anthill.reflect.typing.{{DefaultProvider}}

  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end

  sort Leaf
    entity leaf
  end

  sort Rival
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Int64 = 7
  end

  sort Other
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Int64 = 9
  end

  {mark}

  operation run() -> Int64 = Desc.describe(leaf())
end
"#
    )
}

fn refused(mark: &str, field: &str) {
    refused_because(mark, &format!("its `{field}` names no sort"));
}

fn refused_because(mark: &str, why: &str) {
    let errs = try_load_kb_with(&program(mark))
        .err()
        .unwrap_or_else(|| panic!("`{mark}` must be refused"));
    assert_refused_naming(&errs, &["is no default mark", why], mark);
}

#[test]
fn a_mark_whose_provider_is_a_literal_is_refused() {
    refused("fact DefaultProvider(spec: Desc, provider: 42)", "provider");
}

/// The case nothing else refuses: the field left out is a fresh variable, which the typer's
/// field-type check admits.
#[test]
fn a_mark_whose_provider_is_left_out_is_refused() {
    refused("fact DefaultProvider(spec: Desc)", "provider");
}

#[test]
fn a_mark_whose_spec_is_a_string_is_refused() {
    refused(
        "fact DefaultProvider(spec: \"Desc\", provider: Rival)",
        "spec",
    );
}

/// A mark written by position is refused, saying so: the `default_provider` relation asks
/// for a mark by name and does not see one written so, a positional fact of the library's
/// `DefaultProvider` being stored as written under every recipe (MEASURED 2026-12-22, the
/// one-call recipe and CLI too: `default_provider(Desc, ?C, ?W)`
/// and `DefaultProvider(spec: ?S, provider: ?W)` answered nothing over this mark, while
/// `DefaultProvider(?S, ?W)` answered it). Read by the index alone, it settled a dispatch
/// the relation did not know; read by name alone, it was refused as naming no sort (found
/// by /code-review). BACK-OUT (MEASURED 2026-12-22, the positional refusal removed): fails
/// at its first row, refused as naming no `spec` instead.
#[test]
fn a_mark_written_by_position_is_refused() {
    for mark in [
        "fact DefaultProvider(Desc, Rival)",
        "fact DefaultProvider(Desc, provider: Rival)",
        "fact DefaultProvider(Desc, 42)",
    ] {
        refused_because(mark, "its fields are written by position");
    }
}

/// THE CONTROL: a well-formed mark settles the tie for its provider.
#[test]
fn a_well_formed_mark_picks_its_provider() {
    assert_eq!(
        run_int64(
            &program("fact DefaultProvider(spec: Desc, provider: Rival)"),
            "defmark.p.run"
        ),
        Ok(7)
    );
}
