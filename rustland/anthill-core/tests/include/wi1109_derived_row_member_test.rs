//! Kernel-language §5.1 — A ROW DERIVED THROUGH A SPEC'S PROVISION RUNS THE MEMBERS THAT SPEC
//! WRITES. `Mid provides Sp2[T = T]` beside `Mid.name(x: T) = Sz[T = T].tagOf() + 50`, with
//! `Mid requires Sz[T]`, gives `V`, which provides `Mid[T = Int64]`, the derived row `V provides
//! Sp2[T = Int64]` (WI-1109). `name` there is `Mid.name`, as it is at `Mid`'s own row: without
//! `V`, `Sp2.name(3)` answers 60 (`Sz` at `Int64` is 10).
//!
//! Before, the derived row was read as a provision `V` wrote with nothing in it:
//!
//!   * where `Sp2.name` has a default body, `Sp2.name(3)` ran it, by the typer's route and
//!     through `Dictionary.instance[Sp2[T = Int64]]()` alike, and answered 1, silently: adding
//!     `V`, which says nothing about `name`, turned 60 into 1;
//!   * where it has none, the supplier walk landed on `Mid.name` through `V`'s short-name table
//!     (`V` inherits it by name), the typer's route built `Mid.name`'s frame itself and answered
//!     60, and a dispatch through `V`'s dictionary failed at run time: "landed on `….Mid.name`,
//!     whose parent `….Mid` is neither the spec nor the provider of the dictionary (0 slot(s)
//!     …), so its 1 requirement slot(s) cannot be filled".
//!
//! Now the walk (`typing::resolve_op_target_at`) answers the member the derivation supplies
//! (`typing::member_of_the_derivation`) where the provider supplies nothing itself, and the
//! derived row's dictionary carries that member's frame, as it carries a bound member's
//! (`typing::requires::derived_members_of_row`), read at the provider's own row of the member's
//! sort (`bound_member_requirements_of_row`). Found during WI-20261127-V69PS, from
//! `docs/measurements/077-s3b/wi866/witness-dict.anthill`; the programs, measured with the CLI
//! before and after: `docs/measurements/077-s3b/derived-member/`.
//!
//! BACK-OUTS, each measured with this file but the last, measured with the CLI on its program:
//!   * the whole fix: four fail. `atInt` answers 1, not 60, in
//!     `a_derived_row_runs_the_member_its_spec_writes` and
//!     `the_member_passes_down_a_derived_forwarding`; `at_two_types_a_call_with_a_default_is_refused`
//!     loads clean, running the default; and
//!     `the_derived_rows_dictionary_carries_the_members_frame` fails at run time, "landed on
//!     `….Mid.name`, whose parent `….Mid` is neither the spec nor the provider of the
//!     dictionary";
//!   * the walk's answer alone (the `[]` arm as it was): the first three of those, the same
//!     way. The dispatch with no default still lands on `Mid.name` by `V`'s short-name table,
//!     and its frame is laid out;
//!   * the layout alone (`derived_members_of_row` answering nothing): three. The typer refuses
//!     `a_derived_row_runs_the_member_its_spec_writes` and
//!     `the_member_passes_down_a_derived_forwarding` at load, "no dictionary can answer: `….Mid.name`
//!     … a dictionary of `….Sp2` at `….V` carries no slot for them", and
//!     `the_derived_rows_dictionary_carries_the_members_frame` fails at run time as above;
//!   * the walk back through a derived forwarding (`member_of_the_derivation` reading the
//!     origin's own member only): `the_member_passes_down_a_derived_forwarding`, `atInt` 1;
//!   * the member's sort read at the carrier's own row of it (the parameters fixed by the
//!     member's signature alone): the program of `the_members_sort_is_read_at_the_carriers_row`
//!     is refused at load, "… names `….Mid.U` — a parameter of the member's sort that its
//!     signature does not fix at this provision" (`derived-member/unfixed.anthill`; found by
//!     /code-review).
//!
//! CONTROLS, passing in every configuration by design: `the_carriers_own_member_answers`,
//! `without_the_carrier_the_specs_own_row_answers`, `at_two_types_the_typers_route_answers_each`.

use anthill_core::eval::{self, HostValue};

use crate::common::{assert_refused_naming, interp_for, load_errors_of};

/// Each `(op, want)`: the nullary operation `op` of `src` answers the `Int64` `want`, all on one
/// load.
fn assert_ints(src: &str, rows: &[(&str, i64)]) {
    let mut interp = interp_for(src);
    for (op, want) in rows {
        match interp.call(op, &HostValue::all(&[])).map(|h| h.value) {
            Ok(eval::Value::Int(got)) => assert_eq!(got, *want, "`{op}`"),
            other => panic!("`{op}`: expected {want}, got {other:?}"),
        }
    }
}

/// The program, in namespace `ns`, with `Sp2.name`'s default body (`" = 1"`, or `""` for none)
/// and the carrier `V`'s body. `atInt` is the call by name; `viaDictAtInt` dispatches through
/// the dictionary `Dictionary.instance` builds, which no value decides.
fn program(ns: &str, default: &str, v_body: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, String}}
  import anthill.realization.runtime.Dictionary
  sort Sz
    sort T = ?
    operation tagOf() -> Int64
  end
  sort IntSz
    provides Sz[T = Int64]
    operation tagOf() -> Int64 = 10
  end
  sort StrSz
    provides Sz[T = String]
    operation tagOf() -> Int64 = 30
  end
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64{default}
  end
  sort Mid
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 50
  end
  sort V
    entity v
{v_body}  end
  operation atInt() -> Int64 = Sp2.name(3)
  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtInt() -> Int64 = nameVia(Dictionary.instance[Sp2[T = Int64]](), 3)
end
"#
    )
}

const AT_INT64: &str = "    provides Mid[T = Int64]\n";

/// `Sp2.name` has a default; `V` writes no `name`. Both routes run `Mid.name`.
#[test]
fn a_derived_row_runs_the_member_its_spec_writes() {
    assert_ints(
        &program("wi1109.dm.def", " = 1", AT_INT64),
        &[("wi1109.dm.def.atInt", 60), ("wi1109.dm.def.viaDictAtInt", 60)],
    );
}

/// `Sp2.name` has no default. The dispatch through `V`'s dictionary enters `Mid.name` with its
/// frame, `Sz` at `Int64`.
#[test]
fn the_derived_rows_dictionary_carries_the_members_frame() {
    assert_ints(
        &program("wi1109.dm.none", "", AT_INT64),
        &[("wi1109.dm.none.atInt", 60), ("wi1109.dm.none.viaDictAtInt", 60)],
    );
}

/// Two hops: `V provides Top[T = Int64]`, `Top provides Mid2[T = T]` and writes nothing, `Mid2
/// provides Sp2[T = T]` and writes `name`. The derivation gives `Top` its own row of `Sp2`, and
/// `V`'s is derived through it; `name` there is `Mid2.name`.
#[test]
fn the_member_passes_down_a_derived_forwarding() {
    assert_ints(
        r#"
namespace wi1109.dm.hop
  import anthill.prelude.{Int64}
  import anthill.realization.runtime.Dictionary
  sort Sz
    sort T = ?
    operation tagOf() -> Int64
  end
  sort IntSz
    provides Sz[T = Int64]
    operation tagOf() -> Int64 = 10
  end
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64 = 1
  end
  sort Mid2
    sort T = ?
    requires Sz[T = T]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = T].tagOf() + 50
  end
  sort Top
    sort T = ?
    provides Mid2[T = T]
  end
  sort V
    entity v
    provides Top[T = Int64]
  end
  operation atInt() -> Int64 = Sp2.name(3)
  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtInt() -> Int64 = nameVia(Dictionary.instance[Sp2[T = Int64]](), 3)
end
"#,
        &[("wi1109.dm.hop.atInt", 60), ("wi1109.dm.hop.viaDictAtInt", 60)],
    );
}

/// `Mid requires Sz[T = U]`, and `U` is in no signature of `Mid.name`: the member runs at `V`'s
/// own row of `Mid`, `U = String`, and reads `Sz` at `String` (30).
#[test]
fn the_members_sort_is_read_at_the_carriers_row() {
    assert_ints(
        r#"
namespace wi1109.dm.unf
  import anthill.prelude.{Int64, String}
  import anthill.realization.runtime.Dictionary
  sort Sz
    sort T = ?
    operation tagOf() -> Int64
  end
  sort StrSz
    provides Sz[T = String]
    operation tagOf() -> Int64 = 30
  end
  sort Sp2
    sort T = ?
    operation name(x: T) -> Int64 = 1
  end
  sort Mid
    sort T = ?
    sort U = ?
    requires Sz[T = U]
    provides Sp2[T = T]
    operation name(x: T) -> Int64 = Sz[T = U].tagOf() + 50
  end
  sort V
    entity v
    provides Mid[T = Int64, U = String]
  end
  operation atInt() -> Int64 = Sp2.name(3)
  operation nameVia(d: Sp2, x: d.T) -> Int64 = Sp2.name(x)
  operation viaDictAtInt() -> Int64 = nameVia(Dictionary.instance[Sp2[T = Int64]](), 3)
end
"#,
        &[("wi1109.dm.unf.atInt", 80), ("wi1109.dm.unf.viaDictAtInt", 80)],
    );
}

/// CONTROL — `V` writing its own `name` runs it, by both routes, with a default and without.
#[test]
fn the_carriers_own_member_answers() {
    let own = "    provides Mid[T = Int64]\n    operation name(x: Int64) -> Int64 = x * 2\n";
    assert_ints(
        &program("wi1109.dm.own", " = 1", own),
        &[("wi1109.dm.own.atInt", 6), ("wi1109.dm.own.viaDictAtInt", 6)],
    );
    assert_ints(
        &program("wi1109.dm.ownn", "", own),
        &[("wi1109.dm.ownn.atInt", 6), ("wi1109.dm.ownn.viaDictAtInt", 6)],
    );
}

/// CONTROL — with no carrier of `Mid` at `Int64`, `Sp2[T = Int64]` is `Mid`'s own row, every
/// operation of `Mid` having a body (kernel-language §5.1), and runs `Mid.name`.
#[test]
fn without_the_carrier_the_specs_own_row_answers() {
    assert_ints(
        &program("wi1109.dm.nov", " = 1", ""),
        &[("wi1109.dm.nov.atInt", 60), ("wi1109.dm.nov.viaDictAtInt", 60)],
    );
}

const AT_BOTH: &str = "    provides Mid[T = Int64]\n    provides Mid[T = String]\n";

/// `V` providing `Mid` at `Int64` and at `String` has two derived rows of `Sp2`, whose
/// `Mid.name` reads `Sz` at two types. A dictionary's layout holds one frame for a member, so
/// neither row's dictionary carries one, and with a default the call is refused at load, where
/// before it ran the default and answered 1.
#[test]
fn at_two_types_a_call_with_a_default_is_refused() {
    assert_refused_naming(
        &load_errors_of(&program("wi1109.dm.two", " = 1", AT_BOTH)),
        &[
            "a call of `wi1109.dm.two.Sp2.name` that no dictionary can answer",
            "a dictionary of `wi1109.dm.two.Sp2` at `wi1109.dm.two.V` carries no slot for them",
        ],
        "`Mid.name`'s frame at two types",
    );
}

/// CONTROL — [`at_two_types_a_call_with_a_default_is_refused`]'s program with no default: the
/// typer's route builds the member's frame itself and answers at both types, as it does where
/// `V` binds `name = Mid.name` at both (a dispatch through either dictionary fails at run time,
/// as it does there).
#[test]
fn at_two_types_the_typers_route_answers_each() {
    let src = program("wi1109.dm.twon", "", AT_BOTH).replace(
        "  operation nameVia",
        "  operation atStr() -> Int64 = Sp2.name(\"s\")\n  operation nameVia",
    );
    assert_ints(&src, &[("wi1109.dm.twon.atInt", 60), ("wi1109.dm.twon.atStr", 80)]);
}
