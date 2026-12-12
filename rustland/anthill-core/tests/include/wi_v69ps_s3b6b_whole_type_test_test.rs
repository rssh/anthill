//! 077 S3b step 6b (proposal 077 §9; WI-20261127-V69PS) — A MARKER AND A FUNCTION TYPE HAVE A
//! DOMAIN: THE WHOLE-TYPE TEST. A marker is a sort with no constructors and a type parameter whose
//! chain declares no operation (`sort Marker sort T = ? end`); its values are those of the sorts
//! that require it (`Tag requires Marker[T = Int64]`), so only the whole type tells `tag(n: 1)`
//! from `stag(s: "a")`, whose sort requires `Marker[T = String]`. A function type is `Function[A,
//! B, E]` (kernel-language §4.4), an arrow its spelling.
//!
//! The kernel derives `Marker provides SortDomain[T = Marker[T = T]] :- TypeValue[T = T]`, and the
//! same for `Function` over `A`, `B` and `E` (`fill_derive::derive_type_test`,
//! `sort_domain_derive`). The typer builds the dictionary as any other — a column's and a citation's
//! from the table (`typing::sort_domain_route`), a written `SortDomain[T = X]` bracket's and a
//! call's `requires` by the provider search — `Marker`'s provider with `Int64`'s `TypeValue`
//! inside. At run time `check` and `fill` rebuild `Marker[T = Int64]` from it, as
//! `TypeValue.type_value` rebuilds a type, and test a bound value against it; an unbound one waits
//! (`resolve`'s `lower_apply_domain`). A field at such a type is filled through its type, as every
//! field at a type with no parameter of its sort's is.
//!
//! BACK-OUTS, measured at these rows (2026-12-11; one build, a switch per part, removed after;
//! `docs/design/077-s3b-check-member.md`, "S3b.6b — the whole-type test, back-outs", has both
//! runs). Each row names the switches that fail it, and those it passes by design: [Q] no marker or
//! `Function` queued for a domain, as before; [V] the dictionary not read at run time; [N] a type
//! handed where the dictionary goes read as a sort's; [S] a column's and a citation's dictionary
//! built on `SortDomain` conditions; [F] a field at a whole-type test not filled through its type;
//! [B] a column's fillability not asked of the dictionary's builder; [M] a spec with rule members
//! taken for a marker; [P] the test's parameters taken as a derived domain's, which leave a
//! higher-kinded one out; [R] a marker's parameters recorded for the loader's expansion of a
//! written type; [U] `Function` declined for its `apply`; [T] the provision conditioned on
//! `SortDomain`; [L] a later operation on a marker not refused; [K] a whole-type test's dictionary
//! read with a sort's layout; [X] a type constructor not declined. [B] and [R] fail no row here:
//! each fails `wi_8dxvk`'s column at the bare `Marker`. [M] fails every row, since nothing loads.
//! Each row loads [`BASE`] and its own part, so a switch that refuses a part fails the rows that
//! load it, and no other. [`a_sort_with_two_parameters_tests_each_in_its_order`] was added after
//! the gate, when the spec text came to say "one or more type parameters"; it names its own
//! measured controls.

use crate::common::{load_kb_with, shown_rows};
use anthill_core::kb::KnowledgeBase;

/// Markers, the values of four sorts that require one at four types, and function values: the
/// references of four operations, `boom` raising `Error` and `boomS` `Error[T = String]`. Each row
/// loads this base with its own part ([`program`]), so a back-out that refuses one part fails the
/// row that loads it, and no other.
const BASE: &str = r#"
namespace s3b6b
  import anthill.prelude.{List, Int64, String, Bool, Error, Function}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{SortDomain, Term, TypeValue}

  sort Marker
    sort T = ?
  end
  sort Tag
    entity tag(n: Int64)
    requires Marker[T = Int64]
  end
  sort STag
    entity stag(s: String)
    requires Marker[T = String]
  end
  sort LTag
    entity ltag(n: Int64)
    requires Marker[T = List[T = Int64]]
  end
  sort SLTag
    entity sltag(n: Int64)
    requires Marker[T = List[T = String]]
  end
  fact markers("tag", tag(n: 1))
  fact markers("stag", stag(s: "a"))
  fact markers("ltag", ltag(n: 2))
  fact markers("sltag", sltag(n: 3))

  operation inc(x: Int64) -> Int64 = x + 1
  operation shout(x: String) -> String = x
  operation boom(x: Int64) -> Int64 effects {Error} = x
  operation boomS(x: Int64) -> Int64 effects {Error[T = String]} = x
  fact named("inc", inc)
  fact named("shout", shout)
  fact named("boom", boom)
  fact named("boomS", boomS)
PART
end
"#;

/// [`BASE`] with `part` inside its namespace.
fn program(part: &str) -> String {
    BASE.replace("PART\n", part)
}

/// Fields at a marker and at function types.
const FIELDS: &str = r#"
  sort Holder
    entity holder(m: Marker[T = Int64])
  end
  rule held(?h: Holder) :- true
  rule passMH(?t) :- markers(?t, ?m), held(holder(m: ?m))
  sort Handler
    entity handler(f: (Int64) -> Int64)
  end
  rule handled(?h: Handler) :- true
  rule passFH(?t) :- named(?t, ?f), handled(handler(f: ?f))
  sort SHandler
    entity shandler(f: (Int64) -> Int64 @ {Error[T = String]})
  end
  rule shandled(?h: SHandler) :- true
  rule passSH(?t) :- named(?t, ?f), shandled(shandler(f: ?f))
"#;

/// The written test.
const CHECKS: &str = r#"
  rule checkM(?t) :- markers(?t, ?m), SortDomain[T = Marker[T = Int64]].check(?m)
  rule checkLM(?t) :- markers(?t, ?m), SortDomain[T = Marker[T = List[T = Int64]]].check(?m)
  rule checkF(?t) :- named(?t, ?f), SortDomain[T = (Int64) -> Int64].check(?f)
  rule checkFS(?t) :- named(?t, ?f), SortDomain[T = (Int64) -> Int64 @ {Error[T = String]}].check(?f)
  rule checkFn(?t) :- named(?t, ?f), SortDomain[T = Function[A = Int64, B = Int64]].check(?f)
"#;

/// A call's requirement of the domain.
const DRIVER: &str = r#"
  sort Driver
    operation countAt[X]() -> Int64 requires SortDomain[T = X] = 1
    operation atMarker() -> Int64 = countAt[X = Marker[T = Int64]]()
    operation atListMarker() -> Int64 = countAt[X = Marker[T = List[T = Int64]]]()
    operation atArrow() -> Int64 = countAt[X = (Int64) -> Int64]()
    operation atRow() -> Int64 = countAt[X = (Int64) -> Int64 @ {Error[T = String]}]()
    operation atTupleArrow() -> Int64 = countAt[X = (Int64, (Int64) -> Int64)]()
  end
"#;

/// Columns; the last at a marker over a type with no `TypeValue`, which builds no dictionary.
const COLUMNS: &str = r#"
  rule anyMarked(?m: Marker[T = Int64]) :- true
  rule passM(?t) :- markers(?t, ?m), anyMarked(?m)
  rule anyListMarked(?m: Marker[T = List[T = Int64]]) :- true
  rule passLM(?t) :- markers(?t, ?m), anyListMarked(?m)
  rule marks(?l: List[T = Marker[T = Int64]]) :- true
  rule passML(?t) :- markers(?t, ?m), marks([?m])
  rule fnL(?l: List[T = (Int64) -> Int64]) :- true
  rule passFL(?t) :- named(?t, ?f), fnL([?f])
  rule fnLS(?l: List[T = (Int64) -> Int64 @ {Error[T = String]}]) :- true
  rule passFLS(?t) :- named(?t, ?f), fnLS([?f])
  rule fnD(?f: Function[A = Int64, B = Int64]) :- true
  rule passFD(?t) :- named(?t, ?f), fnD(?f)
  sort TTag
    entity ttag(n: Int64)
    requires Marker[T = Term]
  end
  fact tmarkers("ttag", ttag(n: 3))
  rule anyTermMarked(?m: Marker[T = Term]) :- true
  rule passTM(?t) :- tmarkers(?t, ?m), anyTermMarked(?m)
"#;

/// A field at a marker over the sort's own parameter.
const BOX: &str = r#"
  sort Box
    sort T = ?
    entity box(m: Marker[T = T])
  end
  rule anyBox(?b: Box[T = Int64]) :- true
  rule passB(?t) :- markers(?t, ?m), anyBox(box(m: ?m))
"#;

/// A rule written once for every type, cited at a marker.
const WRAP: &str = r#"
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- true
  end
  rule passW(?t) :- markers(?t, ?m), Wrap[T = Marker[T = Int64]].el(?m)
  rule passLW(?t) :- markers(?t, ?m), Wrap[T = Marker[T = List[T = Int64]]].el(?m)
  sort TTag
    entity ttag(n: Int64)
    requires Marker[T = Term]
  end
  fact tmarkers("ttag", ttag(n: 3))
  fact tmarkers("tag", tag(n: 4))
  rule passTW(?t) :- tmarkers(?t, ?m), Wrap[T = Marker[T = Term]].el(?m)
"#;

/// `(answer, definite)` for each answer of the unary relation `s3b6b.<name>`.
fn answers(kb: &mut KnowledgeBase, name: &str) -> Vec<(String, bool)> {
    shown_rows(kb, &format!("s3b6b.{name}"))
}

/// `(answer, true)` rows: every answer definite.
fn definite(rows: &[&str]) -> Vec<(String, bool)> {
    rows.iter().map(|a| (format!("\"{a}\""), true)).collect()
}

/// A FIELD AT A MARKER OR A FUNCTION TYPE IS CHECKED AT THE WHOLE TYPE. `Holder`'s field is at
/// `Marker[T = Int64]`, and `holder(m: stag(s: "a"))` is no `Holder`; `Handler`'s at `(Int64) ->
/// Int64`, which `shout` (a `(String) -> String`) and `boom` (which raises `Error`) are not. A row
/// at `Error[T = String]` passes `boom` and `boomS` beside `inc`, as the type test reads `boom`'s
/// row at an instance of `Error` (step 6a). Before, neither sort had a domain ("field `m` … has a
/// type with no `SortDomain`"), so a column at one tested its outer sort alone: `passMH` answered
/// every marker, `passFH` every function value.
///
/// FAILS under [Q] (`passMH` answers all four markers, as before), [U] and [F] (`passFH` answers
/// all four function values: `Handler` has no domain), and [N] (the field's type, handed where the
/// dictionary goes, read as a sort's: each marker answered, conditionally).
#[test]
fn a_field_at_a_marker_or_a_function_type_is_checked_at_the_whole_type() {
    let mut kb = load_kb_with(&program(FIELDS));
    assert_eq!(answers(&mut kb, "passMH"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "passFH"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "passSH"), definite(&["inc", "boom", "boomS"]));
}

/// THE WRITTEN TEST RUNS AT A MARKER AND AT A FUNCTION TYPE. `SortDomain[T = Marker[T =
/// Int64]].check(?m)` passes `tag` alone, and at `Marker[T = List[T = Int64]]` `ltag` alone; at an
/// arrow, `inc` alone, and at an arrow raising `Error[T = String]` the three that are one. At
/// `Function[A = Int64, B = Int64]` the row is its default, `{}`: `inc` alone. Each was refused at
/// load before: no provider answered `SortDomain` there.
///
/// FAILS under [Q] and [U] (refused at load: no provider answers `SortDomain` there), [T] (refused
/// at load: none answers it at the row `{Error[T = String]}`), and [V] and [K] (the dictionary not
/// read, or read with a sort's layout).
#[test]
fn the_written_test_runs_at_a_marker_and_at_a_function_type() {
    let mut kb = load_kb_with(&program(CHECKS));
    assert_eq!(answers(&mut kb, "checkM"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "checkLM"), definite(&["ltag"]));
    assert_eq!(answers(&mut kb, "checkF"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "checkFS"), definite(&["inc", "boom", "boomS"]));
    assert_eq!(answers(&mut kb, "checkFn"), definite(&["inc"]));
}

/// A CALL'S REQUIREMENT OF THE DOMAIN IS SUPPLIED at a marker and at a function type, a row with
/// an effect in it too, and at a tuple holding an arrow: `countAt[X = Marker[T = Int64]]()` loads
/// and runs. Refused at load before.
///
/// FAILS under [Q] and [U] (refused at load), and [T] (`atRow` refused: no `SortDomain` at its
/// row).
#[test]
fn a_calls_requirement_of_the_domain_is_supplied() {
    for op in ["atMarker", "atListMarker", "atArrow", "atRow", "atTupleArrow"] {
        assert_eq!(crate::common::run_int64(&program(DRIVER), &format!("s3b6b.Driver.{op}")), Ok(1), "{op}");
    }
}

/// A COLUMN AT A MARKER OR A FUNCTION TYPE KEEPS ITS ANSWERS, now through the dictionary. Its
/// conformance guard tested the whole type already, so each answer is the one it was: `tag`,
/// `ltag`, `tag` through a list; `inc`, and the three raising `Error[T = String]`; `inc` at
/// `Function[A = Int64, B = Int64]`, whose row is `{}`. A marker over `Term`, which has no
/// `TypeValue`, has no dictionary, and its guard answers `ttag`.
///
/// FAILS under [V] (the dictionary reaches the clause path, which has no clause: no answer), and
/// [S] and [K] (`passLM`'s dictionary read wrongly: each marker answered, conditionally). PASSES
/// under [Q], [U] and [T] BY DESIGN: with no dictionary, the guard gives the same answers.
#[test]
fn a_column_at_a_marker_or_a_function_type_keeps_its_answers() {
    let mut kb = load_kb_with(&program(COLUMNS));
    assert_eq!(answers(&mut kb, "passM"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "passLM"), definite(&["ltag"]));
    assert_eq!(answers(&mut kb, "passML"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "passFL"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "passFLS"), definite(&["inc", "boom", "boomS"]));
    assert_eq!(answers(&mut kb, "passFD"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "passTM"), definite(&["ttag"]));
}

/// A FIELD AT A MARKER OVER ITS SORT'S OWN PARAMETER (`Box`'s `box(m: Marker[T = T])`) gives the
/// sort no domain: the test reads `T` as a type, and `Box`'s dictionary holds its parameters'
/// domains. Its column keeps the guard, which reads `T` off the field and answers `tag`. The
/// decline says why.
///
/// FAILS under [Q] (`Box` declined for another reason: its field's type has no domain), and [F]
/// (`Box` given a domain: each marker answered, conditionally).
#[test]
fn a_field_at_a_marker_over_its_sorts_parameter_keeps_the_guard() {
    let mut kb = load_kb_with(&program(BOX));
    assert_eq!(answers(&mut kb, "passB"), definite(&["tag"]));
    let box_sort = kb.try_resolve_symbol("s3b6b.Box").expect("`Box` is declared");
    let why = kb.sort_domain_decline_reason(box_sort).expect("`Box` has no domain").to_string();
    assert!(
        why.contains("names `s3b6b.Box`'s type parameter `T` inside a type whose domain tests the whole type"),
        "{why}"
    );
}

/// A RULE WRITTEN ONCE FOR EVERY TYPE CHECKS A MARKER THROUGH ITS CALLER'S DICTIONARY. `Wrap`'s
/// `el(?x: T)` is cited at `Marker[T = Int64]`: the citation hands it `Marker`'s dictionary, which
/// holds `Int64`'s `TypeValue`, and `el` refuses `stag`. Before, the citation handed the type
/// itself (077 S3.3), which `el` tested at itself.
///
/// FAILS under [V] (no answer), [S] and [K] (`passLW` answers more than `ltag`, conditionally),
/// and [N] (`passTW`'s type, handed itself, read as a sort's: `ttag` and `tag`, conditionally).
/// PASSES under [Q] BY DESIGN: the citation hands the type itself, which `el` tests at itself.
#[test]
fn a_rule_for_every_type_checks_a_marker_through_its_callers_dictionary() {
    let mut kb = load_kb_with(&program(WRAP));
    assert_eq!(answers(&mut kb, "passW"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "passLW"), definite(&["ltag"]));
    // At a marker over `Term`, which has no `TypeValue`, no dictionary is built: the citation hands
    // the type itself, and `el` tests the value at it.
    assert_eq!(answers(&mut kb, "passTW"), definite(&["ttag"]));
}

/// A MARKER GIVEN AN OPERATION IN A LATER LOAD IS REFUSED, as a sort whose domain is the
/// outer-type test is (`fill_derive::refuse_outer_type_tests_given_an_operation`): the test was
/// derived where its chain declared no operation, and with one its values are no longer only those
/// of the sorts that require it. `Function` declares `apply` in its own load, and keeps its test.
///
/// FAILS under [L] and [Q] (the later load loads: under [Q], `Marker` has no test to keep).
#[test]
fn a_marker_given_an_operation_in_a_later_load_is_refused() {
    let mut kb = load_kb_with(&program(""));
    let later = "namespace s3b6b.Marker\n  import anthill.prelude.{Int64}\n  operation tick() -> Int64 = 1\nend\n";
    let errs = crate::common::rendered_load_errors(
        crate::common::load_in_a_later_call(&mut kb, later, Default::default())
            .expect_err("the later load gives `Marker` an operation"),
    );
    crate::common::assert_refused_naming(
        &errs,
        &["`s3b6b.Marker`'s domain is the whole-type test, derived when its chain declared no operation"],
        "a later operation",
    );
}

/// A SPEC WITH RULE MEMBERS IS NO MARKER: its members run through its provider's dictionary, so a
/// value typed at it is its provider. `Pickish` declares `rule pick(?x)` and no operation, and
/// has no domain; a call's requirement of one is refused, as at a spec with operations. So is
/// `SortDomain` itself, whose `fill` and `check` are rule members.
///
/// FAILS under [M] (`Pickish` and `SortDomain` take the whole-type test, and `SortDomain`'s
/// dictionary layout is refused at every load).
#[test]
fn a_spec_with_rule_members_is_no_marker() {
    let src = program(
        "  sort Pickish\n    sort T = ?\n    rule pick(?x)\n  end\n  sort Driver\n    \
         operation countAt[X]() -> Int64 requires SortDomain[T = X] = 1\n    \
         operation atPickish() -> Int64 = countAt[X = Pickish[T = Int64]]()\n  end\n",
    );
    let errs = crate::common::load_errors_of(&src);
    crate::common::assert_refused_naming(
        &errs,
        &["requirement `anthill.reflect.SortDomain[T = s3b6b.Pickish[T = anthill.prelude.Int64]]` cannot be supplied"],
        "a spec with rule members",
    );
}

/// A SPEC WITH RULE MEMBERS AND NO TYPE PARAMETER KEEPS ITS OUTER-TYPE TEST, as before step 6b:
/// the step declines the whole-type test to a spec with rule members, and leaves the outer-type
/// test alone. `Pickable` holds `ptag(n: 1)`, whose sort requires it, and not `tag(n: 2)`: a field
/// at it is checked, and so is the written test. The control of the row above.
///
/// FAILS with the rule-member decline applied to every sort with no constructors (MEASURED, the
/// review's finding): `passPH` answers `tag` too, `PH` having no domain, and `checkP` is refused
/// at load ("no provider answers `SortDomain[T = Pickable]`").
#[test]
fn a_spec_with_rule_members_and_no_type_parameter_keeps_its_test() {
    let mut kb = load_kb_with(&program(
        r#"
  sort Pickable
    rule pick(?x)
  end
  sort PTag
    entity ptag(n: Int64)
    requires Pickable
  end
  fact picks("ptag", ptag(n: 1))
  fact picks("tag", tag(n: 2))
  sort PH
    entity ph(p: Pickable)
  end
  rule isPH(?h: PH) :- true
  rule passPH(?t) :- picks(?t, ?x), isPH(ph(p: ?x))
  rule checkP(?t) :- picks(?t, ?x), SortDomain[T = Pickable].check(?x)
"#,
    ));
    assert_eq!(answers(&mut kb, "passPH"), definite(&["ptag"]));
    assert_eq!(answers(&mut kb, "checkP"), definite(&["ptag"]));
}

/// A GENERIC OPERATION'S EVIDENCE BUILDS A MARKER'S DICTIONARY. `fwd[Y]` holds `TypeValue[T = Y]`
/// and calls `countAt[X = Marker[T = Y]]`, whose `SortDomain` dictionary is built from it, and
/// `Wrap[T = X].el` checks each marker through that dictionary when it runs: at `Y = Int64`
/// `tag` alone, at `Y = List[T = String]` `sltag` alone, where `el` itself answers all four.
///
/// Added after the back-outs, from the review: FAILS with the dictionary not read at run time
/// ([V], MEASURED by hand: `viaInt` answers 0). Before step 6b no provider answered `SortDomain`
/// at the marker, and the program was refused at load.
#[test]
fn a_generic_operations_evidence_builds_a_markers_dictionary() {
    let src = program(
        r#"
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- markers(?, ?x)
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] = Wrap[T = X].el.takeN(9).length()
    operation fwd[Y]() -> Int64 effects {Error} requires TypeValue[T = Y] = countAt[X = Marker[T = Y]]()
    operation viaInt() -> Int64 effects {Error} = fwd[Y = Int64]()
    operation viaListStr() -> Int64 effects {Error} = fwd[Y = List[T = String]]()
  end
"#,
    );
    for op in ["viaInt", "viaListStr"] {
        assert_eq!(crate::common::run_int64(&src, &format!("s3b6b.Driver.{op}")), Ok(1), "{op}");
    }
}

/// A TYPE CONSTRUCTOR IS NO MARKER. `Concat[A = (x: Int64), B = (y: Int64)]` is `(x: Int64, y:
/// Int64)`, and the whole-type test, which reads no reduction, refused `(x: 1, y: 2)` there
/// (MEASURED). So `Concat` and the five others of its family (`Without`, `FieldOf`, `Project`,
/// `Rename`, `Membership`) take no test, and the written test at one is refused at load, as before
/// step 6b; the decline says why.
///
/// FAILS under [X] (the program loads, and `check` answers nothing), and [Q] (`Concat` is not
/// asked, so no reason is recorded).
#[test]
fn a_type_constructor_is_no_marker() {
    let src = program(
        "  import anthill.prelude.{Concat}\n  fact recs((x: 1, y: 2))\n  \
         rule checkC(?r) :- recs(?r), SortDomain[T = Concat[A = (x: Int64), B = (y: Int64)]].check(?r)\n",
    );
    let errs = crate::common::load_errors_of(&src);
    crate::common::assert_refused_naming(
        &errs,
        &["no provider answers `anthill.reflect.SortDomain[T = anthill.prelude.Concat[A = (x: Int64), B = (y: Int64)]]`"],
        "a type constructor",
    );
    let kb = load_kb_with(&program(""));
    let concat = kb.try_resolve_symbol("anthill.prelude.Concat").expect("`Concat` is the prelude's");
    let why = kb.sort_domain_decline_reason(concat).expect("`Concat` has no domain").to_string();
    assert!(why.contains("it is a type constructor"), "{why}");
}

/// A MARKER A VALUE'S SORT PROVIDES IS TESTED AS ONE IT REQUIRES. With `Int64 provides Marker[T =
/// Int64]`, `1` is a `Marker[T = Int64]` (WI-20261113-2KSAA, `wi_8dxvk`'s column at the bare
/// `Marker`), and the whole-type test agrees: a column there and the written test pass it, and a
/// column at `Marker[T = Bool]` does not, nor `true` at either.
///
/// FAILS under [Q] (the written test refused at load), [V] (no answer), and [T] (`viaMI` answers
/// `1` and `true`, conditionally). PASSES under [S] and [K] BY DESIGN: `Int64`'s `SortDomain` and
/// `TypeValue` dictionaries are laid out alike.
#[test]
fn a_marker_a_values_sort_provides_is_tested_as_one_it_requires() {
    let src = format!(
        "{}namespace anthill.prelude.Int64\n  import s3b6b.Marker\n  provides Marker[T = Int64]\nend\n",
        program(
            r#"
  fact src(1)
  fact src(true)
  rule viaMI(?x: Marker[T = Int64]) :- src(?x)
  rule viaMB(?x: Marker[T = Bool]) :- src(?x)
  rule chkMI(?x) :- src(?x), SortDomain[T = Marker[T = Int64]].check(?x)
"#
        )
    );
    let mut kb = load_kb_with(&src);
    let one = vec![("1".to_string(), true)];
    assert_eq!(answers(&mut kb, "viaMI"), one);
    assert_eq!(answers(&mut kb, "chkMI"), one);
    assert_eq!(answers(&mut kb, "viaMB"), vec![]);
}

/// A MARKER OVER A HIGHER-KINDED PARAMETER TESTS IT TOO. `sort HK[F[T]]` takes a type constructor
/// at `F`, and the test reads it as the type it is: `SortDomain[T = HK[F = Option]].check(?x)`
/// passes `otag`, whose sort requires `HK[F = Option]`, and not `ltag`, whose sort requires `HK[F
/// = List]`. A derived domain's parameters leave such a parameter out (its fields cannot be at
/// one), so the test's are collected on their own (`load`'s `type_test_params`).
///
/// FAILS under [P] (`F` left out: `ltag2` passes too), [Q] (refused at load), [T] (refused at load:
/// no `SortDomain` at `Option`'s `T`), [V] (no answer) and [K] (both answered, conditionally).
#[test]
fn a_marker_over_a_higher_kinded_parameter_tests_it_too() {
    let mut kb = load_kb_with(&program(
        r#"
  import anthill.prelude.{Option}
  sort HK[F[T]]
  end
  sort OptTag
    entity otag(n: Int64)
    requires HK[F = Option]
  end
  sort ListTag
    entity ltag2(n: Int64)
    requires HK[F = List]
  end
  fact hs(otag(n: 1))
  fact hs(ltag2(n: 2))
  rule chkO(?x) :- hs(?x), SortDomain[T = HK[F = Option]].check(?x)
"#,
    ));
    assert_eq!(answers(&mut kb, "chkO"), vec![("otag(n: 1)".to_string(), true)]);
}

/// A SORT WITH TWO PARAMETERS TESTS EACH, IN ITS ORDER. `Pair2[A = Int64, B = String]` and
/// `Pair2[A = String, B = Int64]` are two types with one name: `intStr(n: 1)`'s sort requires the
/// first and `strInt(n: 2)`'s the second, so only the order of the dictionary's two parameters
/// tells them apart. A column at the first, a field at it and the written test each pass `intStr`
/// alone. The rows above reach more than one parameter only through `Function` and a
/// higher-kinded `F`; this is the plain case a program declares (kernel-language §5.3: "one or
/// more type parameters").
///
/// Controls, MEASURED 2026-12-12 through the CLI over the same program, its entities named `is`
/// and `si` (`rustland/target/s3b6/probes/d/d7`, `d9`):
/// - Before step 6b, the 6a build (`3ffbf72dc`): the field answered both, and the written test
///   was refused at load ("no provider answers"); the row FAILS so. The column answered the first
///   alone BY DESIGN: its conformance guard read the whole type already.
/// - With the dictionary's parameters read in reverse order (`read_whole_type_test_dictionary`
///   reading the last condition's sub for the first; by hand, reverted): the column and the
///   written test answered `strInt` alone, and the row FAILS at its first assertion, as do
///   `checkFS` and `passFLS` above, where `Function`'s `A` and `E` trade places. The field
///   answered `intStr` BY DESIGN: a field is tested through its type, not the dictionary.
#[test]
fn a_sort_with_two_parameters_tests_each_in_its_order() {
    let mut kb = load_kb_with(&program(
        r#"
  sort Pair2
    sort A = ?
    sort B = ?
  end
  sort IntStr
    entity intStr(n: Int64)
    requires Pair2[A = Int64, B = String]
  end
  sort StrInt
    entity strInt(n: Int64)
    requires Pair2[A = String, B = Int64]
  end
  fact pairs("intStr", intStr(n: 1))
  fact pairs("strInt", strInt(n: 2))
  rule anyPair(?x: Pair2[A = Int64, B = String]) :- true
  rule passP2(?t) :- pairs(?t, ?x), anyPair(?x)
  sort Holder2
    entity holder2(m: Pair2[A = Int64, B = String])
  end
  rule held2(?h: Holder2) :- true
  rule passH2(?t) :- pairs(?t, ?x), held2(holder2(m: ?x))
  rule checkP2(?t) :- pairs(?t, ?x), SortDomain[T = Pair2[A = Int64, B = String]].check(?x)
"#,
    ));
    assert_eq!(answers(&mut kb, "passP2"), definite(&["intStr"]));
    assert_eq!(answers(&mut kb, "passH2"), definite(&["intStr"]));
    assert_eq!(answers(&mut kb, "checkP2"), definite(&["intStr"]));
}
