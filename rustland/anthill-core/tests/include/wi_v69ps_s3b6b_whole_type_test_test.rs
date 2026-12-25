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
//! load it, and no other.
//!
//! Since 077 S3b step 6b++ every provider here is built from `SortDomain` at its parameters, with
//! no `TypeValue`, and the test reads the type off it (`wi_v69ps_s3b6pp_provider_chains_test`).
//! Under that step's [P] (the provider's sort read alone) the function rows fail where a type
//! argument tells two types apart: `a_column_at_a_function_type_keeps_its_answers`,
//! `the_written_test_runs_at_a_function_type` and
//! `a_generic_operations_evidence_builds_a_function_types_dictionary`; under its [E] (no effect
//! provider) the rows at a
//! row with an effect: `a_calls_requirement_of_the_domain_is_supplied`,
//! `a_field_at_a_function_type_is_checked_at_the_whole_type` and
//! `the_written_test_runs_at_a_function_type`.
//!
//! A MARKER IS CHECKED ONLY AT LOAD since 077 S3b step 6b++ (decided with the user
//! 2026-12-14: "No, typer only", "Refuse at load"). Its provider has no condition, and its `check`
//! and `fill` hold of any value: nothing at run time reads a value's sort. The typer refuses at
//! load a value at a marker whose sort neither requires nor provides it there (`stag(s: "a")` at
//! `Marker[T = Int64]`), and one whose type it does not know there: `markers`' second column holds
//! four sorts, so a value read from it is of some type. The way out is a test at a type with no
//! marker in it first (`rule tagOf(?t, ?m: Tag) :- markers(?t, ?m)`). Each marker row below holds
//! the program it held and asserts what the typer says of it; `Function` keeps the whole-type test,
//! and its rows keep their assertions. The marker rows' back-outs are that rule's (MEASURED
//! 2026-12-15, `docs/design/077-s3b-check-member.md`, "S3b.6b++ — the rows rewritten"): [TO] the
//! derivation and the run time put back as 6b++ built them before the rule, the typer's part with
//! them; [TT] the typer's part alone off; [TF] the judge of a value of some type off; [TP] a
//! provision not read at a sort checked only at load. [TF] fails no row here: each value of some
//! type here meets the marker at the column that reads it, which the typer's part refuses with no
//! judge; a flow to one is `wi_v69ps_s3b6pp_typer_only_test`'s.
//!
//! A SORT WITH A RULE IS A SPEC, whatever its parameters (077 S3b.6b++, decided with the user
//! 2026-12-15: "Yes, count rules"): a rule is an operation, one that returns a `Relation`. [RU]
//! backs that out (a rule not counted, `typing::chain_declares_a_rule`), and fails the two rows of
//! a sort with a rule; [BR] counts a provision block's rule as the sort's own, and fails
//! `wi_v69ps_s3b3_trust_widened_test`'s two rows at `Shape`'s written domain, none here.

use crate::common::{assert_refused_naming, load_errors_of, load_kb_with, shown_rows};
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
  rule tagOf(?t, ?m: Tag) :- markers(?t, ?m)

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

/// Fields at function types.
const FIELDS: &str = r#"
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

/// A field at a marker.
const HOLDER: &str = r#"
  sort Holder
    entity holder(m: Marker[T = Int64])
  end
  rule held(?h: Holder) :- true
"#;

/// The written test at function types.
const CHECKS: &str = r#"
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

/// Columns at function types.
const COLUMNS: &str = r#"
  rule fnL(?l: List[T = (Int64) -> Int64]) :- true
  rule passFL(?t) :- named(?t, ?f), fnL([?f])
  rule fnLS(?l: List[T = (Int64) -> Int64 @ {Error[T = String]}]) :- true
  rule passFLS(?t) :- named(?t, ?f), fnLS([?f])
  rule fnD(?f: Function[A = Int64, B = Int64]) :- true
  rule passFD(?t) :- named(?t, ?f), fnD(?f)
"#;

/// Columns at markers; the last at a marker over `Term`.
const MARKER_COLUMNS: &str = r#"
  rule anyMarked(?m: Marker[T = Int64]) :- true
  rule anyListMarked(?m: Marker[T = List[T = Int64]]) :- true
  rule marks(?l: List[T = Marker[T = Int64]]) :- true
  sort TTag
    entity ttag(n: Int64)
    requires Marker[T = Term]
  end
  fact tmarkers("ttag", ttag(n: 3))
  rule anyTermMarked(?m: Marker[T = Term]) :- true
"#;

/// A field at a marker over the sort's own parameter.
const BOX: &str = r#"
  sort Box
    sort T = ?
    entity box(m: Marker[T = T])
  end
  rule anyBox(?b: Box[T = Int64]) :- true
"#;

/// A rule written once for every type.
const WRAP: &str = r#"
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- true
  end
"#;

/// `(answer, definite)` for each answer of the unary relation `s3b6b.<name>`.
fn answers(kb: &mut KnowledgeBase, name: &str) -> Vec<(String, bool)> {
    shown_rows(kb, &format!("s3b6b.{name}"))
}

/// `(answer, true)` rows: every answer definite.
fn definite(rows: &[&str]) -> Vec<(String, bool)> {
    rows.iter().map(|a| (format!("\"{a}\""), true)).collect()
}

/// The one answer `1`, definite: a nullary check that holds, written `r(?n) :- …, ?n <=> 1`.
fn holds() -> Vec<(String, bool)> {
    vec![("1".to_string(), true)]
}

/// [`BASE`] with `part` is refused at load, naming each of `words`.
fn refused(part: &str, words: &[&str], label: &str) {
    assert_refused_naming(&load_errors_of(&program(part)), words, label);
}

/// The words of the typer's refusal of a value of some type at `ty`, a type checked only at load.
fn of_some_type(ty: &str) -> [String; 2] {
    [
        format!("expected {ty}, got a value of some type"),
        format!("`{ty}` is checked only at load: when the program runs, no test reads a value there"),
    ]
}

/// A FIELD AT A FUNCTION TYPE IS CHECKED AT THE WHOLE TYPE. `Handler`'s field is at `(Int64) ->
/// Int64`, which `shout` (a `(String) -> String`) and `boom` (which raises `Error`) are not. A row
/// at `Error[T = String]` passes `boom` and `boomS` beside `inc`, as the type test reads `boom`'s
/// row at an instance of `Error` (step 6a). Before, `Handler` had no domain ("field `f` … has a
/// type with no `SortDomain`"), so a column at one tested its outer sort alone: `passFH` answered
/// every function value. The row held a field at a marker too until 077 S3b.6b++, which moved it
/// to [`a_field_at_a_marker_is_checked_by_the_typer_alone`].
///
/// FAILS under [U] and [F] (`passFH` answers all four function values: `Handler` has no domain).
#[test]
fn a_field_at_a_function_type_is_checked_at_the_whole_type() {
    let mut kb = load_kb_with(&program(FIELDS));
    assert_eq!(answers(&mut kb, "passFH"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "passSH"), definite(&["inc", "boom", "boomS"]));
}

/// A FIELD AT A MARKER IS CHECKED ONLY AT LOAD (077 S3b.6b++). `holder(m: tag(n: 1))` is a
/// `Holder`, and `holder(m: stag(s: "a"))` is refused at load: `STag` requires `Marker[T =
/// String]`. A value read from `markers`, which holds four sorts, is refused at load where it
/// enters the field, and one a column at `Tag` reads first answers. At 6b the run-time test
/// answered `passMH` with `tag` alone, and refuted the `stag` holder when it ran.
///
/// FAILS under [TT] and [TO] (the first refused program, of some type, loads).
#[test]
fn a_field_at_a_marker_is_checked_by_the_typer_alone() {
    let mut kb = load_kb_with(&program(&format!(
        "{HOLDER}  rule heldTag(?n) :- held(holder(m: tag(n: 1))), ?n <=> 1\n  \
         rule passTagH(?t) :- tagOf(?t, ?m), held(holder(m: ?m))\n"
    )));
    assert_eq!(answers(&mut kb, "heldTag"), holds());
    assert_eq!(answers(&mut kb, "passTagH"), definite(&["tag"]));
    refused(
        &format!("{HOLDER}  rule heldSTag(?n) :- held(holder(m: stag(s: \"a\"))), ?n <=> 1\n"),
        &["expected Marker[T = Int64], got STag"],
        "`holder(m: stag(s: \"a\"))`",
    );
    let words = of_some_type("Marker[T = Int64]");
    refused(
        &format!("{HOLDER}  rule passMH(?t) :- markers(?t, ?m), held(holder(m: ?m))\n"),
        &[&words[0], &words[1]],
        "a value of some type",
    );
}

/// THE WRITTEN TEST RUNS AT A FUNCTION TYPE: at an arrow, `inc` alone, and at an arrow raising
/// `Error[T = String]` the three that are one. At `Function[A = Int64, B = Int64]` the row is its
/// default, `{}`: `inc` alone. Each was refused at load before: no provider answered `SortDomain`
/// there. The row held the test at a marker too until 077 S3b.6b++, which moved it to
/// [`the_written_test_at_a_marker_is_the_typers`].
///
/// FAILS under [Q] and [U] (refused at load: no provider answers `SortDomain` there), [T] (refused
/// at load: none answers it at the row `{Error[T = String]}`), and [V] and [K] (the dictionary not
/// read, or read with a sort's layout).
#[test]
fn the_written_test_runs_at_a_function_type() {
    let mut kb = load_kb_with(&program(CHECKS));
    assert_eq!(answers(&mut kb, "checkF"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "checkFS"), definite(&["inc", "boom", "boomS"]));
    assert_eq!(answers(&mut kb, "checkFn"), definite(&["inc"]));
}

/// THE WRITTEN TEST AT A MARKER IS THE TYPER'S (077 S3b.6b++). `SortDomain[T = Marker[T =
/// Int64]].check(tag(n: 1))` holds, and so does `ltag(n: 2)`'s at `Marker[T = List[T = Int64]]`;
/// `stag(s: "a")` at the first and `sltag(n: 3)` at the second are refused at load, as is a value
/// read from `markers`. At 6b the test ran: it passed `tag` alone of `markers`' four values, and
/// `ltag` alone at the list.
///
/// FAILS under [TT] and [TO] (the refused programs load, `stag` at `Marker[T = Int64]` first).
#[test]
fn the_written_test_at_a_marker_is_the_typers() {
    let mut kb = load_kb_with(&program(
        "  rule checkTag(?n) :- SortDomain[T = Marker[T = Int64]].check(tag(n: 1)), ?n <=> 1\n  \
         rule checkLTag(?n) :- SortDomain[T = Marker[T = List[T = Int64]]].check(ltag(n: 2)), ?n <=> 1\n",
    ));
    assert_eq!(answers(&mut kb, "checkTag"), holds());
    assert_eq!(answers(&mut kb, "checkLTag"), holds());
    refused(
        "  rule checkSTag(?n) :- SortDomain[T = Marker[T = Int64]].check(stag(s: \"a\")), ?n <=> 1\n",
        &["expected Marker[T = Int64], got STag"],
        "`stag` at `Marker[T = Int64]`",
    );
    refused(
        "  rule checkSL(?n) :- SortDomain[T = Marker[T = List[T = Int64]]].check(sltag(n: 3)), ?n <=> 1\n",
        &["expected Marker[T = List[T = Int64]], got SLTag"],
        "`sltag` at `Marker[T = List[T = Int64]]`",
    );
    let words = of_some_type("Marker[T = Int64]");
    refused(
        "  rule checkM(?t) :- markers(?t, ?m), SortDomain[T = Marker[T = Int64]].check(?m)\n",
        &[&words[0], &words[1]],
        "a value of some type",
    );
}

/// A CALL'S REQUIREMENT OF THE DOMAIN IS SUPPLIED at a marker and at a function type, a row with
/// an effect in it too, and at a tuple holding an arrow: `countAt[X = Marker[T = Int64]]()` loads
/// and runs. Refused at load before. Since 077 S3b.6b++ the marker's provider is the typer's test
/// alone, and still answers the requirement.
///
/// FAILS under [Q] and [U] (refused at load), and [T] (`atRow` refused: no `SortDomain` at its
/// row).
#[test]
fn a_calls_requirement_of_the_domain_is_supplied() {
    for op in ["atMarker", "atListMarker", "atArrow", "atRow", "atTupleArrow"] {
        assert_eq!(crate::common::run_int64(&program(DRIVER), &format!("s3b6b.Driver.{op}")), Ok(1), "{op}");
    }
}

/// A COLUMN AT A FUNCTION TYPE KEEPS ITS ANSWERS, now through the dictionary. Its conformance
/// guard tested the whole type already, so each answer is the one it was: `inc` through a list, and
/// the three raising `Error[T = String]`; `inc` at `Function[A = Int64, B = Int64]`, whose row is
/// `{}`. The row held columns at markers too until 077 S3b.6b++, which moved them to
/// [`a_column_at_a_marker_runs_nothing_and_holds_what_the_typer_knows`].
///
/// FAILS under [V] (the dictionary reaches the clause path, which has no clause: no answer).
/// PASSES under [Q], [U] and [T] BY DESIGN: with no dictionary, the guard gives the same answers.
#[test]
fn a_column_at_a_function_type_keeps_its_answers() {
    let mut kb = load_kb_with(&program(COLUMNS));
    assert_eq!(answers(&mut kb, "passFL"), definite(&["inc"]));
    assert_eq!(answers(&mut kb, "passFLS"), definite(&["inc", "boom", "boomS"]));
    assert_eq!(answers(&mut kb, "passFD"), definite(&["inc"]));
}

/// A COLUMN AT A MARKER RUNS NOTHING, AND HOLDS WHAT THE TYPER KNOWS (077 S3b.6b++). The column
/// has no goal: asked of an unbound value, `anyMarked` answers once, leaving it unbound. A value a
/// column at `Tag` reads first is a `Marker[T = Int64]` (`tag`), and `tmarkers`' one value is a
/// `TTag`, which requires `Marker[T = Term]` (`ttag`). A value read from `markers` is refused at
/// load at each of the three columns: at `Marker[T = Int64]`, at `Marker[T = List[T = Int64]]` and
/// inside a list of markers. So is `stag(s: "a")` in a list at `List[T = Marker[T = Int64]]`. At
/// 6b the run-time test answered `markers` with `tag`, `ltag` and `tag` there.
///
/// FAILS under [TT] and [TO] (the refused programs load, `passM` over `markers` first).
#[test]
fn a_column_at_a_marker_runs_nothing_and_holds_what_the_typer_knows() {
    let mut kb = load_kb_with(&program(&format!(
        "{MARKER_COLUMNS}  rule passTagM(?t) :- tagOf(?t, ?m), anyMarked(?m)\n  \
         rule passTM(?t) :- tmarkers(?t, ?m), anyTermMarked(?m)\n  \
         rule tagList(?n) :- marks([tag(n: 1), tag(n: 2)]), ?n <=> 1\n"
    )));
    assert_eq!(answers(&mut kb, "anyMarked").len(), 1, "one answer, its value unbound: no goal");
    assert_eq!(answers(&mut kb, "passTagM"), definite(&["tag"]));
    assert_eq!(answers(&mut kb, "passTM"), definite(&["ttag"]));
    assert_eq!(answers(&mut kb, "tagList"), holds());
    refused(
        &format!("{MARKER_COLUMNS}  rule strList(?n) :- marks([stag(s: \"a\")]), ?n <=> 1\n"),
        &["expected Marker[T = Int64], got STag"],
        "`stag` in a list of markers",
    );
    for (rule, ty) in [
        ("rule passM(?t) :- markers(?t, ?m), anyMarked(?m)", "Marker[T = Int64]"),
        ("rule passLM(?t) :- markers(?t, ?m), anyListMarked(?m)", "Marker[T = List[T = Int64]]"),
        ("rule passML(?t) :- markers(?t, ?m), marks([?m])", "Marker[T = Int64]"),
    ] {
        let words = of_some_type(ty);
        refused(&format!("{MARKER_COLUMNS}  {rule}\n"), &[&words[0], &words[1]], rule);
    }
}

/// A FIELD AT A MARKER OVER ITS SORT'S OWN PARAMETER (`Box`'s `box(m: Marker[T = T])`) IS CHECKED
/// BY THE TYPER at the type its position fixes (077 S3b.6b++): at `Box[T = Int64]`, `box(m: tag(n:
/// 1))` is one, and `box(m: stag(s: "a"))` and a value read from `markers` are refused at load.
/// `Box` has a domain, built from `T`'s, through `Marker`'s provider, which since 6b++ tests nothing
/// at run time. In 6b the test read `T` as a type, which `Box`'s dictionary did not hold, and `Box`
/// had none; at 6b++ before the typer-only rule, `Box`'s check answered `markers` with `tag`.
///
/// FAILS under [TT] and [TO] (the first refused program, of some type, loads).
#[test]
fn a_field_at_a_marker_over_its_sorts_parameter_is_checked_by_the_typer() {
    let mut kb = load_kb_with(&program(&format!(
        "{BOX}  rule boxTag(?n) :- anyBox(box(m: tag(n: 1))), ?n <=> 1\n"
    )));
    assert_eq!(answers(&mut kb, "boxTag"), holds());
    let box_sort = kb.try_resolve_symbol("s3b6b.Box").expect("`Box` is declared");
    assert!(
        kb.has_sort_domain(box_sort),
        "`Box` has a domain: {:?}",
        kb.sort_domain_decline_reason(box_sort)
    );
    refused(
        &format!("{BOX}  rule boxSTag(?n) :- anyBox(box(m: stag(s: \"a\"))), ?n <=> 1\n"),
        &["expected Marker[T = Int64], got STag"],
        "`box(m: stag(s: \"a\"))`",
    );
    let words = of_some_type("Marker[T = Int64]");
    refused(
        &format!("{BOX}  rule passB(?t) :- markers(?t, ?m), anyBox(box(m: ?m))\n"),
        &[&words[0], &words[1]],
        "a value of some type",
    );
}

/// A RULE WRITTEN ONCE FOR EVERY TYPE, CITED AT A MARKER, TAKES WHAT THE TYPER KNOWS (077
/// S3b.6b++). `Wrap`'s `el(?x: T)` cited at `Marker[T = Int64]` holds of `tag(n: 1)`, and at
/// `Marker[T = List[T = Int64]]` of `ltag(n: 2)`; `stag(s: "a")` at the first and `sltag(n: 3)` at
/// the second are refused at load, as are a value read from `markers` and one read from
/// `tmarkers`, which holds a `TTag` and a `Tag`, at `Marker[T = Term]`. At 6b the citation handed
/// `el` `Marker`'s dictionary, and `el` refused `stag` when it ran.
///
/// FAILS under [TT] and [TO] (the refused programs load, `stag` at `Marker[T = Int64]` first).
#[test]
fn a_rule_for_every_type_cited_at_a_marker_takes_what_the_typer_knows() {
    let mut kb = load_kb_with(&program(&format!(
        "{WRAP}  rule wTag(?n) :- Wrap[T = Marker[T = Int64]].el(tag(n: 1)), ?n <=> 1\n  \
         rule wLTag(?n) :- Wrap[T = Marker[T = List[T = Int64]]].el(ltag(n: 2)), ?n <=> 1\n"
    )));
    assert_eq!(answers(&mut kb, "wTag"), holds());
    assert_eq!(answers(&mut kb, "wLTag"), holds());
    refused(
        &format!("{WRAP}  rule wSTag(?n) :- Wrap[T = Marker[T = Int64]].el(stag(s: \"a\")), ?n <=> 1\n"),
        &["expected Marker[T = Int64], got STag"],
        "`stag` at `Marker[T = Int64]`",
    );
    refused(
        &format!("{WRAP}  rule wSL(?n) :- Wrap[T = Marker[T = List[T = Int64]]].el(sltag(n: 3)), ?n <=> 1\n"),
        &["expected Marker[T = List[T = Int64]], got SLTag"],
        "`sltag` at `Marker[T = List[T = Int64]]`",
    );
    let words = of_some_type("Marker[T = Int64]");
    refused(
        &format!("{WRAP}  rule passW(?t) :- markers(?t, ?m), Wrap[T = Marker[T = Int64]].el(?m)\n"),
        &[&words[0], &words[1]],
        "a value of some type",
    );
    let words = of_some_type("Marker[T = Term]");
    refused(
        &format!(
            "{WRAP}  sort TTag\n    entity ttag(n: Int64)\n    requires Marker[T = Term]\n  end\n  \
             fact tmarkers(\"ttag\", ttag(n: 3))\n  fact tmarkers(\"tag\", tag(n: 4))\n  \
             rule passTW(?t) :- tmarkers(?t, ?m), Wrap[T = Marker[T = Term]].el(?m)\n"
        ),
        &[&words[0], &words[1]],
        "a value of some type at a marker over `Term`",
    );
}

/// A MARKER GIVEN AN OPERATION IN A LATER LOAD IS REFUSED, as a sort with no constructors is
/// (`fill_derive::refuse_no_constructor_domains_given_an_operation`): the test was derived where its
/// chain declared no operation, and with one its values are no longer only those of the sorts that
/// require it. `Function` declares `apply` in its own load, and keeps its test. Since 077 S3b.6b++
/// the marker is checked only at load, and the refusal says so.
///
/// FAILS under [L] and [Q] (the later load loads: under [Q], `Marker` has no test to keep). FAILS
/// under 6b++'s [TO], where the refusal names the whole-type test.
#[test]
fn a_marker_given_an_operation_in_a_later_load_is_refused() {
    let mut kb = load_kb_with(&program(""));
    let later = "namespace s3b6b.Marker\n  import anthill.prelude.{Int64}\n  operation tick() -> Int64 = 1\nend\n";
    let errs = crate::common::rendered_load_errors(
        crate::common::load_in_a_later_call(&mut kb, later, Default::default())
            .expect_err("the later load gives `Marker` an operation"),
    );
    assert_refused_naming(
        &errs,
        &["`s3b6b.Marker`'s domain is the check made only at load, derived when its chain declared no operation"],
        "a later operation",
    );
}

/// A SPEC WITH RULE MEMBERS IS NO MARKER: its members run through its provider's dictionary, so a
/// value typed at it is its provider. `Pickish` declares `rule pick(?x)` and no operation, and
/// has no domain; a call's requirement of one is refused, as at a spec with operations. So is
/// `SortDomain` itself, whose `fill` and `check` are rule members.
///
/// FAILS under [M] (`Pickish` and `SortDomain` take the whole-type test, and `SortDomain`'s
/// dictionary layout is refused at every load). Since 077 S3b.6b++ what makes such a sort no marker
/// is that it declares a rule, whatever its parameters ([`a_sort_with_a_rule_is_a_spec_whatever_its_parameters`]):
/// it FAILS under 6b++'s [RU] (a rule not counted), where the call loads.
#[test]
fn a_spec_with_rule_members_is_no_marker() {
    let src = program(
        "  sort Pickish\n    sort T = ?\n    rule pick(?x)\n  end\n  sort Driver\n    \
         operation countAt[X]() -> Int64 requires SortDomain[T = X] = 1\n    \
         operation atPickish() -> Int64 = countAt[X = Pickish[T = Int64]]()\n  end\n",
    );
    let errs = load_errors_of(&src);
    assert_refused_naming(
        &errs,
        &["requirement `anthill.reflect.SortDomain[T = s3b6b.Pickish[T = anthill.prelude.Int64]]` cannot be supplied"],
        "a spec with rule members",
    );
}

/// A SORT WITH A RULE IS A SPEC, WHATEVER ITS PARAMETERS (077 S3b.6b++, decided with the user
/// 2026-12-15: "Yes, count rules"; "if we have some rules, what means having operations/rules it
/// should not depend from type parameters"). A rule is an operation, one that returns a
/// `Relation` (§8). So a sort with no constructors that declares one has no domain, as `Pickish`,
/// with a type parameter, has none ([`a_spec_with_rule_members_is_no_marker`]): a rule declared in
/// its body (`Pickable`'s `rule pick(?x)`), one with clauses (`Picked2`'s `rule pick2(?x) :-
/// true`), one written in a block that adds to the sort (`namespace s3b6b.Base4 … end`), and one
/// of a sort it requires (`ReqP requires Pickable`). `SortDomain[T = …].check` there is refused at
/// load, and so is a call's requirement of the domain. Until then a sort's class read its
/// `operation`s alone, and with no type parameter each such sort was checked only at load:
/// `SortDomain[T = Pickable].check(ptag(n: 1))` held. A rule of a provision's block is the
/// provision's, and the sort keeps its written domain (`wi_v69ps_s3b3_trust_widened_test`'s
/// `Shape`). A later load that adds a rule to a sort checked only at load is refused, as one that
/// adds an operation is. THE CONTROL: `Base2`, with no rule, and `Base3`, which requires it, keep
/// their domain: the check holds of `bt2(n: 1)`, whose sort requires `Base3`, and the call loads.
/// `Base2Provider` is the provider a requirement of `Base2` finds, every `requires` searching for
/// one (077 S3b, the step after 6b++: "Add a provider").
///
/// FAILS under [RU] (a rule not counted): each refusal loads, and so does the later rule. The
/// control passes under every switch by design.
#[test]
fn a_sort_with_a_rule_is_a_spec_whatever_its_parameters() {
    const SORTS: &str = r#"
  sort Pickable
    rule pick(?x)
  end
  sort PTag
    entity ptag(n: Int64)
    requires Pickable
  end
  sort Picked2
    rule pick2(?x) :- true
  end
  sort ReqP
    requires Pickable
  end
  sort Base2 end
  sort Base2Provider
    provides Base2
  end
  sort Base3
    requires Base2
  end
  sort BT2
    entity bt2(n: Int64)
    requires Base3
  end
  sort Base4 end
  sort Driver2
    operation countAt[X]() -> Int64 requires SortDomain[T = X] = 1
  end
"#;
    // `part` in the namespace, then a block that adds a rule to `Base4`, which `BASE`'s `end`
    // closes.
    let with = |part: &str| format!("{SORTS}{part}\nend\nnamespace s3b6b.Base4\n  rule extra(?x) :- true\n");
    for sort in ["Pickable", "Picked2", "ReqP", "Base4"] {
        refused(
            &with(&format!("  rule c(?n) :- SortDomain[T = {sort}].check(ptag(n: 1)), ?n <=> 1")),
            &[&format!("no provider answers `anthill.reflect.SortDomain[T = s3b6b.{sort}]`")],
            &format!("the check at `{sort}`"),
        );
        refused(
            &with(&format!("  operation at{sort}() -> Int64 = Driver2.countAt[X = {sort}]()")),
            &[&format!("requirement `anthill.reflect.SortDomain[T = s3b6b.{sort}]` cannot be supplied")],
            &format!("the call at `{sort}`"),
        );
    }
    let mut kb = load_kb_with(&program(&with(
        "  rule c2(?n) :- SortDomain[T = Base2].check(bt2(n: 1)), ?n <=> 1
  rule c3(?n) :- SortDomain[T = Base3].check(bt2(n: 1)), ?n <=> 1
  operation atBase2() -> Int64 = Driver2.countAt[X = Base2]()",
    )));
    assert_eq!(answers(&mut kb, "c2"), holds());
    assert_eq!(answers(&mut kb, "c3"), holds());
    let later = "namespace s3b6b.Base2\n  rule extra2(?x) :- true\nend\n";
    let errs = crate::common::rendered_load_errors(
        crate::common::load_in_a_later_call(&mut kb, later, Default::default())
            .expect_err("the later load gives `Base2` a rule"),
    );
    assert_refused_naming(
        &errs,
        &[
            "`s3b6b.Base2`'s domain is the check made only at load, derived when its chain declared no operation",
            "it declares a rule, an operation that returns a `Relation`",
        ],
        "a later rule",
    );
}

/// A GENERIC OPERATION'S EVIDENCE BUILDS A FUNCTION TYPE'S DICTIONARY. `fwd[Y]` holds
/// `SortDomain[T = Y]` and calls `countAt[X = (Y) -> Y]`, whose `SortDomain` dictionary is built
/// from it, and `Wrap[T = X].el` checks each function value through that dictionary when it runs:
/// at `Y = Int64` `inc` alone, at `Y = String` `shout` alone, where `el` itself answers all four.
/// With `TypeValue[T = Y]` in its place the call is refused at load: 077 S3b.6b++ builds
/// `Function`'s provider from `Y`'s `SortDomain`, and from no `TypeValue`. Until 6b++'s typer-only
/// rule the row was over `Marker[T = Y]`, whose provider holds nothing from `Y` since; a citation
/// of `el` at a marker is refused at load there (`wi_v69ps_s3b6pp_typer_only_test`).
///
/// Measured at the marker before 6b++ moved the row: FAILS with the dictionary not read at run time
/// ([V], MEASURED by hand: `viaInt` answers 0). FAILS under 6b++'s [P] (the provider's sort read
/// alone: each answers 4).
#[test]
fn a_generic_operations_evidence_builds_a_function_types_dictionary() {
    let src = program(
        r#"
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- named(?, ?x)
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] = Wrap[T = X].el.takeN(9).length()
    operation fwd[Y]() -> Int64 effects {Error} requires HELD[T = Y] = countAt[X = (Y) -> Y]()
    operation viaInt() -> Int64 effects {Error} = fwd[Y = Int64]()
    operation viaStr() -> Int64 effects {Error} = fwd[Y = String]()
  end
"#,
    );
    let held = src.replace("HELD", "SortDomain");
    for op in ["viaInt", "viaStr"] {
        assert_eq!(crate::common::run_int64(&held, &format!("s3b6b.Driver.{op}")), Ok(1), "{op}");
    }
    let errs = load_errors_of(&src.replace("HELD", "TypeValue"));
    assert_refused_naming(
        &errs,
        &[
            "requirement `anthill.reflect.SortDomain[T = ?Y -> ?Y]` cannot be supplied for call to `s3b6b.Driver.countAt`",
            "`anthill.reflect.SortDomain[T = ?Y]` beneath it does not hold",
        ],
        "`fwd` holding `TypeValue`",
    );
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
    let errs = load_errors_of(&src);
    assert_refused_naming(
        &errs,
        &["no provider answers `anthill.reflect.SortDomain[T = anthill.prelude.Concat[A = (x: Int64), B = (y: Int64)]]`"],
        "a type constructor",
    );
    let kb = load_kb_with(&program(""));
    let concat = kb.try_resolve_symbol("anthill.prelude.Concat").expect("`Concat` is the prelude's");
    let why = kb.sort_domain_decline_reason(concat).expect("`Concat` has no domain").to_string();
    assert!(why.contains("it is a type constructor"), "{why}");
}

/// A MARKER A VALUE'S SORT PROVIDES HOLDS THAT VALUE (WI-20261113-2KSAA, `wi_8dxvk`'s column at the
/// bare `Marker`). With `Int64 provides Marker[T = Int64]`, `1` is a `Marker[T = Int64]`, and the
/// typer takes it at a head's bound, at a column and in the written test; it refuses `true` there,
/// and `1` at `Marker[T = Bool]`. A value read from `src`, which holds `1` and `true`, is refused at
/// load. THE CONTROL: without the provision, `1` is refused at `Marker[T = Int64]`. At 6b the
/// run-time test answered `src` with `1` at `Marker[T = Int64]` and nothing at `Marker[T = Bool]`.
///
/// FAILS under [TP] (`1` refused at each of the three, "expected Marker[T = Int64], got Int64":
/// the provision is read at a sort with abstract values alone, which `Marker`, declaring no
/// operation, is not; MEASURED, so too under 6b++'s typer-only rule before this row). FAILS under
/// [TT] and [TO] too, at `oneMI` and `colMI`: with the typer's part off, no provision is read at a
/// written bracket, and the two were refused at 6b+ as well (MEASURED by hand, the debug CLI);
/// `check(1)` loaded there, and was the step's own regression.
#[test]
fn a_marker_a_values_sort_provides_holds_that_value() {
    let provision = "namespace anthill.prelude.Int64\n  import s3b6b.Marker\n  provides Marker[T = Int64]\nend\n";
    let with = |part: &str| format!("{}{provision}", program(part));
    let mut kb = load_kb_with(&with(
        "  rule colMI(?x: Marker[T = Int64]) :- true\n  \
         rule oneMI(?x: Marker[T = Int64]) :- ?x <=> 1\n  \
         rule litMI(?n) :- colMI(1), ?n <=> 1\n  \
         rule chkMI(?n) :- SortDomain[T = Marker[T = Int64]].check(1), ?n <=> 1\n",
    ));
    assert_eq!(answers(&mut kb, "oneMI"), holds());
    assert_eq!(answers(&mut kb, "litMI"), holds());
    assert_eq!(answers(&mut kb, "chkMI"), holds());
    for (rule, words) in [
        ("rule trueMI(?x: Marker[T = Int64]) :- ?x <=> true", "expected Marker[T = Int64], got Bool"),
        ("rule oneMB(?x: Marker[T = Bool]) :- ?x <=> 1", "expected Marker[T = Bool], got Int64"),
    ] {
        assert_refused_naming(&load_errors_of(&with(&format!("  {rule}\n"))), &[words], rule);
    }
    let words = of_some_type("Marker[T = Int64]");
    assert_refused_naming(
        &load_errors_of(&with("  fact src(1)\n  fact src(true)\n  rule viaMI(?x: Marker[T = Int64]) :- src(?x)\n")),
        &[&words[0], &words[1]],
        "a value of some type",
    );
    // THE CONTROL: no provision, no `Marker[T = Int64]` in `1`.
    refused(
        "  rule oneMI(?x: Marker[T = Int64]) :- ?x <=> 1\n",
        &["expected Marker[T = Int64], got Int64"],
        "the control: no provision",
    );
}

/// A MARKER OVER A HIGHER-KINDED PARAMETER IS TOLD APART BY THE TYPER (077 S3b.6b++). `sort HK[F[T]]`
/// takes a type constructor at `F`: `SortDomain[T = HK[F = Option]].check(otag(n: 1))` holds, as
/// `OptTag` requires `HK[F = Option]`, and `ltag2(n: 2)`, whose sort requires `HK[F = List]`, is
/// refused there at load, as is a value read from `hs`, which holds both. At 6b the run-time test
/// read `F` off the dictionary (`load`'s `type_test_params`) and answered `hs` with `otag`.
///
/// FAILS under [TT] and [TO] (the refused programs load, `ltag2` at `HK[F = Option]` first).
#[test]
fn a_marker_over_a_higher_kinded_parameter_is_told_apart_by_the_typer() {
    let hk = r#"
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
"#;
    let mut kb = load_kb_with(&program(&format!(
        "{hk}  rule chkOt(?n) :- SortDomain[T = HK[F = Option]].check(otag(n: 1)), ?n <=> 1\n"
    )));
    assert_eq!(answers(&mut kb, "chkOt"), holds());
    refused(
        &format!("{hk}  rule chkOl(?n) :- SortDomain[T = HK[F = Option]].check(ltag2(n: 2)), ?n <=> 1\n"),
        &["expected HK[F = Option], got ListTag"],
        "`ltag2` at `HK[F = Option]`",
    );
    let words = of_some_type("HK[F = Option]");
    refused(
        &format!("{hk}  rule chkO(?x) :- hs(?x), SortDomain[T = HK[F = Option]].check(?x)\n"),
        &[&words[0], &words[1]],
        "a value of some type",
    );
}

/// A SORT WITH TWO PARAMETERS IS TOLD APART BY THE TYPER, IN ITS ORDER (077 S3b.6b++). `Pair2[A =
/// Int64, B = String]` and `Pair2[A = String, B = Int64]` are two types with one name: `intStr(n:
/// 1)`'s sort requires the first and `strInt(n: 2)`'s the second. A column at the first, a field at
/// it and the written test each take `intStr` and refuse `strInt` at load, and refuse a value read
/// from `pairs`, which holds both. At 6b the run-time test read the two parameters off the
/// dictionary in order and answered `pairs` with `intStr` at each; at a function type it still
/// does (`checkFS` and `passFLS` above, where `Function`'s `A` and `E` would trade places).
///
/// FAILS under [TT] and [TO] (the refused programs load, `strInt` at `Pair2[A = Int64, B = String]`
/// first).
#[test]
fn a_sort_with_two_parameters_is_told_apart_by_the_typer_in_its_order() {
    let pair = r#"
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
  sort Holder2
    entity holder2(m: Pair2[A = Int64, B = String])
  end
  rule held2(?h: Holder2) :- true
"#;
    let mut kb = load_kb_with(&program(&format!(
        "{pair}  rule pIS(?n) :- anyPair(intStr(n: 1)), ?n <=> 1\n  \
         rule hIS(?n) :- held2(holder2(m: intStr(n: 1))), ?n <=> 1\n  \
         rule cIS(?n) :- SortDomain[T = Pair2[A = Int64, B = String]].check(intStr(n: 1)), ?n <=> 1\n"
    )));
    for name in ["pIS", "hIS", "cIS"] {
        assert_eq!(answers(&mut kb, name), holds(), "{name}");
    }
    let ty = "Pair2[A = Int64, B = String]";
    for rule in [
        "rule pSI(?n) :- anyPair(strInt(n: 2)), ?n <=> 1",
        "rule hSI(?n) :- held2(holder2(m: strInt(n: 2))), ?n <=> 1",
        "rule cSI(?n) :- SortDomain[T = Pair2[A = Int64, B = String]].check(strInt(n: 2)), ?n <=> 1",
    ] {
        refused(&format!("{pair}  {rule}\n"), &[&format!("expected {ty}, got StrInt")], rule);
    }
    let words = of_some_type(ty);
    for rule in [
        "rule passP2(?t) :- pairs(?t, ?x), anyPair(?x)",
        "rule passH2(?t) :- pairs(?t, ?x), held2(holder2(m: ?x))",
        "rule checkP2(?t) :- pairs(?t, ?x), SortDomain[T = Pair2[A = Int64, B = String]].check(?x)",
    ] {
        refused(&format!("{pair}  {rule}\n"), &[&words[0], &words[1]], rule);
    }
}
