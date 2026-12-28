//! WI-20261008-RAH0Z — every test's stdlib load goes through the one recipe
//! (`tests/common`), except in the files listed here BY NAME.
//!
//! This is a mechanical guard, and it exists because the shape it forbids was in 174
//! files: a test that takes the stdlib's files and calls `load_all` itself. Such a load
//!
//! * is outside `ANTHILL_TEST_TWO_STEP_LOAD` — counted on 2026-10-07, 1 028 of the 9 591
//!   stdlib loads the integration binaries execute ran one-shot whatever the switch
//!   said, so "green under two-step" said nothing about the tests that made them;
//! * will be outside a stdlib loaded once per test binary (WI-059), for the same reason:
//!   neither reaches a test except through the recipe;
//! * re-read and re-parsed the 87 stdlib files at every call, where the recipe parses
//!   them once per binary.
//!
//! Most of the copies were the recipe verbatim. About thirty existed because `common`
//! did not hand out what they wanted — the loader's `LoadError` values, a clean load's
//! warnings, the KB a refused load left, a file read from disk. It does now
//! (`common::LoadOutcome`, `common::UserFile`), so the reason is gone and the rule can be
//! "through the recipe, or named here".
//!
//! WHAT THE GUARD SEES: a file under `anthill-core/tests`, outside `common/`, that names
//! a way OUT of the recipe on a line that is not a comment —
//!
//! * the stdlib's files, to load by hand: `stdlib_parsed(`, `stdlib_dir(`,
//!   `rust_stl_dir(`;
//! * a recipe NAMED instead of read from the switch: `LoadRecipe::OneShot`,
//!   `LoadRecipe::TwoStep`;
//! * a `common` helper that names one for its caller: `present_all_again(` (the stdlib
//!   and the test's files in ONE call, into a KB that holds them),
//!   `load_stdlib_kb_with_source(` and `load_stdlib_kb_untyped(` (the stdlib, then the
//!   test's file in a call of its own).
//!
//! A later load made by hand into a KB that was loaded some other way
//! (`load_in_a_later_call`, a bare `load_all(&mut kb, &[&file], ..)`) is not on the
//! list: it is one more load, not the load of the stdlib with the test's files.
//!
//! Each such file is in [`PINNED`] with its reason and with HOW MANY lines of it name
//! one, so a second way out added to a file that is already listed is seen too — the
//! count is part of the entry. An entry whose file no longer names one fails as well, so
//! the list stays the list.
//!
//! WHAT IT DOES NOT SEE, and says so. It reads text, so it does not see a spelling it
//! was not given: a recipe variant reached through a glob import, a function passed by
//! name. And it does not see a load that takes the stdlib's files without `common`:
//!
//! * `wi995_import_file_locality_test::audit_corpus` spells the stdlib's PATH — its
//!   corpus groups are lists of paths loaded in one call each — and says why at its site;
//! * `wi925_entity_desugaring_test` and `wi926_eponymous_entity_test` hand the loader ONE
//!   file and a `FileSourceResolver` over `stdlib/`, which reads what that file imports.
//!   That is the loader's other entry to the stdlib, not a copy of the recipe's corpus.
//!
//! The collector the 174 copies were built on, `collect_stdlib_and_rust_bindings`, is
//! private to `common` now, which the compiler enforces.
//!
//! CONTROL — `every_way_out_of_the_recipe_is_pinned_by_name` is the test that fails when
//! a copy comes back. Every other test in the suite passes with a copy restored, by
//! design: a copy loads the same files. MEASURED, each by making the change and running
//! this file: a `crate::common::stdlib_parsed()` call added to a file that is not listed
//! (`cut_test.rs`) — it FAILS naming the file; the `wi718…` entry deleted — it FAILS
//! naming that file as unlisted; an entry added for a file that names nothing — it FAILS
//! naming the entry as stale; a second `stdlib_parsed()` call added to a listed file
//! (`wi718…`) — it FAILS naming the file and both counts.
//!
//! AND THE ENTRIES THE COPIES MOVED TO FOLLOW THE SWITCH, which is the point of moving
//! them: `the_outcome_entries_follow_the_switch` is the control. `common::
//! load_outcome_files` made to name `LoadRecipe::OneShot` instead of reading the
//! switch: it FAILS under `ANTHILL_TEST_TWO_STEP_LOAD=1` (measured, WI-20261008-RAH0Z)
//! and, since WI-059 made the shared base the default, in an ordinary gate too —
//! measured with `run_switched_recipe` made never to choose the base. It passes under
//! `ANTHILL_TEST_FRESH_LOAD=1` BY DESIGN: one shot is then what was asked for.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anthill_core::kb::load::LoadError;

/// The ways out of the recipe the guard recognises.
const WAYS_OUT: &[&str] = &[
    "stdlib_parsed(",
    "stdlib_dir(",
    "rust_stl_dir(",
    "LoadRecipe::OneShot",
    "LoadRecipe::TwoStep",
    "present_all_again(",
    // WI-20261011-S8CYD: the proof records of ONE call over the library and the test's
    // files — `LoadRecipe::OneShot`, named in `common/` for the caller, which this scan
    // does not read.
    "proof_records_of_one_call(",
    // WI-20261009-4ZRTG: a KB that is NOT sealed, for a test that presents its files again.
    "load_unsealed(",
    "load_stdlib_kb_with_source(",
    "load_stdlib_kb_untyped(",
    // WI-059: a hook before the load is a FRESH load, off the shared base — and the
    // recipe cannot tell a hook that does nothing from one that does, so a no-op
    // closure here would take a test off the default recipe in silence.
    "try_load_kb_prepared(",
    "try_load_kb_prepared_files(",
    "load_outcome_files_prepared(",
    "load_stdlib_kb_prepared(",
];

/// Every file that makes a stdlib load of its own, or names its recipe: its path relative
/// to `anthill-core/tests`, HOW MANY of its lines name a way out, and WHY. The reason is
/// also at the site.
const PINNED: &[(&str, usize, &str)] = &[
    (
        "include/wi_0h77h_some_coercion_by_type_test.rs",
        1,
        "one row reads the KB between a load that stops before the typer and the typer's run, \
         which stores the equations that load held",
    ),
    (
        "include/wi_v69ps_s4_primitive_domains_test.rs",
        1,
        "loads a copy of the library with one file's text changed (`Bool`'s domain block, \
         `Int64`'s): only one call over the library's files and the program takes a library \
         text other than the shared one",
    ),
    (
        "include/wi_zjndg_default_body_own_instance_test.rs",
        1,
        "one row types the library's `Additive.sub` beside the program's witness at every \
         type, which only one call over the library and the program does",
    ),
    (
        "include/wi_64272_constructor_slot_test.rs",
        1,
        "one row's refusal is of a later load over a sealed one; one call over the library and \
         the program is the library's own load, where nothing is sealed",
    ),
    (
        "include/wi_zjndg_dictionary_ops_labels_test.rs",
        1,
        "one row reads the library's own `Stream` dictionary in one call over the library and \
         the program, which types the program before anything interns a label past `_3`; a \
         later load reads it after the library interned `_33`",
    ),
    (
        "include/wi_6gmcn_written_order_test.rs",
        2,
        "loads the same sources fresh, eight times: a copy of the shared base repeats one load's hash order, which is what it pins the absence of",
    ),
    (
        "include/induction_axiom_witness_test.rs",
        2,
        "presents every loaded file to the KB again: a registration is not made twice — on a KB nothing sealed, built by name",
    ),
    (
        "include/scope_axiom_witness_test.rs",
        2,
        "presents every loaded file to the KB again: a registration is not made twice — on a KB nothing sealed, built by name",
    ),
    (
        "include/specialization_witness_test.rs",
        2,
        "presents every loaded file to the KB again: a record is not emitted twice — on a KB nothing sealed, built by name",
    ),
    (
        "include/incremental_load_test.rs",
        2,
        "compares a one-shot load with a two-step one: both recipes, by name",
    ),
    (
        "include/parse_test.rs",
        1,
        "parses every file under `stdlib/anthill/` and loads none of them",
    ),
    (
        "include/wi1049_duplicate_operation_declaration_test.rs",
        2,
        "presents every loaded file to the KB again: a re-load is not a redeclaration — on a KB nothing sealed, built by name",
    ),
    (
        "include/wi1114_item_per_file_store_test.rs",
        1,
        "seeds a store from `load_all_per_file`'s per-FILE results, which the recipe merges",
    ),
    (
        "include/wi228_tree_threaded_dispatch_test.rs",
        1,
        "supplies an `eq` for the stdlib's `List`, which only the stdlib's own load may do",
    ),
    (
        "include/wi718_prelude_ctor_preregistration_test.rs",
        1,
        "orders the project file BEFORE the stdlib in one call",
    ),
    (
        "include/wi732_project_ctor_test.rs",
        1,
        "re-types the user file by hand, from that file's own `LoadResult`",
    ),
    (
        "include/wi_jmmhq_value_dot_internal_test.rs",
        1,
        "re-types the user file by hand, from that file's own `LoadResult`",
    ),
    (
        "include/wi931_free_standing_provider_backing_test.rs",
        1,
        "loads `stdlib/anthill/` WITHOUT its binding layer, which is refused",
    ),
    (
        "include/wi930_declaration_records_typecheck_test.rs",
        1,
        "drives the typer by hand over a load that stops before it: a value-headed fact is asserted in between",
    ),
    (
        "include/wi946_belongs_to_readers_test.rs",
        6,
        "drives the typer by hand over a load that stops before it",
    ),
    (
        "include/wi_acg10_census_test.rs",
        2,
        "a census by source PATH, the stdlib's own among them; the recipe's stdlib has none",
    ),
    (
        "include/wi_k5kq9_effect_ctor_test.rs",
        2,
        "loads the library with `EffectExpression`'s declaration edited, which the drift \
         check refuses — the library's own load, which no recipe makes",
    ),
    (
        "include/wi_brt4y_host_implemented_test.rs",
        3,
        "loads `stdlib/anthill/` WITHOUT its binding layer, which is refused; and (WI-059) \
         mounts a host function before the load, twice",
    ),
    (
        "include/wi_ej5f5_bare_ctor_pattern_test.rs",
        1,
        "drives the typer by hand over a load that stops before it",
    ),
    (
        "include/wi_szkv7_clause_frontier_test.rs",
        6,
        "what a LATER load checks: each fixture is run under both recipes, by name",
    ),
    (
        "include/wi_szkv7_later_equality_test.rs",
        7,
        "what a LATER load may change: each fixture is run under both recipes, by name",
    ),
    (
        "include/wi_szkv7_two_step_load_test.rs",
        3,
        "the control of the switch itself",
    ),
    (
        "include/wi_v25n3_written_row_label_test.rs",
        5,
        "which BATCH judges a clause: the batches are made call by call",
    ),
    // ── WI-059: a load with a HOOK before it, or a recipe named so that the stdlib is
    //    loaded on the test's own thread — fresh, off the shared base.
    (
        "guardians_test.rs",
        10,
        "mounts the guardians' host functions before the load: one registered after a \
         load is refused",
    ),
    (
        "include/typing_test.rs",
        1,
        "reads the `LoadResult` of the stdlib's OWN load, which a copy of the base has not got",
    ),
    (
        "include/wi1075_absolute_path_test.rs",
        1,
        "its census is a thread-local count, so the stdlib has to load on the test's thread",
    ),
    (
        "include/wi_0zg83_unrunnable_binding_test.rs",
        1,
        "its control registers the program's embedder host functions before the load",
    ),
    (
        "include/wi1122_embedder_host_fn_test.rs",
        3,
        "registers an embedder's host function before the load, which is its subject",
    ),
    (
        "include/wi_c6gk8_known_type_call_test.rs",
        1,
        "registers an embedder's host function before the load: a member only the host implements",
    ),
    (
        "include/wi_ndg34_const_goal_test.rs",
        1,
        "folds a `Bool` const whose value is an embedder's host function, registered before the load",
    ),
    (
        "include/wi_rm247_data_sort_equation_test.rs",
        1,
        "backs a data sort's operation through an embedder's host function, registered before the load",
    ),
    (
        "include/wi345_warnings_channel_test.rs",
        1,
        "reads the warnings of the stdlib's OWN load, which a copy of the base has not got",
    ),
    (
        "include/wi995_import_file_locality_test.rs",
        1,
        "turns the import audit on before the load it audits",
    ),
    (
        "include/wi_2858g_reentrant_host_call_test.rs",
        1,
        "registers a host function before the load",
    ),
    (
        "include/wi_4zrtg_sealed_library_test.rs",
        18,
        "what a file loaded AFTER a sealed library may declare: each fixture under both \
         recipes by name, and the unsealed and re-presented loads made by hand",
    ),
    (
        "include/wi_9wvt7_clock_handler_test.rs",
        1,
        "orders the program BEFORE the stdlib in one call",
    ),
    (
        "include/wi_9wvt7_reify_rule_body_test.rs",
        1,
        "registers a host function before the load, for a thunk that raises as it is entered",
    ),
    (
        "include/wi_5cdn5_raise_carries_its_type_test.rs",
        2,
        "registers host functions before the load, whose raises carry the type their callers thread",
    ),
    (
        "include/wi_bdvyw_boundary_pattern_test.rs",
        1,
        "registers a host function before the load, whose raise is of the unknown type",
    ),
    (
        "include/wi_v69ps_s3b5_check_only_test.rs",
        1,
        "registers a host function before the load, which hands a check-only column a junk list",
    ),
    (
        "include/wi_dapcn_s35c_constraint_query_test.rs",
        1,
        "checks a constraint's guard between a load that stops before its typer and the typer run by hand",
    ),
    (
        "include/wi_dk83q_identical_substitution_test.rs",
        1,
        "registers a host function before the load, raising under a row written `Error[T = ?]` and one at a type parameter",
    ),
    (
        "include/wi_dk0qj_generic_witness_rival_test.rs",
        1,
        "its fixture provides the stdlib's `WeakOrd` at the stdlib's own `Pair`, more \
         specifically than the stdlib does, so it belongs in the stdlib's load \
         (WI-20261010-9BKZ4), as the ATFGH row's fixture it copies",
    ),
    (
        "include/wi_ee0ep_param_dictionary_test.rs",
        1,
        "one row's fixture provides the stdlib's `WeakOrd` at the stdlib's own types, more \
         specifically than the stdlib does, so it belongs in the stdlib's load \
         (WI-20261010-9BKZ4)",
    ),
    (
        "include/wi_41gh9_preferred_providers_test.rs",
        2,
        "078 §3.3 check 2: a program's `PreferredProvider` fact for a stdlib spec, refused as a \
         later load's and accepted in one call with the library — the difference is the subject",
    ),
    (
        "include/wi_9bkz4_sealed_bodies_test.rs",
        8,
        "what a later load may do to a sealed load's bodies: each fixture in one call and \
         as a later load, by name — the difference between the two is the subject",
    ),
    (
        "include/wi_ank4x_provider_index_takes_rows_test.rs",
        3,
        "a derivation pass reads provisions it asserted a pass before: on the shared base \
         and under both recipes by name, which differ in where the passes assert",
    ),
    (
        "include/wi_a3nnd_checked_provisions_test.rs",
        5,
        "which provisions a LATER load's check reads: after a library sealed whole, after \
         one nothing sealed, and in one call, each by name — the count differs by which",
    ),
    (
        "include/wi_zvpxs_specialization_witness_index_test.rs",
        1,
        "the proof records a LATER load emits for its provisions against the ones one call \
         over everything does: the one call by name",
    ),
    (
        "include/wi_4dyr6_every_sort_provides_itself_test.rs",
        2,
        "a sort declared by one load and first provided by a later one, sealed and not, \
         against one call over both, by name — which load the provider arrives in is the \
         subject",
    ),
    (
        "include/wi_s8cyd_record_names_test.rs",
        7,
        "what a proof record is NAMED, by a later load and in one call over the same files — \
         two loads and one call must leave one registry: the one call by name",
    ),
    (
        "include/wi_sqzpq_type_pattern_test.rs",
        1,
        "a later load types the library's bodies again when nothing is sealed: the row's \
         lowered `T` read typed a second time, and run — on a KB nothing sealed, by name",
    ),
    (
        "include/wi_ym8hd_reify_type_pattern_test.rs",
        1,
        "registers a host function before the load, a counter that observes whether a thunk ran",
    ),
    (
        "include/wi_tx62q_carrier_eq_test.rs",
        2,
        "registers an embedder's host function before the load: the values of a carrier no provider \
         makes; and loads the library in one call with one of its files rewritten: a refusal inside it",
    ),
    (
        "include/simp_defined_call_test.rs",
        1,
        "the `@[simp]` rewrite limit is an option of the load, which the shared base cannot take: \
         the product's order, library then program, both with the option",
    ),
];

/// This file, skipped because it carries the recognised spellings as STRING LITERALS.
const SELF: &str = "include/wi_rah0z_one_recipe_test.rs";

fn names_a_way_out(line: &str) -> bool {
    let t = line.trim_start();
    // A comment quoting a spelling is not a use of it.
    !t.starts_with("//") && WAYS_OUT.iter().any(|w| t.contains(w))
}

fn rust_sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display()));
    for entry in entries {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            rust_sources(&path, out);
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
}

/// How many lines of each file outside `common/` name a way out — files that name none
/// are absent. Paths relative to `anthill-core/tests`.
fn lines_naming_a_way_out() -> BTreeMap<String, usize> {
    let tests = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests");
    let mut sources = Vec::new();
    rust_sources(&tests, &mut sources);
    assert!(
        sources.len() > 500,
        "the scan found {} Rust sources under {} — it is looking in the wrong place",
        sources.len(),
        tests.display()
    );
    sources
        .iter()
        .filter_map(|path| {
            let rel = path
                .strip_prefix(&tests)
                .expect("under tests/")
                .to_string_lossy()
                .replace('\\', "/");
            if rel.starts_with("common/") || rel == SELF {
                return None;
            }
            let text = std::fs::read_to_string(path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            let lines = text.lines().filter(|l| names_a_way_out(l)).count();
            (lines > 0).then_some((rel, lines))
        })
        .collect()
}

#[test]
fn every_way_out_of_the_recipe_is_pinned_by_name() {
    let found = lines_naming_a_way_out();
    let pinned: BTreeMap<String, usize> = PINNED
        .iter()
        .map(|(file, lines, _)| (file.to_string(), *lines))
        .collect();
    assert_eq!(pinned.len(), PINNED.len(), "a file is listed twice");
    for (file, _, reason) in PINNED {
        assert!(!reason.trim().is_empty(), "`{file}` is listed without a reason");
    }

    let unlisted: Vec<&String> = found.keys().filter(|f| !pinned.contains_key(*f)).collect();
    assert!(
        unlisted.is_empty(),
        "these files make a stdlib load of their own, or name a load recipe, and are not \
         listed in `PINNED`: {unlisted:#?}\n\
         Load through a `tests/common` helper instead (`load_kb_with`, `load_outcome`, \
         `load_stdlib_kb` — rustland/CLAUDE.md, \"Test Patterns\"). If the SHAPE of the \
         load is the test's subject, say why at the site and add the file here."
    );

    let stale: Vec<&String> = pinned.keys().filter(|f| !found.contains_key(*f)).collect();
    assert!(
        stale.is_empty(),
        "these files are listed in `PINNED` and no longer name a way out of the recipe; \
         remove the entries: {stale:#?}"
    );

    let recounted: Vec<String> = pinned
        .iter()
        .filter(|(file, lines)| found[*file] != **lines)
        .map(|(file, lines)| format!("{file}: listed with {lines}, has {}", found[file]))
        .collect();
    assert!(
        recounted.is_empty(),
        "the number of lines that name a way out of the recipe changed in a listed file: \
         {recounted:#?}\n\
         A NEW one needs the reason the entry gives to cover it too — say so at its site \
         and correct the count; a removed one only needs the count."
    );
}

/// The recogniser, against the shapes it must and must not take — without this row a
/// recogniser that matched nothing would make the scan above pass over any tree.
#[test]
fn the_recogniser_fires_on_a_use_and_not_on_prose() {
    for line in [
        "    let mut refs = crate::common::stdlib_parsed();",
        "    let files = collect_anthill_files(&stdlib_dir());",
        "        LoadRecipe::OneShot,",
        "    let kb_b = load_by(crate::common::LoadRecipe::TwoStep);",
        "    expect_loaded(crate::common::present_all_again(&mut kb, &[src]));",
        "    let (mut kb, result) = load_stdlib_kb_with_source(source);",
    ] {
        assert!(names_a_way_out(line), "must be recognised: {line}");
    }
    for line in [
        "    // `stdlib_dir()` alone would have left more than half the corpus unread",
        "/// PINNED to [`LoadRecipe::TwoStep`] by name",
        "    let kb = crate::common::load_stdlib_kb();",
        "    let (kb, errs) = crate::common::load_outcome(extra).kb_and_errors();",
        "    expect_loaded(load_in_a_later_call(&mut kb, EQ, LoadOptions::default()));",
    ] {
        assert!(!names_a_way_out(line), "must NOT be recognised: {line}");
    }
}

/// A program whose VERDICT depends on the recipe, by the language's own rule
/// (kernel-language.md §8.3): `EqList` supplies an `eq` for the stdlib's `List`, and a
/// composite's equality is closed by the load that defines it. In the stdlib's load it
/// is the supplier; in a later one it is `EqualityOfEarlierSort`.
///
/// A CONDITION PER PROVISION, the shape `List` derives (WI-20261121-QAA6S). In the stdlib's
/// load the witness takes the WHOLE of `List`'s equality — the derivation steps aside for a
/// sort a provision names — so it must cover every element type the library compares lists
/// of. One `requires Eq[T = A]` for both provisions did not: the library compares a
/// `List[Term]` (`EffectExpression.guarded`'s `guard`), `Term` is `PartialEq` and not `Eq`, and
/// the one-shot load was refused there (`wi_qaa6s_a_witness_takes_the_whole_equality_test`).
const AN_EQ_FOR_THE_STDLIBS_LIST: &str = r#"
namespace test.rah0z.eqlist
  import anthill.prelude.{Eq, PartialEq, List, Bool}
  sort EqList
    sort A = ?
    provides PartialEq[T = List[T = A]] :- PartialEq[T = A]
    provides Eq[T = List[T = A]] :- Eq[T = A]
    operation eq(x: List[T = A], y: List[T = A]) -> Bool = true
  end
end
"#;

#[test]
fn the_outcome_entries_follow_the_switch() {
    // Read HERE and spelled out, as `wi_szkv7_two_step_load_test`'s control does and for
    // its reason: the row is a control on the read of the switch, so it cannot take
    // that read's word.
    //
    // WI-059: the user's file is a LATER load under every recipe but the fresh one-shot
    // — a copy of the shared base has the stdlib loaded already, as a two-step KB has.
    let switched = !std::env::var("ANTHILL_TEST_FRESH_LOAD").is_ok_and(|v| v == "1");

    let errors = crate::common::load_outcome(AN_EQ_FOR_THE_STDLIBS_LIST).errors();
    let refused_as_a_later_load = errors
        .iter()
        .any(|e| matches!(e.peel(), LoadError::EqualityOfEarlierSort { .. }));
    let rendered = crate::common::rendered_load_errors(errors);

    if switched {
        assert!(
            refused_as_a_later_load,
            "on the shared base and under two steps `load_outcome` hands the user's file \
             to a LATER load, which may not supply an `eq` for the stdlib's `List`; got: \
             {rendered:#?}"
        );
    } else {
        assert!(
            rendered.is_empty(),
            "one-shot, the fixture is in the stdlib's own load and loads clean; got: \
             {rendered:#?}"
        );
    }
}
