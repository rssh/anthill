/// Shared test utilities for anthill-core integration tests.
use anthill_core::kb::ClauseLabel;
use std::path::PathBuf;

/// WI-605/WI-618: the marker phrase of both bare-arrow lambda-typo
/// diagnostics — a stable slice of `load::LAMBDA_KEYWORD_HINT`, the tail the
/// two messages share. One const so the wi605/wi618 suites pin the same
/// invariant.
#[allow(dead_code)]
pub const LAMBDA_HINT: &str = "needs the `lambda` keyword";

use anthill_core::eval::{self, Interpreter};
use anthill_core::kb::load::{self, NullResolver};
use anthill_core::kb::KnowledgeBase;
use anthill_core::parse;

/// Collect all .anthill files under a directory, recursively. WI-747: the walk
/// is the shared `anthill_core::fs_util`; the test suites' policy is to panic on
/// an unreadable directory (a broken fixture is a test-authoring bug).
pub fn collect_anthill_files(dir: &std::path::Path) -> Vec<PathBuf> {
    anthill_core::fs_util::collect_files(dir, &["anthill"]).expect("collect .anthill files")
}

/// Read and parse every `.anthill` file under `dir`, in path order.
///
/// WI-932: the persistence backends used to expose this as `BulkStore::pull`,
/// and its only callers were tests — no production path ever pulled. Reading a
/// tree is the CALLER's job (`anthill-todo`'s cold start scans, parses and
/// loads, then seeds `IndexedFileStore::record_source`), so the scaffolding is
/// a test helper.
///
/// A parse fault is rendered `path:line:col` via [`ParseError::all_located`],
/// which is what `pull` did (WI-852). A raw `{:?}` of the error vector prints
/// byte offsets that name nothing — the shape WI-852 removed.
#[allow(dead_code)]
pub fn read_anthill_dir_parsed(dir: &std::path::Path) -> Vec<parse::ir::ParsedFile> {
    collect_anthill_files(dir)
        .iter()
        .map(|path| read_parsed(path))
        .collect()
}

/// Read and parse ONE file — the one place a test reads a source from disk, so every
/// such read fails the same way: an unreadable file or a parse fault panics (a broken
/// fixture is a test-authoring bug), the fault rendered `path:line:col` as
/// [`read_anthill_dir_parsed`] says. The file is NOT stamped with its path; a caller
/// that wants diagnostics to name it chains `.with_path(path)`.
fn read_parsed(path: &std::path::Path) -> parse::ir::ParsedFile {
    let source =
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    parse::parse(&source).unwrap_or_else(|errors| {
        let located: Vec<String> =
            anthill_core::parse::error::ParseError::all_located(&errors, path, &source).collect();
        panic!("parse {}:\n{}", path.display(), located.join("\n"))
    })
}

/// Workspace root (the `oss/anthill/` directory containing rustland/, stdlib/,
/// anthill-todo/, etc.). Computed from the anthill-core crate's manifest
/// directory.
#[allow(dead_code)]
pub fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Path to stdlib/anthill/ relative to the anthill-core crate root.
pub fn stdlib_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../stdlib/anthill")
}

/// Path to rustland/anthill-stl/anthill/ — Rust host bindings for the
/// builtin spec sorts (proposal 038).
pub fn rust_stl_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../anthill-stl/anthill")
}

/// Collect all .anthill files from stdlib + the Rust host bindings — the FULL library
/// closure, and the only one that LOADS.
///
/// WI-20260922-BRT4Y made that literal: the stdlib declares its host-backed operations
/// `@[host_implemented]`, and a declared-but-unsupplied one is a LOAD error, so
/// `collect_anthill_files(&stdlib_dir())` alone is refused with one error per host
/// operation. Before that the history below is why a test wanted this. The original reason was
/// the `fact Spec[Carrier]` records the rustland `provides Carrier language rust` blocks
/// emit; WI-880 made it much wider, because those blocks now also carry the
/// `operation_map` clauses that register EVERY host implementation — the arithmetic, the
/// String surface, and all 26 `anthill.reflect` accessors. A KB built from `stdlib/`
/// alone has no `operation_map` to register from, so those operations are unimplemented
/// and anything reaching the eval bridge dies `OperationBodyMissing`. Three fixtures were
/// loading half the library and measuring half the language when the reflect family
/// migrated; WI-1103 had already made the same call for `incremental_load_test`.
///
/// PRIVATE since WI-20261008-RAH0Z: 174 test files took this list and built their own
/// load from it, outside the one recipe. [`STDLIB_PARSED`] is its only reader now; a
/// test that must make its own `load_all` takes [`stdlib_parsed`].
fn collect_stdlib_and_rust_bindings() -> Vec<PathBuf> {
    let mut files = collect_anthill_files(&stdlib_dir());
    files.extend(collect_anthill_files(&rust_stl_dir()));
    files.sort();
    files
}

/// WI-20260922-BRT4Y — anthill-todo's `Forge` DECLARATION and its rust BINDING, which
/// load together or not at all.
///
/// `coordination.anthill` declares `Forge`'s five operations `@[host_implemented]`, and a
/// declared operation no loaded `operation_map` supplies is a load error — so the
/// declaration no longer loads without `coordination_rust.anthill`. WI-1117 had split the
/// two so that a fixture could take the declaration and leave the binding; that split is
/// exactly the "loads clean, dies at the first call" shape BRT4Y refuses. The binding
/// names host functions only the anthill-todo binary registers; here each `Forge`
/// operation raises at its call (`EvalError::UnrunnableHostBinding`), and no fixture
/// reaches one.
#[allow(dead_code)]
pub fn anthill_todo_coordination_files() -> [PathBuf; 2] {
    let dir = workspace_root().join("rustland/anthill-todo/anthill");
    [
        dir.join("coordination.anthill"),
        dir.join("coordination_rust.anthill"),
    ]
}

/// anthill-todo's STORE BUNDLE, in the order it loads: `domain`, then `version` — the
/// `StoreFormat` entity `store` imports (WI-434) — then the coordination pair
/// ([`anthill_todo_coordination_files`]: `MirrorEntry`, which `store` imports for the
/// delete cascade, WI-1117), then `store`.
///
/// ONE list (WI-20261008-RAH0Z): five loaders spelled it out, so a file added to the
/// bundle — as `version` and the coordination pair each were — had to be added in every
/// copy, and a copy that missed it loaded a different bundle in silence.
#[allow(dead_code)]
pub fn anthill_todo_store_bundle_files() -> Vec<PathBuf> {
    let dir = workspace_root().join("rustland/anthill-todo/anthill");
    let mut files = vec![dir.join("domain.anthill"), dir.join("version.anthill")];
    files.extend(anthill_todo_coordination_files());
    files.push(dir.join("store.anthill"));
    files
}

/// The stdlib, [`anthill_todo_store_bundle_files`] and each of `drivers` — a test's own
/// sources over the bundle — through the one recipe.
#[allow(dead_code)]
pub fn load_anthill_todo_store_bundle(drivers: &[&str]) -> LoadOutcome {
    let files = anthill_todo_store_bundle_files();
    let mut user = user_paths(&files);
    user.extend(drivers.iter().map(|d| UserFile::Text(d)));
    load_outcome_files(&user)
}

/// Path to anthill-testcases/ relative to the anthill-core crate root.
#[allow(dead_code)]
pub fn testcases_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../anthill-testcases")
}

/// Path to examples/ relative to the anthill-core crate root.
#[allow(dead_code)]
pub fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// The text of one `examples/` source, by path relative to that root
/// (`example_source("sql-store/sql.anthill")`).
///
/// WI-934 lifted this at the second live copy — the same read appeared in
/// `sql_store_example_test` and in `wi931_free_standing_provider_backing_test`,
/// which asserts about the SQL shape now that it no longer ships in the stdlib.
/// Reach for [`collect_anthill_files`] instead when the caller wants a whole
/// example DIRECTORY: naming files literally means a file added later is silently
/// never loaded.
#[allow(dead_code)]
pub fn example_source(rel: &str) -> String {
    let p = examples_dir().join(rel);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()))
}

/// The stdlib + Rust host bindings, read and parsed ONCE per test binary.
///
/// [`try_load_kb_with_files`] has 683 call sites in this crate's suites and used
/// to re-walk, re-read and re-parse all 76 files at every one of them. The
/// parsed files are immutable inputs to `load_all`, so sharing them is safe —
/// the shape `anthill-smt-gen`/`anthill-cpp-gen`'s harnesses already use, and
/// the one WI-959 introduced on the `src/` side.
static STDLIB_PARSED: std::sync::LazyLock<Vec<parse::ir::ParsedFile>> =
    std::sync::LazyLock::new(|| {
        let files = collect_stdlib_and_rust_bindings();
        assert!(!files.is_empty(), "stdlib empty");
        files.iter().map(|p| read_parsed(p)).collect()
    });

/// [`STDLIB_PARSED`] for a test that makes its OWN `load_all` call — BY NAME, with the
/// reason at its site (WI-20261008-RAH0Z).
///
/// A load built on this is outside the one recipe: `ANTHILL_TEST_TWO_STEP_LOAD=1` does
/// not reach it, and neither will a stdlib loaded once per binary. So it is for a test
/// whose SUBJECT is the load's shape — how many calls, in what order, through which
/// entry point or with which options — and for nothing else; `grep stdlib_parsed` is
/// the list of them. An ordinary test wants [`load_kb_with`], [`load_outcome`] or
/// [`load_stdlib_kb`].
#[allow(dead_code)]
pub fn stdlib_parsed() -> Vec<&'static parse::ir::ParsedFile> {
    STDLIB_PARSED.iter().collect()
}

/// WI-20261009-D0SD4 — A KNOWLEDGE BASE THAT MAY CROSS THREADS, so that a `static` can
/// hold ONE loaded KB for a whole test binary and each test, on its own thread, takes a
/// copy of it. `KnowledgeBase` is not `Send`: it is `Rc` throughout, and making it
/// `Send` in earnest would put a lock on every interpreter arena and typer stamp
/// (`docs/design/test-infrastructure.md` §5.2).
///
/// The KB in here is reachable in exactly two ways, both of which go through
/// [`KnowledgeBase::deep_clone`]: [`Self::copy_of`] puts a deep copy IN, and
/// [`Self::instance`] hands a deep copy OUT. It is never lent, and never taken out.
#[allow(dead_code)]
pub struct SendableKb(KnowledgeBase);

// SAFETY: `Rc` is not `Send` because its count is not atomic, so two threads holding
// clones of one `Rc` race on it. Sending is sound when NO `Rc` reachable from the value
// has a clone outside it — then every count is only ever touched by whichever one thread
// has the value. That holds here by construction:
//
//  * the KB inside was made by `KnowledgeBase::deep_clone`, whose result shares no `Rc`
//    with the KB it was copied from (`anthill_core::kb::deep_clone`: every field either
//    passes a `Clone + Send` bound, which the compiler refuses for a type holding an
//    `Rc`, or goes through a copier that allocates anew). The copiers for body trees
//    and for every payload of a `Value` have rows that fail when one shares; that
//    module's tests say which two copiers have none and rest on review alone;
//  * the only access is `instance`, which takes `&self` and returns another deep copy —
//    no `Rc` of the KB inside leaves it. While it runs it bumps and restores counts
//    inside (a `Weak::upgrade`, `RefCell` borrow flags), which is why this is `Send`
//    and NOT `Sync`: a `static` needs a `Mutex` around it, and the lock makes that
//    one thread at a time;
//  * nothing else `KnowledgeBase` holds is bound to a thread: `deep_clone` REFUSES a
//    closure host function, a mounted backend and an interpreter-arena handle, which
//    are the three things a `Send` bound on the rest could not vouch for. What a copy
//    does share with its original — a source's text, the discrimination tree's
//    subtrees — is behind an `Arc`, immutable where shared.
//
// Whatever breaks the first point breaks this, with no compile error and no failing
// test here — the failure is a corrupted count on some later run. That is why the
// claim is checked where it is made, in `kb/deep_clone.rs`.
unsafe impl Send for SendableKb {}

#[allow(dead_code)]
impl SendableKb {
    /// A deep copy of `kb`, sendable. `Err` for a KB that cannot be copied
    /// ([`anthill_core::kb::deep_clone::DeepCloneError`]).
    pub fn copy_of(
        kb: &KnowledgeBase,
    ) -> Result<SendableKb, anthill_core::kb::deep_clone::DeepCloneError> {
        kb.deep_clone().map(SendableKb)
    }

    /// A KB of the caller's own, on the caller's thread.
    pub fn instance(&self) -> KnowledgeBase {
        self.0
            .deep_clone()
            .expect("the knowledge base in here was copied once already, by the same function")
    }
}

/// The stdlib and `sources` in ONE `load_all` into a fresh KB that is NOT SEALED — the
/// first half of a test that then presents the same files to it again
/// ([`present_all_again`]). NOT THE RECIPE, BY NAME: every KB a recipe hands out has
/// its library sealed (WI-20261009-4ZRTG), and behind a seal a source presented again
/// is a second declaration and is refused. What these tests ask — that a load of files
/// a KB already holds registers nothing twice — is a question about a KB nothing
/// sealed.
#[allow(dead_code)]
pub fn load_unsealed(sources: &[&str]) -> KnowledgeBase {
    let user: Vec<_> = sources
        .iter()
        .map(|s| parse::parse(s).expect("parse user source"))
        .collect();
    let mut refs = stdlib_parsed();
    refs.extend(user.iter());
    let mut kb = KnowledgeBase::new();
    expect_loaded(load::load_all(&mut kb, &refs, &NullResolver));
    kb
}

/// The stdlib AND `sources` presented to `kb` in one `load_all` — for a test whose
/// subject is that loading files a KB already holds changes nothing (an auto-registered
/// record is not registered twice, a declaration is not a redeclaration). That call is
/// made whatever the switch says, which is what [`stdlib_parsed`] is for.
#[allow(dead_code)]
pub fn present_all_again(
    kb: &mut KnowledgeBase,
    sources: &[&str],
) -> Result<load::LoadResult, Vec<load::LoadError>> {
    let user: Vec<_> = sources
        .iter()
        .map(|s| parse::parse(s).expect("parse user source"))
        .collect();
    let mut refs = stdlib_parsed();
    refs.extend(user.iter());
    load::load_all(kb, &refs, &NullResolver)
}

/// Turn a loader `Result` into a test failure that NAMES the errors. The one
/// owner of the "a load error fails the test" policy for suites that build
/// their own file set (a custom resolver, an incremental second phase, a
/// stdlib-only KB) and so cannot go through [`load_kb_with`].
///
/// WI-966: 25 sites across 19 `tests/include/` files instead wrote
/// `let _ = load::load_all(..)`. That is not a degraded diagnostic — it is NO
/// GUARD, and the tests then assert over a KB that never finished loading.
/// MEASURED by flipping all of them at once: `toml_ser_test`'s fixture had been
/// carrying an unresolved `List` through all 18 of its tests, and two more
/// suites' fixtures declared incoherent `provides` clauses. Three broken
/// fixtures, silent for as long as the discard was there.
///
/// A fixture that must load dirty does NOT belong here: use
/// [`try_load_kb_with`] and assert on the returned errors, so the intent lives
/// in the test instead of in a discard.
/// Generic over the error type so [`load_kb_with`] — whose `try_` twin renders
/// its `LoadError`s to `String` for the suites that assert on them — shares this
/// one policy instead of a second `unwrap_or_else` spelling of it.
#[allow(dead_code)]
pub fn expect_loaded<T, E: std::fmt::Display>(r: Result<T, Vec<E>>) -> T {
    r.unwrap_or_else(|errs| {
        for e in &errs {
            eprintln!("{}", e);
        }
        panic!(
            "load failed with {} errors: {:?}",
            errs.len(),
            errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
        )
    })
}

/// The deliberate-dirty twin of [`expect_loaded`], for the rare fixture that
/// must carry a shape the loader rejects — WI-224's variant pins how an
/// unsatisfiable `requires` leg is RECORDED, so its provider has to stay
/// incoherent for the test to have a subject at all.
///
/// Panics unless the load reported exactly the errors whose rendering contains
/// `expected`, one per entry, in order. A fixture that starts loading clean is
/// as much a test-authoring change as one that acquires a second error, so both
/// fail here. That is the difference from a discard: the incoherence becomes a
/// pinned invariant instead of a silence.
#[allow(dead_code)]
pub fn expect_load_errors<T, E: std::fmt::Display>(r: Result<T, Vec<E>>, expected: &[&str]) {
    let errs = match r {
        Ok(_) => panic!(
            "fixture loaded CLEAN, but this call site declares it must fail with {expected:?} \
             — route it through `expect_loaded` instead"
        ),
        Err(errs) => errs.iter().map(|e| e.to_string()).collect::<Vec<_>>(),
    };
    assert_eq!(
        errs.len(),
        expected.len(),
        "expected {} load error(s), got {}: {errs:#?}",
        expected.len(),
        errs.len()
    );
    for (got, want) in errs.iter().zip(expected) {
        assert!(
            got.contains(want),
            "expected a load error containing {want:?}, got {got:?}"
        );
    }
}

/// Load the stdlib + the given user source into a fresh KB. Panics with a
/// readable diagnostic on parse or load errors. Used across every eval
/// integration test; previously hand-copied in each file.
///
/// The name means the same thing in `anthill-smt-gen/tests/common` and
/// `anthill-cpp-gen/tests/common` — panic on a load error (WI-966). Reach for
/// the crate-local `*_lenient` twin, never a bare discard, when a fixture
/// deliberately carries a shape the loader rejects.
#[allow(dead_code)]
pub fn load_kb_with(source: &str) -> KnowledgeBase {
    expect_loaded(try_load_kb_with(source))
}

/// Same load as [`load_kb_with`] (full stdlib + Rust host bindings + `source`)
/// but returns the load errors instead of panicking, so a test can assert an
/// expected load-time (typer) error. The error strings are the rendered
/// `LoadError`s. Parse failures still panic (they are test-authoring bugs).
#[allow(dead_code)]
pub fn try_load_kb_with(source: &str) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_with_files(&[source])
}

/// WI-20260901-Q8NH5 — [`try_load_kb_with`] through the PARTIAL load path
/// (`LoadOptions { run_typer: false }`), returning that path's own verdict.
///
/// The peer of [`load_stdlib_kb_untyped`], and for the opposite question: that one EXPECTS
/// the partial load to succeed, because its callers drive the typer themselves. This one
/// asks WHICH REFUSALS the partial path produces, which is how a check's position relative
/// to `load_phase_inner`'s `run_typer` return is measured rather than read off the source.
/// Same corpus and same recipe as [`try_load_kb_with`], so a pair of calls varies the
/// OPTION and nothing else.
#[allow(dead_code)]
pub fn try_load_kb_untyped_with(source: &str) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_untyped_with_files(&[source])
}

/// [`try_load_kb_untyped_with`] over SEPARATE files — a directory of sources read as
/// declarations, for a census that asks what is declared and not whether it types.
#[allow(dead_code)]
pub fn try_load_kb_untyped_with_files(sources: &[&str]) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_named_prepared_with(
        sources,
        None,
        load::LoadOptions {
            run_typer: false,
            ..Default::default()
        },
        NO_HOOK,
    )
    .map(|(kb, _)| kb)
}

/// WI-1122 — [`try_load_kb_with`] with a hook that runs on the FRESH KB before
/// `load_all`, for the embedder seams that must be mounted before load
/// (`register_host_fn`, `register_extent_owner`). Registering after the load would not
/// exercise the documented ordering: load itself builds interpreters (a `@[simp]` macro
/// fire crosses `run_in_bridge_interp`), and `register_host_fn` now REFUSES a late
/// entry, so a test that registered afterwards would not load at all.
#[allow(dead_code)]
pub fn try_load_kb_prepared(
    source: &str,
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_prepared_files(&[source], prepare)
}

/// Like [`try_load_kb_with`] but loads MULTIPLE user source strings as SEPARATE
/// files (each its own `ParsedFile`) alongside the stdlib — for asserting
/// cross-file load behavior, e.g. WI-321 cross-file mutual structural recursion
/// (two files whose entities reference each other's sorts must both load).
#[allow(dead_code)]
pub fn try_load_kb_with_files(sources: &[&str]) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_named_prepared(sources, None, NO_HOOK)
}

/// [`try_load_kb_prepared`] over several sources: parse each as its own file, build a
/// FRESH KB, run `prepare` on it, then load it. The same recipe body as the ordinary
/// call sites end in ([`run_switched_recipe`]), so a change to the load pipeline (a
/// different resolver, an added pass) cannot reach those while leaving the prepared-KB
/// tests on an older one — but NOT on the shared base, by what a hook is: the base's
/// stdlib is loaded already, and there is no "before" left to run in ([`Selected`]).
#[allow(dead_code)]
pub fn try_load_kb_prepared_files(
    sources: &[&str],
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_named_prepared(sources, None, Some(prepare))
}

/// The one recipe, with the file NAMES optional — see [`try_load_kb_with_named_files`]
/// for why a test ever needs them. `names`, when given, is parallel to `sources`.
#[allow(dead_code)]
fn try_load_kb_named_prepared(
    sources: &[&str],
    names: Option<&[&str]>,
    prepare: Option<impl FnOnce(&mut KnowledgeBase)>,
) -> Result<KnowledgeBase, Vec<String>> {
    try_load_kb_named_prepared_with(sources, names, load::LoadOptions::default(), prepare)
        .map(|(kb, _)| kb)
}

/// [`try_load_kb_named_prepared`] with explicit [`load::LoadOptions`]. The recipe stays
/// ONE function for the reason stated above — the option is a parameter of it, never a
/// second copy that a pipeline change could leave behind.
///
/// WI-20261006-SZKV7: which load it performs is the switch's ([`run_switched_recipe`]),
/// and it returns the loader's `LoadResult` beside the KB, which its callers drop and
/// [`recipe_control_load`] keeps.
fn try_load_kb_named_prepared_with(
    sources: &[&str],
    names: Option<&[&str]>,
    options: load::LoadOptions,
    prepare: Option<impl FnOnce(&mut KnowledgeBase)>,
) -> Result<(KnowledgeBase, load::LoadResult), Vec<String>> {
    let run = run_switched_recipe(&user_files(sources, names), options, prepare);
    match run.result {
        Ok(result) => Ok((run.kb, result)),
        Err(errors) => Err(rendered_load_errors(errors)),
    }
}

/// FOR `wi_szkv7_two_step_load_test`'s CONTROL AND NOTHING ELSE: [`try_load_kb_with`] with
/// the recipe's own return value kept, so the control sees what every other helper ran.
///
/// Not a helper to build a test on. The `LoadResult` is the whole load's under
/// [`LoadRecipe::OneShot`] and the USER's call alone on the shared base and under
/// [`LoadRecipe::TwoStep`] — which is exactly what the control reads, and what would make any other test's `defined_sorts`,
/// `fact_rule_ids` or `warnings` assertion depend on the switch. A test that needs a
/// `LoadResult` pins its recipe by name: [`load_stdlib_kb_with_source`].
#[allow(dead_code)]
pub fn recipe_control_load(source: &str) -> Result<(KnowledgeBase, load::LoadResult), Vec<String>> {
    try_load_kb_named_prepared_with(&[source], None, load::LoadOptions::default(), NO_HOOK)
}

/// WI-20261006-SZKV7 — HOW a FRESH load hands the stdlib and the user's files to the
/// loader. Under both a test builds its own KB from nothing; the number of `load_all`
/// calls is the only thing that varies. These are the two recipes a test can NAME
/// ([`recipe_load`]); what a load that follows the switch gets is [`Selected`].
///
/// `TwoStep` exists as a CONTROL (`docs/design/test-infrastructure.md` §4 A3, §5.3).
/// Making a load pass frontier-driven, and loading the stdlib once per test binary, both
/// rest on `load_all(S ∪ U)` and `load_all(S); load_all(U)` giving a test the same
/// verdict — and a pass that skips an item it should have checked fails in SILENCE. So the
/// suite has to be runnable both ways before either is built, and a test that differs is
/// either an assertion on the recipe itself or a loader finding.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadRecipe {
    /// `load_all(stdlib ∪ user)` — the recipe of `ANTHILL_TEST_FRESH_LOAD=1`. It is how
    /// the standard library's OWN files are loaded together, and since
    /// WI-20261009-AN6CQ it is NOT how a program is: the product loads the library first
    /// and the program after it (`load::load_program`), which is the order of the other
    /// two recipes and of the shared base.
    OneShot,
    /// `load_all(stdlib)`, then `load_all(user)` into that same KB.
    TwoStep,
}

/// WI-059 — what the environment selects for a load that FOLLOWS THE SWITCH.
///
/// The default is the shared base: the stdlib is loaded ONCE per test binary and a test
/// starts from a deep copy of it ([`SendableKb`], `KnowledgeBase::deep_clone`), into
/// which its own files are loaded. That is [`LoadRecipe::TwoStep`] with the first call
/// made once for everybody, so the two must agree for every test — and it is the order
/// the product loads a program in (`load::load_program`, WI-20261009-AN6CQ).
///
/// NOT A [`LoadRecipe`], and the split is what keeps two things from being written at
/// all: a test cannot NAME the shared base for a load that has a hook, and the fresh
/// recipe's body has no arm for a KB it did not build. The base is the stdlib as the
/// default options load it into a KB nothing was done to first; a load that asks for a
/// hook before the stdlib's load, or for other options, is not that load, and
/// [`run_switched_recipe`] gives it a fresh KB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Selected {
    SharedBase,
    Fresh(LoadRecipe),
}

/// `ANTHILL_TEST_FRESH_LOAD=1` selects [`LoadRecipe::OneShot`] for every load of the test
/// binary that follows the switch, and `ANTHILL_TEST_TWO_STEP_LOAD=1` selects
/// [`LoadRecipe::TwoStep`]. `scripts/test.sh` validates both and writes the selection
/// into the run's log; the control writes there what it OBSERVED.
const TWO_STEP_LOAD_ENV: &str = "ANTHILL_TEST_TWO_STEP_LOAD";
const FRESH_LOAD_ENV: &str = "ANTHILL_TEST_FRESH_LOAD";

impl Selected {
    /// What the environment selects: the shared base with neither variable set, and the
    /// recipe a variable names when it is `1`. Unset, empty and `0` are the three
    /// `scripts/test.sh` also reads as "off". Any other value is REFUSED, and so are
    /// both at once, because a run that misspelt one would otherwise report "green
    /// under two-step" having measured another recipe.
    ///
    /// Read at every load and NOT cached: a `LazyLock` whose initializer panics is
    /// poisoned, so only the first test would name the bad value and the thousands after
    /// it would fail on the poison (/code-review).
    fn from_env() -> Self {
        let set = |name: &str| match std::env::var(name).as_deref() {
            Err(std::env::VarError::NotPresent) | Ok("") | Ok("0") => false,
            Ok("1") => true,
            other => panic!("{name}={other:?}: expected 0 or 1"),
        };
        match (set(FRESH_LOAD_ENV), set(TWO_STEP_LOAD_ENV)) {
            (false, false) => Selected::SharedBase,
            (true, false) => Selected::Fresh(LoadRecipe::OneShot),
            (false, true) => Selected::Fresh(LoadRecipe::TwoStep),
            (true, true) => panic!(
                "{FRESH_LOAD_ENV}=1 and {TWO_STEP_LOAD_ENV}=1: each names a recipe, set one"
            ),
        }
    }
}

/// "No hook before the load" — what lets a load start from the shared base. A closure
/// that does nothing is NOT this: the recipe cannot see inside one, and treats every
/// hook as one that needs the KB fresh. So a helper that takes a hook is a way OUT of
/// the default recipe, and `wi_rah0z_one_recipe_test` lists every test file that calls
/// one, with its reason.
const NO_HOOK: Option<fn(&mut KnowledgeBase)> = None;

thread_local! {
    /// How many times the recipe handed the stdlib's files to the loader ON THIS THREAD.
    static STDLIB_LOADS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times the recipe has loaded the stdlib on the calling thread — what tells a
/// load that started from the shared base (none) from one that built its own KB (one).
/// For `wi_szkv7_two_step_load_test`'s control.
#[allow(dead_code)]
pub fn stdlib_loads_by_this_thread() -> usize {
    STDLIB_LOADS.with(|n| n.get())
}

/// How many times THIS PROCESS has LOADED THE STDLIB to build the shared base: 0 before
/// any load asked for it, and 1 for ever after, however many copies the pool holds. For
/// the same control — a base that was per-thread would count one a test, and a pool
/// that loaded each of its bases would count one a base.
#[allow(dead_code)]
pub fn shared_base_builds() -> usize {
    SHARED_BASE_BUILDS.load(std::sync::atomic::Ordering::Relaxed)
}

static SHARED_BASE_BUILDS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// HOW MANY COPIES of the loaded stdlib a test binary holds, each behind its own lock
/// (WI-20261010-ANK4X).
///
/// SIZED BY MEASUREMENT (2026-10-10; `provider-index-2026-10-10.txt` under
/// `docs/measurements/test-infrastructure/`): `wi_tests` on twelve threads, the gate's
/// build, traced, once for each size — 9 554 copies a run:
///
/// ```text
///   bases   wait for a base, a copy: mean   median    p90     p99    the run's waits
///     1                           9.22 ms    6.48    23.10   47.35    88.1 thread-s
///     2                           2.39       0.00     9.16   26.22    22.8
///     3                           0.74       0.00     0.07   14.72     7.1
///     4                           0.30       0.00     0.00   10.95     2.9
///     6                           0.07       0.00     0.00    0.00     0.7
/// ```
///
/// The copies are asked for at 0.73–0.76 of one base's capacity in every one of those
/// runs (57.6 a second against a 12.7 ms copy in the first), so the column is the pool's
/// doing and not the machine's — which throttled as the runs went, and makes their wall
/// times no measurement of anything. SIX, and not the three or four that already take
/// nine tenths of the wait: each pass taken out of a later load raises the asking rate,
/// and with no later-load time at all `wi_tests` would ask for 2.8 bases' worth
/// (9 555 copies in 43 s, design doc §2.4), which four bases serve seven tenths busy and
/// six under half. A base is 10.6 MB and 14 ms to make (a run of one test, pools of 1 to
/// 24), so six cost a binary 50 MB and a tenth of a second. Sized on TWELVE threads: the
/// asking rate scales with the thread count, and a machine with many more should have
/// the `wait` column re-taken ([`shared_base_instance`] prints it).
const SHARED_BASE_POOL: usize = 6;

/// THE LOADED STDLIB OF THIS TEST BINARY (WI-059), built by the first load that asks for
/// it: the recipe's own one-shot load of the stdlib alone — ONE load, counted by
/// [`shared_base_builds`] — and then [`SHARED_BASE_POOL`] deep copies of it, each a
/// [`SendableKb`] behind its own lock. A test takes [`shared_base_instance`].
///
/// A POOL, where there was one base (WI-20261010-ANK4X). A test's copy is made under a
/// base's lock, and with one base the copies of a whole binary are made one at a time:
/// measured over a gate before this (`docs/design/test-infrastructure.md` §5.1), a copy
/// beside eleven busy threads is 12.2–12.5 ms, so one lock gives 80–82 a second, and
/// `wi_tests` asked for 40–42 — the lock half busy, a copy waiting 6–7 ms for it on
/// average, and the binary unable to finish in under the 116–119 s its 9 553 copies take
/// one at a time, whatever a load costs. Every pass taken out of a later load raises the
/// asking rate toward that floor.
///
/// The initializer NEVER PANICS — a refused load, a refused copy and a panic inside
/// either are all kept as the `Err` they are. One that panicked would poison the
/// `LazyLock`: the first test would say why and the thousands after it would fail on
/// the poison, where before this each test made its own load and reported its own.
static SHARED_BASES: std::sync::LazyLock<Result<Vec<std::sync::Mutex<SendableKb>>, String>> =
    std::sync::LazyLock::new(|| {
        let built = std::panic::catch_unwind(|| {
            // COUNTED AS LOADS, off the recipe's own counter, and not as runs of this
            // initializer: a pool that loaded the stdlib for each of its bases would
            // pass every test and give back what the shared base is for, and it is the
            // control's `shared_base_builds() == 1` that says it did not.
            let loads_before = stdlib_loads_by_this_thread();
            let bases = build_shared_bases();
            SHARED_BASE_BUILDS.fetch_add(
                stdlib_loads_by_this_thread() - loads_before,
                std::sync::atomic::Ordering::Relaxed,
            );
            bases
        });
        built.unwrap_or_else(|panic| {
            let said = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("(a panic that carried no message)");
            Err(format!("loading the stdlib for the shared base panicked: {said}"))
        })
    });

/// The body of [`SHARED_BASES`]: the stdlib loaded ONCE, and the pool copied from that
/// one loaded KB. Each base is a `deep_clone` of its own, so no two of them share an
/// `Rc` — which is what lets each stand behind a lock of its own and be read on
/// different threads at once ([`SendableKb`]'s claim, made of each).
fn build_shared_bases() -> Result<Vec<std::sync::Mutex<SendableKb>>, String> {
    let run = run_recipe(&[], load::LoadOptions::default(), LoadRecipe::OneShot, NO_HOOK);
    if let Err(errors) = run.result {
        return Err(format!(
            "the stdlib does not load:\n{}",
            rendered_load_errors(errors).join("\n")
        ));
    }
    // The base is SEALED — by `run_recipe`, which seals the library's part of every load
    // it makes (WI-20261009-4ZRTG) — and each copy is sealed as it is.
    (0..SHARED_BASE_POOL)
        .map(|_| SendableKb::copy_of(&run.kb).map(std::sync::Mutex::new))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|why| format!("the loaded stdlib cannot be copied: {why}"))
}

/// Where the next asker starts looking for a free base: each starts one further on, so
/// the askers of a busy moment spread over the pool instead of all trying the first.
static NEXT_SHARED_BASE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A KB holding the stdlib and nothing else, the caller's own: a deep copy of one of
/// [`SHARED_BASES`], made under that base's lock. The first base found FREE, looking
/// from the asker's turn; with none free, the asker waits for the one at its turn.
///
/// Under the loader's trace switch (`ANTHILL_LOAD_TIMING=1`) it says what the copy cost:
///
/// ```text
/// [load_timing] base_copy wait=<duration> copy=<duration>
/// ```
///
/// `wait` from asking to holding a base's lock, `copy` the deep copy made under it. This
/// is the line the pool was sized by, and what says whether it still fits
/// (`docs/measurements/test-infrastructure/load_trace_report.py` reads it).
fn shared_base_instance() -> KnowledgeBase {
    use std::sync::{PoisonError, TryLockError};
    let bases = SHARED_BASES.as_ref().unwrap_or_else(|why| panic!("{why}"));
    let traced = std::env::var("ANTHILL_LOAD_TIMING").is_ok_and(|v| v == "1");
    let asked = std::time::Instant::now();
    let turn = NEXT_SHARED_BASE.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % bases.len();
    // A test that panicked while it held a lock was only READING the base.
    let free = (0..bases.len()).find_map(|step| match bases[(turn + step) % bases.len()].try_lock() {
        Ok(base) => Some(base),
        Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
        Err(TryLockError::WouldBlock) => None,
    });
    let base = free.unwrap_or_else(|| bases[turn].lock().unwrap_or_else(PoisonError::into_inner));
    let held = std::time::Instant::now();
    let kb = base.instance();
    let copied = held.elapsed();
    // The base is given back BEFORE the line is written: a trace that held it through
    // its own formatting would lengthen the wait it reports.
    drop(base);
    if traced {
        eprintln!(
            "[load_timing] base_copy wait={:?} copy={copied:?}",
            held.duration_since(asked),
        );
    }
    kb
}

/// Under the loader's own trace switch, say that a load is the recipe's and which one —
/// a traced run then counts the loads that came through here against the loader's
/// `load_with_visited x N` lines, which every load prints
/// (`docs/design/test-infrastructure.md` §10). ONE spelling, for the three places that
/// print it.
fn trace_recipe_load(recipe: &str, user_files: usize) {
    if std::env::var("ANTHILL_LOAD_TIMING").is_ok_and(|v| v == "1") {
        eprintln!("[load_timing] recipe_load {recipe} user_files={user_files}");
    }
}

/// One file of a test's OWN, as the recipe is handed it beside the stdlib.
///
/// WI-20261008-RAH0Z: the recipe took source TEXT only, which is why a test that loads a
/// directory beside the stdlib — an example, a testcase, anthill-todo's domain — built its
/// own load and stayed outside the switch.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug)]
pub enum UserFile<'a> {
    /// Source text with no path: a diagnostic that names its file renders `<file N>`.
    Text(&'a str),
    /// Source text that knows the path it would have on disk — `(name, text)`. See
    /// [`try_load_kb_with_named_files`] for why a test wants one.
    Named(&'a str, &'a str),
    /// A file on disk, read here, which knows its path. Reach for
    /// [`collect_anthill_files`] to take a whole directory: naming files literally means
    /// one added later is silently never loaded.
    Path(&'a std::path::Path),
}

impl UserFile<'_> {
    /// Parse failures panic: a fixture that does not parse is a test-authoring bug
    /// ([`parse_errs`] is for a test whose subject is the parse error).
    fn parsed(self) -> parse::ir::ParsedFile {
        match self {
            UserFile::Text(text) => parse::parse(text).expect("parse user source"),
            UserFile::Named(name, text) => parse::parse(text)
                .unwrap_or_else(|e| panic!("parse {name}: {e:?}"))
                .with_path(std::path::Path::new(name)),
            UserFile::Path(path) => read_parsed(path).with_path(path),
        }
    }
}

/// [`UserFile::Path`] for each of `paths` — a directory's worth, from
/// [`collect_anthill_files`].
#[allow(dead_code)]
pub fn user_paths(paths: &[PathBuf]) -> Vec<UserFile<'_>> {
    paths.iter().map(|p| UserFile::Path(p)).collect()
}

/// What ONE run of the recipe produced, with nothing thrown away.
struct RecipeRun {
    /// The KB the run left, whatever the verdict.
    kb: KnowledgeBase,
    /// The verdict of the call that was handed the user's files — the only call under
    /// [`LoadRecipe::OneShot`], the second under [`LoadRecipe::TwoStep`], the one made
    /// into a copy of the shared base — or the stdlib call's errors if that one was
    /// refused.
    result: Result<load::LoadResult, Vec<load::LoadError>>,
}

/// THE BODY OF A FRESH LOAD, with the [`LoadRecipe`] a parameter: parse each of the
/// user's files, build a fresh KB, run `prepare` on it, then load.
///
/// `prepare` runs before the FIRST load under both recipes, and both calls take the same
/// `options`. A stdlib that fails to load under `TwoStep` is returned as the error it is.
fn run_recipe(
    user: &[UserFile<'_>],
    options: load::LoadOptions,
    recipe: LoadRecipe,
    prepare: Option<impl FnOnce(&mut KnowledgeBase)>,
) -> RecipeRun {
    trace_recipe_load(&format!("{recipe:?}"), user.len());
    let user: Vec<_> = user.iter().map(|f| f.parsed()).collect();
    let stdlib_refs: Vec<&parse::ir::ParsedFile> = STDLIB_PARSED.iter().collect();
    let user_refs: Vec<&parse::ir::ParsedFile> = user.iter().collect();
    let mut kb = KnowledgeBase::new();
    if let Some(prepare) = prepare {
        prepare(&mut kb);
    }
    STDLIB_LOADS.with(|n| n.set(n.get() + 1));
    // WI-20261009-4ZRTG — THE LIBRARY IS SEALED under every recipe, and ONLY the
    // library: a later load into the KB handed back (`load_in_a_later_call`) may not
    // declare one of the stdlib's operations or types again, and may declare the test's
    // own. The same under all three, or a test with a later load of its own would get
    // one verdict from the gate and another from a control run.
    let result = match recipe {
        LoadRecipe::OneShot => {
            let stdlib_files = stdlib_refs.len();
            let first_source = kb.source_count();
            let all = [stdlib_refs, user_refs].concat();
            let result = load::load_all_with(&mut kb, &all, &NullResolver, options);
            if result.is_ok() {
                // One call holds both, so the seal is told which sources are the
                // library's: the first `stdlib_files` this load registered.
                load::seal_declarations_of(&mut kb, first_source, stdlib_files);
            }
            result
        }
        LoadRecipe::TwoStep => {
            match load::load_all_with(&mut kb, &stdlib_refs, &NullResolver, options) {
                Ok(_) => {
                    load::seal_declarations(&mut kb);
                    load::load_all_with(&mut kb, &user_refs, &NullResolver, options)
                }
                Err(errors) => Err(errors),
            }
        }
    };
    RecipeRun { kb, result }
}

/// WI-059 — THE BODY OF A LOAD ON THE SHARED BASE: a copy of the binary's one loaded
/// stdlib, and the user's files loaded into it with the default options. The result is
/// the USER's call's, as it is under [`LoadRecipe::TwoStep`].
fn run_on_shared_base(user: &[UserFile<'_>]) -> RecipeRun {
    trace_recipe_load("SharedBase", user.len());
    let user: Vec<_> = user.iter().map(|f| f.parsed()).collect();
    let user_refs: Vec<&parse::ir::ParsedFile> = user.iter().collect();
    let mut kb = shared_base_instance();
    let result = load::load_all_with(&mut kb, &user_refs, &NullResolver, load::LoadOptions::default());
    RecipeRun { kb, result }
}

/// A LOAD AS THE SWITCH SAYS — one of the TWO reads of [`Selected::from_env`]; the other
/// is [`load_stdlib_kb`], the stdlib alone. Every helper that follows the switch with a
/// file of its own ends here, the `try_load_kb_*` family and the [`LoadOutcome`] one
/// alike, so `wi_szkv7_two_step_load_test::the_switch_selects_the_recipe_the_helpers_run`
/// is the control for all of them, and it reads `load_stdlib_kb` too: a read with no row
/// watching it would be a thing to get wrong in silence.
///
/// And the one place a load is taken OFF the shared base for what it asks ([`Selected`]):
/// a hook to run before the stdlib's load, or options other than the default, get the
/// fresh one-shot load. Which helpers those are is said at each —
/// [`try_load_kb_prepared`] and its `_files`, [`load_outcome_files_prepared`], the
/// `*_untyped` ones — and a test file that calls one is on
/// `wi_rah0z_one_recipe_test`'s list.
fn run_switched_recipe(
    user: &[UserFile<'_>],
    options: load::LoadOptions,
    prepare: Option<impl FnOnce(&mut KnowledgeBase)>,
) -> RecipeRun {
    match Selected::from_env() {
        Selected::SharedBase if prepare.is_none() && options == load::LoadOptions::default() => {
            run_on_shared_base(user)
        }
        Selected::SharedBase => run_recipe(user, options, LoadRecipe::OneShot, prepare),
        Selected::Fresh(recipe) => run_recipe(user, options, recipe, prepare),
    }
}

/// `sources` as the recipe takes them: [`UserFile::Named`] where `names` — parallel to
/// `sources` — gives one, [`UserFile::Text`] otherwise.
fn user_files<'a>(sources: &[&'a str], names: Option<&[&'a str]>) -> Vec<UserFile<'a>> {
    if let Some(names) = names {
        assert_eq!(names.len(), sources.len(), "one name per source");
    }
    sources
        .iter()
        .enumerate()
        .map(|(i, text)| match names {
            Some(names) => UserFile::Named(names[i], text),
            None => UserFile::Text(text),
        })
        .collect()
}

/// A FRESH load with its [`LoadRecipe`] NAMED. Returns the loader's own `LoadResult`
/// and `LoadError`s — under [`LoadRecipe::TwoStep`] those of the USER's call, which is
/// what makes the recipe observable (see `wi_szkv7_two_step_load_test`). `names`, when
/// given, is parallel to `sources`.
///
/// NAMING THE RECIPE HERE TAKES A TEST OUT OF THE SWITCH'S REACH AND OFF THE SHARED BASE,
/// so it is for the control and for a test that is pinned to one recipe ON PURPOSE, with
/// the reason at its site (a fixture that by the language's rule belongs in the stdlib's
/// own load; an instrument that counts the loads made on the test's own thread). It is
/// not the way to get typed `LoadError`s out of an ordinary load — `OneShot` written
/// here runs one-shot whatever the switches say, and says nothing. That is
/// [`load_outcome`].
#[allow(dead_code)]
pub fn recipe_load(
    sources: &[&str],
    names: Option<&[&str]>,
    options: load::LoadOptions,
    recipe: LoadRecipe,
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> Result<(KnowledgeBase, load::LoadResult), Vec<load::LoadError>> {
    recipe_load_files(&user_files(sources, names), options, recipe, prepare)
}

/// [`recipe_load`] with the KB the load left beside its verdict ([`LoadOutcome`]) — for a test
/// PINNED to one recipe whose load is refused on purpose and whose KB it reads on: a later
/// load over a refused earlier one, which holds the earlier load's sorts as a clean one does.
#[allow(dead_code)]
pub fn recipe_outcome(
    sources: &[&str],
    names: Option<&[&str]>,
    options: load::LoadOptions,
    recipe: LoadRecipe,
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> LoadOutcome {
    load_outcome_of(run_recipe(&user_files(sources, names), options, recipe, Some(prepare)))
}

/// [`recipe_load`] over [`UserFile`]s — for a test PINNED to one recipe, with the reason
/// at its site, whose files are on disk.
#[allow(dead_code)]
pub fn recipe_load_files(
    user: &[UserFile<'_>],
    options: load::LoadOptions,
    recipe: LoadRecipe,
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> Result<(KnowledgeBase, load::LoadResult), Vec<load::LoadError>> {
    let run = run_recipe(user, options, recipe, Some(prepare));
    run.result.map(|result| (run.kb, result))
}

/// WI-20261008-RAH0Z — what a load through the one recipe left, with NOTHING thrown
/// away: the KB whatever the verdict, and the loader's own verdict.
///
/// The `try_load_kb_*` helpers return a KB or rendered errors. A test that wants more —
/// the loader's `LoadError` values to match on, the warnings of a clean load, the KB a
/// REFUSED load left behind — used to build its own stdlib load to get it, which took it
/// out of the switch's reach ([`LoadRecipe`]); 174 files did. This is what they want,
/// from the recipe.
///
/// It carries the warnings and NOT the `LoadResult`: `defined_sorts`, `fact_rule_ids`
/// and `loaded_rules` are one CALL's, so they are the whole load's under
/// [`LoadRecipe::OneShot`] and the user's files' alone under [`LoadRecipe::TwoStep`] —
/// an assertion on one would depend on the switch. A test that reads them names its
/// recipe ([`load_stdlib_kb_with_source`]).
///
/// THE WARNINGS are those of the call that was handed the user's files. The one
/// producer today, the requires-shadow lint, sweeps the WHOLE KB at every load, so that
/// call reports a stdlib sort's shadow too and the list is the same under either
/// recipe. A warning raised per FILE for a stdlib file would be the stdlib call's, and
/// absent here under `TwoStep`; the stdlib loads with none
/// (`wi345_warnings_channel_test`).
///
/// THE HALVES ARE PRIVATE, so the KB cannot be taken and the verdict dropped by a field
/// access — the discard WI-966 forbids, in a spelling its guard would not see. Every
/// accessor that hands out the KB hands the verdict over with it. There is no lenient
/// one: the two helpers that discarded the verdict when this type was written
/// (`wi210_dispatch_test`, `wi221_defer_to_requirement_test`) were given a named
/// discard that PRINTED what it tolerated, and it printed thirty-five errors of a
/// fixture nobody knew was refused.
#[allow(dead_code)]
pub struct LoadOutcome {
    /// The KB the load left — after a refusal too, as far as the loader got. Under
    /// `TwoStep` a refused user call leaves the stdlib fully loaded beside it.
    kb: KnowledgeBase,
    /// The warnings of a clean load, or the errors of a refused one.
    verdict: Result<Vec<load::LoadWarning>, Vec<load::LoadError>>,
}

#[allow(dead_code)]
impl LoadOutcome {
    /// The loader's errors, and no KB — empty when the load was clean.
    pub fn errors(self) -> Vec<load::LoadError> {
        self.verdict.err().unwrap_or_default()
    }

    /// The KB whatever the verdict, beside the loader's errors — empty when clean.
    pub fn kb_and_errors(self) -> (KnowledgeBase, Vec<load::LoadError>) {
        (self.kb, self.verdict.err().unwrap_or_default())
    }

    /// The KB whatever the verdict, beside the verdict itself: a clean load's warnings,
    /// or a refused one's errors.
    pub fn into_parts(
        self,
    ) -> (
        KnowledgeBase,
        Result<Vec<load::LoadWarning>, Vec<load::LoadError>>,
    ) {
        (self.kb, self.verdict)
    }

    /// The KB of a clean load, or the loader's errors.
    pub fn into_result(self) -> Result<KnowledgeBase, Vec<load::LoadError>> {
        self.verdict.map(|_| self.kb)
    }

    /// The rendered warnings of a clean load, or the rendered errors of a refused one.
    pub fn rendered_warnings(self) -> Result<Vec<String>, Vec<String>> {
        match self.verdict {
            Ok(warnings) => Ok(warnings.iter().map(|w| w.to_string()).collect()),
            Err(errors) => Err(rendered_load_errors(errors)),
        }
    }
}

/// The stdlib and `user` through the one recipe, as [`Selected::from_env`] says —
/// see [`LoadOutcome`].
#[allow(dead_code)]
pub fn load_outcome_files(user: &[UserFile<'_>]) -> LoadOutcome {
    load_outcome_of(run_switched_recipe(user, load::LoadOptions::default(), NO_HOOK))
}

/// [`load_outcome_files`] with a hook that runs on the FRESH KB before the first load
/// ([`try_load_kb_prepared`] says what needs that). NOT ON THE SHARED BASE, by what it
/// is: the base's stdlib is loaded already, so there is no "before" left to run in
/// ([`Selected`]).
#[allow(dead_code)]
pub fn load_outcome_files_prepared(
    user: &[UserFile<'_>],
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> LoadOutcome {
    load_outcome_of(run_switched_recipe(user, load::LoadOptions::default(), Some(prepare)))
}

fn load_outcome_of(run: RecipeRun) -> LoadOutcome {
    LoadOutcome {
        kb: run.kb,
        verdict: run.result.map(|result| result.warnings),
    }
}

/// [`load_outcome_files`] for ONE source text — the stdlib plus `source`.
#[allow(dead_code)]
pub fn load_outcome(source: &str) -> LoadOutcome {
    load_outcome_files(&[UserFile::Text(source)])
}

/// A fact's head as the term it is, on whichever carrier it rides. A test that reads what
/// a fact SAYS walks this, and asserts nothing about how the fact is stored.
#[allow(dead_code)]
pub fn fact_as_term(kb: &mut KnowledgeBase, id: anthill_core::kb::RuleId) -> anthill_core::kb::term::TermId {
    let head = kb.rule_head_value(id).clone();
    type_as_term(kb, &head)
}

/// A type — or any structural value — as its term, on whichever carrier it rides.
#[allow(dead_code)]
pub fn type_as_term(
    kb: &mut KnowledgeBase,
    ty: &anthill_core::eval::Value,
) -> anthill_core::kb::term::TermId {
    anthill_core::kb::node_occurrence::value_to_term(kb, ty)
        .unwrap_or_else(|e| panic!("a value with no term form: {e:?}"))
}

/// A type printed in surface syntax, on whichever carrier it rides.
#[allow(dead_code)]
pub fn print_type(kb: &KnowledgeBase, ty: &anthill_core::eval::Value) -> String {
    use anthill_core::eval::Value;
    use anthill_core::persistence::print::TermPrinter;
    match ty {
        Value::Term { id, .. } => TermPrinter::new(kb).print_term(*id),
        Value::Node(occ) => TermPrinter::new(kb).print_occurrence(occ),
        other => panic!("a type on a carrier the printer has no entry for: {other:?}"),
    }
}

/// The stdlib plus `user`, loaded clean: the KB, or a panic that names the errors.
/// [`load_kb_with`] for files on disk.
#[allow(dead_code)]
pub fn load_kb_with_user_files(user: &[UserFile<'_>]) -> KnowledgeBase {
    expect_loaded(load_outcome_files(user).into_result())
}

/// WI-20261006-SZKV7 — `source` loaded into `kb` in a `load_all` of its OWN: the LATER
/// call of a staged load, made by name. For a test whose subject is what a later load
/// may do to an earlier one — it must make that call whatever the switch says, so it
/// cannot go through a helper that makes one call or two by [`Selected::from_env`].
#[allow(dead_code)]
pub fn load_in_a_later_call(
    kb: &mut KnowledgeBase,
    source: &str,
    options: load::LoadOptions,
) -> Result<load::LoadResult, Vec<load::LoadError>> {
    let parsed = parse::parse(source).expect("parse the later call's source");
    load::load_all_with(kb, &[&parsed], &NullResolver, options)
}

/// The loader's errors as the strings a test asserts on — `LoadError`'s `Display`, which
/// is what the `try_load_kb_*` helpers return.
#[allow(dead_code)]
pub fn rendered_load_errors(errors: Vec<load::LoadError>) -> Vec<String> {
    errors.iter().map(|e| e.to_string()).collect()
}

/// Load the stdlib plus each `(name, source)` as a file that KNOWS ITS PATH.
///
/// [`try_load_kb_with_files`]'s sources are path-less, so a diagnostic that NAMES the
/// files it spans — 061's multi-file predicate refusal — renders `<file 0>` for every
/// one of them and a test cannot tell which file it meant. This sets `ParsedFile::path`
/// so the message carries the names the author would see.
///
/// Goes through [`try_load_kb_prepared_files`]' body, NOT a second copy of the load
/// recipe: that function's own comment says why (one recipe, so a change to the pipeline
/// cannot leave some call sites on an older one), and a duplicate here would also have
/// silently dropped the `prepare` hook. Found by /code-review.
#[allow(dead_code)]
pub fn try_load_kb_with_named_files(files: &[(&str, &str)]) -> Result<KnowledgeBase, Vec<String>> {
    let (names, sources): (Vec<&str>, Vec<&str>) = files.iter().copied().unzip();
    try_load_kb_named_prepared(&sources, Some(&names), NO_HOOK)
}

/// The messages of a source that must NOT parse — for a rule enforced at
/// parse/convert rather than at load, where `try_load_kb_with` would panic
/// instead of returning the diagnostic. Panics if the source parses clean, since
/// a fixture that no longer trips the rule is a test-authoring bug.
///
/// Shared because the checks that report here have multiplied: the projection
/// well-formedness rules (`validate_projection_labels`, WI-639) and the tuple
/// component-label distinctness rule (`check_label_unique`, WI-805),
/// whose fixtures live in four suites. Assert on the returned messages; the
/// panic here only says the source parsed at all.
#[allow(dead_code)]
pub fn parse_errs(src: &str) -> Vec<String> {
    match parse::parse(src) {
        Ok(_) => panic!("expected a parse error, but the source parsed clean"),
        Err(errs) => errs.iter().map(|e| e.message.clone()).collect(),
    }
}

/// The control twin of [`parse_errs`]: a source that MUST parse. Panics with the
/// diagnostics if it does not, so a guard that over-fires names what it caught
/// rather than failing as a bare `false`.
#[allow(dead_code)]
pub fn parses_clean(src: &str) {
    if let Err(errs) = parse::parse(src) {
        panic!("expected a clean parse; got: {errs:?}");
    }
}

/// A refusal control that asserts only "something failed" measures nothing: a fixture typo
/// or an unrelated future change keeps it green while the behaviour it names rots. This
/// takes the token(s) that DISTINGUISH the right refusal from the wrong acceptance — the
/// string the corresponding back-out makes disappear.
///
/// Shared rather than per-file since WI-20260829-70XVH, whose rows are the second set to
/// need it: a control's whole value is that its token is the one a back-out removes, and two
/// copies of the assertion would let two files drift on what "refused" is allowed to mean.
#[track_caller]
#[allow(dead_code)]
/// Is `e` one of the refusals the standard library gets loaded without its host binding
/// layer: a `@[host_implemented]` claim no binding block supplies, or a comparison or an
/// equality at a carrier whose order and equality are provisions of that layer (`Int64`,
/// `String`, `BigInt`, and `Bool`, whose `=` `HashSet.keep` asks since WI-20260926-QCJ0B). Since WI-20260909-SM910 a comparison is its carrier's member, and since
/// WI-20261105-CBRD2 an equality is, so the library's own `PartialOrd.gt` and `=` at `Int64`
/// read the `PartialOrd[T = Int64]` and `PartialEq[T = Int64]` the layer provides; and since
/// WI-20261109-5VM2G a host operation's guard is typed, so `BigInt.div`'s `eq(b, 0n)` reads
/// the `PartialEq[T = BigInt]` it provides. And since WI-20260926-QCJ0B a library body calls
/// a host operation the layer realizes (`HashSet.empty`'s `Map.empty()`): without the layer
/// nothing runs it, which is a refusal of the same cause where `errs`, the load's whole list,
/// holds the unsupplied claim of that very operation. And since WI-20260929-05ZQE the
/// arithmetic operators are asked as a comparison is: a resolver builtin answers no carrier
/// that provides the spec by no route, so the library's `add(1, length(xs))` at `Int64` and
/// geometry's `a.x + b.x` at `Float` read the `Additive` the layer provides.
#[allow(dead_code)]
pub fn a_binding_less_stdlib_refusal(e: &str, errs: &[String]) -> bool {
    let at_a_host_carrier = [
        "anthill.prelude.Int64",
        "anthill.prelude.String",
        "anthill.prelude.BigInt",
        "anthill.prelude.Bool",
        "anthill.prelude.Float",
    ]
    .iter()
    .any(|carrier| e.contains(&format!("[T = {carrier}]`")) || e.contains(&format!("carrier `{carrier}`")));
    let of_a_comparison = [
        "anthill.prelude.PartialOrd.",
        "anthill.prelude.PartialEq.",
        "anthill.prelude.Additive.",
        "anthill.prelude.Multiplicative.",
        "anthill.prelude.Divisible.",
        "anthill.prelude.EuclideanDomain.",
    ]
    .iter()
    .any(|spec| e.contains(&format!("cannot be supplied for call to `{spec}")) || e.contains(&format!("type mismatch in {spec}")));
    let a_call_of_an_unsupplied_claim = e
        .split_once("got a call of `")
        .and_then(|(_, rest)| rest.split_once("` that nothing can run"))
        .is_some_and(|(op, _)| {
            errs.iter().any(|other| {
                other.contains(&format!("operation `{op}` is declared `@[host_implemented]`, but no binding block"))
            })
        });
    e.contains("is declared `@[host_implemented]`, but no binding block")
        || (at_a_host_carrier && of_a_comparison)
        || a_call_of_an_unsupplied_claim
}

/// The spec a standard-library key container requires of its key, by its last segment:
/// `Map` requires `Hash` (library proposal 001-map), `Set` and the others `Eq`.
#[allow(dead_code)]
pub fn key_spec_of(container: &str) -> &'static str {
    match container.rsplit('.').next() {
        Some("Map") => "Hash",
        _ => "Eq",
    }
}

/// `errs` without the refusals of an `=` at a relation: a `Relation` provides no `PartialEq`,
/// so comparing one is refused for that as well as for whatever else the comparison holds
/// (WI-20261105-CBRD2). For the rows whose subject is how a relation's NAME is read, written as
/// an operand of `=`.
#[allow(dead_code)]
pub fn without_relation_equality(errs: Vec<String>) -> Vec<String> {
    errs.into_iter()
        .filter(|e| {
            !(e.contains("`anthill.prelude.Relation` provides no `anthill.prelude.PartialEq`")
                || e.contains("anthill.prelude.PartialEq[T = anthill.prelude.Relation"))
        })
        .collect()
}

pub fn assert_refused_naming(errs: &[String], tokens: &[&str], why: &str) {
    let joined = errs.join(" | ");
    assert!(
        !errs.is_empty(),
        "{why}: expected a refusal, got a clean load"
    );
    for t in tokens {
        assert!(
            joined.contains(t),
            "{why}: the refusal should name `{t}`, got:\n{joined}"
        );
    }
}

/// The loader's refusals of `source` — empty when it loads clean.
#[allow(dead_code)]
pub fn load_errors_of(source: &str) -> Vec<String> {
    try_load_kb_with(source).err().unwrap_or_default()
}

/// [`load_errors_of`] over SEPARATE files, each its own `ParsedFile`.
#[allow(dead_code)]
pub fn load_errors_of_files(sources: &[&str]) -> Vec<String> {
    try_load_kb_with_files(sources).err().unwrap_or_default()
}

/// [`load_errors_of`] with the loader's own `LoadError` values instead of their
/// rendering, for a test that matches on the variant or reads a span.
#[allow(dead_code)]
pub fn unrendered_load_errors_of(source: &str) -> Vec<load::LoadError> {
    load_outcome(source).errors()
}

/// Load `source` and call `entry`: its `Int64`, or WHY it did not load or run — the harness of
/// a row that runs a program and must see a refusal as its own `Err` rather than a panic
/// ([`interp_for`] panics on one). Standard eval builtins only.
#[allow(dead_code)]
pub fn run_int64(source: &str, entry: &str) -> Result<i64, String> {
    let kb = try_load_kb_with(source).map_err(|errs| errs.join("\n"))?;
    let mut interp = Interpreter::new(kb);
    eval::builtins::register_standard_builtins(&mut interp);
    match interp.call(entry, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(eval::Value::Int(v)) => Ok(v),
        other => Err(format!("`{entry}` did not run to an Int64: {other:?}")),
    }
}

/// Load stdlib + user source, construct an `Interpreter`, and register the
/// standard eval builtins. The one-liner every eval_mN_test file needs.
#[allow(dead_code)]
/// A store description of one of the standard library's file backends (`FileStore`,
/// `IndexedFileStore`) at `root` with a nullary `convention` (`flat`, `by_domain`), as
/// `FileStore(root: …, convention: flat())` builds it in anthill code — the value a host call
/// of a `Store` operation types at that backend, which anthill-stl's binding provides `Store`
/// for.
#[allow(dead_code)]
pub fn file_store_value(kb: &KnowledgeBase, backend: &str, root: &str, convention: &str) -> eval::Value {
    let functor = kb
        .try_resolve_symbol(&format!("anthill.persistence.filesystem.{backend}"))
        .unwrap_or_else(|| panic!("`{backend}` is a filesystem backend"));
    let flat = kb
        .try_resolve_symbol(&format!("anthill.persistence.filesystem.FileConvention.{convention}"))
        .unwrap_or_else(|| panic!("`FileConvention.{convention}`"));
    let field = |name: &str| kb.lookup_symbol(name).unwrap_or_else(|| panic!("the field `{name}`"));
    eval::Value::Entity {
        functor,
        pos: Vec::new().into(),
        named: vec![
            (field("root"), eval::Value::Str(root.to_string())),
            (
                field("convention"),
                eval::Value::Entity {
                    functor: flat,
                    pos: Vec::new().into(),
                    named: Vec::new().into(),
                },
            ),
        ]
        .into(),
    }
}

/// The type `List[T = <elem>]`, `elem` a sort's qualified name — what a host hands a list over
/// at where its elements' own types are not the list's (literals in a `List[T = Term]`).
#[allow(dead_code)]
pub fn list_type(kb: &mut KnowledgeBase, elem: &str) -> eval::Value {
    let list = kb.try_resolve_symbol("anthill.prelude.List").expect("`List`");
    let t = kb.try_resolve_symbol("anthill.prelude.List.T").expect("`List.T`");
    let elem = kb.try_resolve_symbol(elem).unwrap_or_else(|| panic!("the sort `{elem}`"));
    let (base, elem) = (kb.make_sort_ref(list), kb.make_sort_ref(elem));
    eval::Value::term(kb.make_parameterized_type(base, &[(t, elem)]))
}

/// The type `Cell[V = <elem>]`, `elem` a sort's qualified name — what a host hands a cell over
/// at, the cell's value carrying no type of its own.
#[allow(dead_code)]
pub fn cell_type(kb: &mut KnowledgeBase, elem: &str) -> eval::Value {
    let cell = kb.try_resolve_symbol("anthill.prelude.Cell").expect("`Cell`");
    let v = kb.try_resolve_symbol("anthill.prelude.Cell.V").expect("`Cell.V`");
    let elem = kb.try_resolve_symbol(elem).unwrap_or_else(|| panic!("the sort `{elem}`"));
    let (base, elem) = (kb.make_sort_ref(cell), kb.make_sort_ref(elem));
    eval::Value::term(kb.make_parameterized_type(base, &[(v, elem)]))
}

/// The type the sort `qn` names.
#[allow(dead_code)]
pub fn sort_type(kb: &mut KnowledgeBase, qn: &str) -> eval::Value {
    let sort = kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("the sort `{qn}`"));
    eval::Value::term(kb.make_sort_ref(sort))
}

/// The ambient KB value — what `kb()` answers — where a call takes a `KB`.
#[allow(dead_code)]
pub fn ambient_kb(kb: &KnowledgeBase) -> eval::Value {
    eval::Value::Entity {
        functor: kb.try_resolve_symbol("anthill.reflect.KB.kb").expect("`KB.kb`"),
        pos: Vec::new().into(),
        named: Vec::new().into(),
    }
}

/// `nil`, the empty list.
#[allow(dead_code)]
pub fn nil_value(kb: &KnowledgeBase) -> eval::Value {
    eval::Value::Entity {
        functor: kb.try_resolve_symbol("anthill.prelude.List.nil").expect("`List.nil`"),
        pos: Vec::new().into(),
        named: Vec::new().into(),
    }
}

/// The `Meta` a fact persisted with no entries is given — `Meta(entries: as_term(nil()))`, as
/// anthill-todo's store writes it.
#[allow(dead_code)]
pub fn no_meta(kb: &KnowledgeBase) -> eval::Value {
    eval::Value::Entity {
        functor: kb.try_resolve_symbol("anthill.prelude.Meta.Meta").expect("`Meta`"),
        pos: Vec::new().into(),
        named: vec![(kb.lookup_symbol("entries").expect("the field `entries`"), nil_value(kb))].into(),
    }
}

pub fn interp_for(source: &str) -> Interpreter {
    let kb = load_kb_with(source);
    let mut interp = Interpreter::new(kb);
    eval::builtins::register_standard_builtins(&mut interp);
    interp
}

/// Call `entry` on `interp`; the call must raise [`eval::EvalError::UnrunnableHostBinding`],
/// a `language rust` binding this runtime cannot run, reached at the call. The binding.
#[allow(dead_code)]
pub fn unrunnable_at_call(
    interp: &mut Interpreter,
    entry: &str,
    args: &[eval::Value],
) -> eval::UnrunnableHostBinding {
    match interp.call(entry, &anthill_core::eval::HostValue::all(args)).map(|h| h.value) {
        Err(eval::EvalError::UnrunnableHostBinding(binding)) => binding,
        other => panic!("`{entry}` must raise UnrunnableHostBinding at its call; got {other:?}"),
    }
}

/// [`interp_for`] over MULTIPLE user sources, each its own file — for an eval test
/// whose fixture is split into a shared declarations file plus a per-case consumer
/// (WI-329). Same recipe, same builtins; only the load helper differs, so an eval test
/// that needs the split cannot drift onto a different pipeline than the single-source
/// one.
#[allow(dead_code)]
pub fn interp_for_files(sources: &[&str]) -> Interpreter {
    let kb = expect_loaded(try_load_kb_with_files(sources));
    let mut interp = Interpreter::new(kb);
    eval::builtins::register_standard_builtins(&mut interp);
    interp
}

// ── Effect handler test helpers (M5) ─────────────────────────

/// Build a buffered Console handler and return `(buffer, handler)`.
/// Works for ConsoleOutput or ConsoleError — the caller registers the
/// handler against whichever effect sort it wants to capture.
#[allow(dead_code)]
pub fn buffered_console() -> (
    std::rc::Rc<std::cell::RefCell<String>>,
    anthill_core::eval::effects::EffectHandler,
) {
    let buf = std::rc::Rc::new(std::cell::RefCell::new(String::new()));
    let handler = anthill_core::eval::effects::buffered_console_handler(buf.clone());
    (buf, handler)
}

/// Build a scripted `ConsoleInput` handler from a list of lines and
/// return `(queue, handler)`. The queue holds any lines the program
/// didn't consume — useful for assertions.
#[allow(dead_code)]
pub fn scripted_console_input(
    lines: &[&str],
) -> (
    std::rc::Rc<std::cell::RefCell<std::collections::VecDeque<String>>>,
    anthill_core::eval::effects::EffectHandler,
) {
    let queue = std::rc::Rc::new(std::cell::RefCell::new(
        lines.iter().map(|s| s.to_string()).collect(),
    ));
    let handler = anthill_core::eval::effects::scripted_console_input_handler(queue.clone());
    (queue, handler)
}

/// The library KB (stdlib + the Rust host bindings, [`collect_stdlib_and_rust_bindings`])
/// the re-type suites build on: parse + `load_all` (which bootstraps — WI-967), with NO user
/// source. It was the stdlib ALONE until WI-20260922-BRT4Y, which made that load a refusal. WI-732 lifted this here
/// after finding six verbatim copies across the test tree (typing_test, incremental_load_test,
/// wi211, wi219, wi759, and its own) — a change to the load sequence otherwise has to land in
/// every one, and the copy that misses it fails as though the code under test were broken.
///
/// Distinct from [`try_load_kb_with`], which hands the stdlib AND a user source to the one
/// recipe — a copy of the shared base and one `load_all` of the user's file, unless the
/// switch names a fresh recipe ([`Selected`]) — and returns only errors. A caller needing the `LoadResult` (to type-check the user file's OWN sorts, then
/// RE-type-check to exercise the free-op sweep) needs the two steps split whatever the
/// switch says, which is what this and [`load_stdlib_kb_with_source`] provide.
///
/// Since WI-059 it is a COPY OF THE SHARED BASE and no load at all, unless the
/// environment names a fresh recipe ([`Selected::from_env`]).
#[allow(dead_code)]
pub fn load_stdlib_kb() -> KnowledgeBase {
    // The second of the two reads of the switch; [`run_switched_recipe`] has the first
    // and says which row watches both.
    match Selected::from_env() {
        Selected::SharedBase => {
            trace_recipe_load("SharedBase", 0);
            shared_base_instance()
        }
        // With no file of the user's there is one call to make under either. Sealed,
        // as the shared base is: `run_recipe` seals the library's part of every load.
        Selected::Fresh(_) => load_stdlib_kb_prepared(|_| {}).0,
    }
}

/// [`load_stdlib_kb`] with a hook on the fresh KB before the load, returning the stdlib
/// load's own `LoadResult` — for a test that re-types the stdlib itself
/// (`type_check_sorts(&mut kb, result.loaded())`) or reads the warnings it loaded with.
///
/// ONE `load_all` under either setting of the switch: with no user file there is no
/// second call to make, so this is the recipe's first and the `LoadResult` is the
/// stdlib's whatever [`Selected::from_env`] says. The parsed files are
/// [`STDLIB_PARSED`]'s (WI-20261008-RAH0Z; it re-read and re-parsed them at every call).
#[allow(dead_code)]
pub fn load_stdlib_kb_prepared(
    prepare: impl FnOnce(&mut KnowledgeBase),
) -> (KnowledgeBase, load::LoadResult) {
    expect_loaded(recipe_load_files(
        &[],
        load::LoadOptions::default(),
        LoadRecipe::OneShot,
        prepare,
    ))
}

/// The MIRROR IMAGE of [`load_stdlib_kb`]: the user sources with NO stdlib files —
/// `load_all` (which bootstraps — WI-967), nothing else. The configuration an EMBEDDER
/// uses, and the one where a name's implicit-prelude target may simply not exist
/// (WI-900).
///
/// Lifted here for the reason [`load_stdlib_kb`] records: verbatim copies of this exact
/// sequence had accumulated (`wi720_ctor_order_test`, `wi458_head_span_occurrence_test`),
/// and a change to the load sequence otherwise lands in one and not the others.
#[allow(dead_code)]
pub fn load_kb_bare(sources: &[&str]) -> KnowledgeBase {
    let parsed: Vec<_> = sources
        .iter()
        .map(|s| parse::parse(s).expect("parse source"))
        .collect();
    let refs: Vec<_> = parsed.iter().collect();
    let mut kb = KnowledgeBase::new();
    load::load_all(&mut kb, &refs, &NullResolver).unwrap_or_else(|errs| {
        for e in &errs {
            eprintln!("Load error: {e}");
        }
        panic!("load failed with {} errors", errs.len());
    });
    kb
}

/// [`load_stdlib_kb`] plus ONE user source, returning the `LoadResult` too — the split-step
/// form a re-type test needs (`type_check_sorts(&mut kb, result.loaded())`, then
/// `type_check_sorts(&mut kb, Loaded::nothing())`). Parse and load failures panic: both are test-authoring bugs here,
/// since a test asserting a LOAD error uses [`try_load_kb_with`] instead.
///
/// TWO CALLS BY NAME (WI-20261006-SZKV7): the `LoadResult` these tests read has to be
/// the USER's call alone whatever the switch says. Since WI-059 the first of the two is
/// [`load_stdlib_kb`] — a copy of the shared base, or the stdlib's own fresh load when
/// the environment names a fresh recipe — and the second is made here, as
/// [`load_stdlib_kb_untyped`] makes its own.
#[allow(dead_code)]
pub fn load_stdlib_kb_with_source(
    source: &str,
) -> (KnowledgeBase, anthill_core::kb::load::LoadResult) {
    let mut kb = load_stdlib_kb();
    let result = expect_loaded(load_in_a_later_call(
        &mut kb,
        source,
        load::LoadOptions::default(),
    ));
    (kb, result)
}

/// WI-20260901-Q68AK — [`load_stdlib_kb_with_source`] that STOPS BEFORE THE TYPER and
/// RETURNS the loader's verdict instead of expecting a clean load.
///
/// For a test that drives `type_check_sorts` itself — because its subject is what the
/// TYPER produces, or because its fixture is refused by a pass above the loader on
/// purpose. The retired `load::load` is what these reached for; it stopped far earlier
/// (before the sort-ops table, the provider indexes and the `Eq` derivation, `eq_derive::derive_conditional_eq`), so
/// a hand-driven typer ran on a half-built KB and could disagree with the pipeline's own
/// — WI-20260901-7ZZ1Z was a shipped test asserting a refusal that held only because the
/// equality derivation had not run. Stopping immediately before the typer removes that
/// whole class: the typer sees exactly the KB `load_all` would have handed it.
///
/// The verdict is EXPECTED, not returned: see the body for why a tolerant version made
/// every downstream emptiness assertion vacuous.
#[allow(dead_code)]
pub fn load_stdlib_kb_untyped(source: &str) -> (KnowledgeBase, anthill_core::kb::load::LoadResult) {
    let mut kb = load_stdlib_kb();
    let parsed = parse::parse(source).expect("parse failed");
    let options = load::LoadOptions {
        run_typer: false,
        ..Default::default()
    };
    // EXPECT, not tolerate. These fixtures are dirty for the TYPER, never for the
    // loader, so an error here is a real failure — and the tolerant version was
    // WORSE THAN A PANIC: on `Err` there is no `LoadResult`, so `defined_sorts`
    // would be `[]`, the caller's `type_check_sorts` would check NOTHING, and every
    // `errors.is_empty()` assertion downstream would pass VACUOUSLY over a KB that
    // never loaded. That is the exact class WI-966 exists to stop, wearing a
    // returned-verdict disguise (/code-review).
    let result = load::load_all_with(&mut kb, &[&parsed], &NullResolver, options)
        .expect("partial load (up to the typer) must succeed");
    (kb, result)
}
/// A `Symbol`-typed ARGUMENT for an anthill operation: the qualified name as a
/// `Term::Ref`, the shape reflect's `Symbol` sort carries (WI-632 by-reference).
///
/// Shared because two suites minted it privately and a fix to either — the panic text,
/// or the `Ref`/`Ident` canon of WI-511/WI-719 — would have landed in one of them
/// (WI-20260914-Z73FX, /code-review).
pub fn symbol_term(interp: &mut Interpreter, qn: &str) -> eval::Value {
    let sym = interp
        .kb()
        .try_resolve_symbol(qn)
        .unwrap_or_else(|| panic!("no symbol {qn}"));
    eval::Value::term(interp.kb_mut().alloc(anthill_core::kb::term::Term::Ref(sym)))
}


/// Solutions of the unary goal `qn(?r)`, as `(the reified `?r`, the solution is
/// definite)`.
///
/// THE POINT IS THAT DRIVING A RULE COSTS ONE LINE. A test speaks to the resolver
/// by BUILDING TERMS — intern a name, allocate a fresh var, wrap it, hand-assemble
/// the goal `Term::Fn`, resolve, reify out of the substitution — six steps to ask
/// one question, where `try_resolve_symbol(name).is_some()` is one and proves only
/// that the NAME exists. That asymmetry is why the cheap form spread, and the cheap
/// form is what keeps passing when the name resolves to something that answers
/// nothing (CLAUDE.md: a test for a capability must DRIVE the capability).
///
/// UNARY is not a limitation: write the hard part in anthill source as a wrapper
/// rule and drive that, so the plumbing stays fixed however complex the goal is —
///
/// ```ignore
/// rule add_x(?x) :- ancestor(alice, ?p), parent(?p, ?x)
/// ```
///
/// Raw `Value`s, not rendered strings: a caller that wants a number should assert
/// on one, and rendering is the caller's business.
#[allow(dead_code)]
pub fn query_unary(kb: &mut KnowledgeBase, qn: &str) -> Vec<(eval::Value, bool)> {
    try_query_unary(kb, qn).unwrap_or_else(|refused| panic!("query_unary: `{qn}(?r)` is refused: {refused}"))
}

/// [`query_unary`], the door's refusal returned rather than panicked on: what a row asserts
/// whose subject is that `qn(?r)` is refused where it is asked — a relation whose column holds a
/// type the bare `?r` leaves open, refused at the raw door as a file refuses it (077 S3.5c).
#[allow(dead_code)]
pub fn try_query_unary(
    kb: &mut KnowledgeBase,
    qn: &str,
) -> Result<Vec<(eval::Value, bool)>, anthill_core::kb::QueryRefused> {
    use anthill_core::kb::resolve::ResolveConfig;
    use anthill_core::kb::term::{Term, Var};
    use smallvec::SmallVec;

    let sym = kb
        .try_resolve_symbol(qn)
        .unwrap_or_else(|| panic!("query_unary: `{qn}` does not resolve"));
    let r_sym = kb.intern("r");
    let r_vid = kb.fresh_var(r_sym);
    let r_var = kb.alloc(Term::Var(Var::Global(r_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::from_elem(r_var, 1),
        named_args: SmallVec::new(),
    });
    // A goal built here, typed where it runs, as a written query is (077 S3.5c): a relation
    // whose column holds a type parameter is refused, as a file refuses `rel(?r)`, and the
    // row writes the type ([`pattern_unary`], `rel(?r: T)`).
    let sols = kb.resolve(&[goal], &ResolveConfig::default())?;
    Ok(sols
        .iter()
        .map(|sol| {
            // WI-20260904-EMVCB — READ THE ANSWER THE WAY A CONSUMER DOES.
            //
            // This used to be a bare `kb.reify(r_var, &sol.subst)`, which is a RAWER
            // read than any product consumer performs: `materialize_solution`'s
            // relation column, `Substitution.lookup`, and the CLI's query printer all
            // go through `answer_binding`, which folds a `Const` occurrence to the
            // scalar it denotes (an answer is a value; `Value::Node` is the ACCEPTING
            // carrier). Reading past that made this helper report `Node(Const(Int(2)))`
            // where every real consumer sees `Int(2)` — a measuring instrument that
            // disagrees with the thing measured, and the reason EMVCB's own headline
            // rows looked unfixed after the repair landed.
            //
            // `reify` stays the FALLBACK, so the UNBOUND case is untouched:
            // `answer_binding` answers `None` there, where `reify` yields the var's own
            // term. Only a BOUND answer changes, and only by folding a Const.
            let v = kb
                .answer_binding(r_vid, &sol.subst)
                .unwrap_or_else(|| kb.reify(r_var, &sol.subst));
            (v, sol.is_definite())
        })
        .collect())
}

/// [`query_unary`] over a goal WRITTEN as a query is, the type its relation's column leaves open
/// written on its variable (`rel(?r: List[T = Int64])`): typed where it is read, the answers at
/// its first argument, each paired with whether it is definite. A bare `rel(?r)` there is
/// refused, at the prompt and at a raw door alike (060.1 §9, 077 S3.5c), so a row over such a
/// relation writes the type here.
#[allow(dead_code)]
pub fn pattern_unary(kb: &mut KnowledgeBase, pattern: &str) -> Vec<(eval::Value, bool)> {
    use anthill_core::kb::resolve::ResolveConfig;
    let (query, r, first) = pattern_first_variable(kb, pattern);
    kb.resolve_typed(&query, &ResolveConfig::default())
        .iter()
        .map(|sol| {
            let v = kb
                .answer_binding(r, &sol.subst)
                .unwrap_or_else(|| kb.reify_value(&first, &sol.subst));
            (v, sol.is_definite())
        })
        .collect()
}

/// [`pattern_unary`]'s first `k` answers, pulled one at a time off the lazy stream, as
/// [`first_unary`] pulls them: for a relation with infinitely many answers.
#[allow(dead_code)]
pub fn first_pattern_unary(kb: &mut KnowledgeBase, pattern: &str, k: usize) -> Vec<(eval::Value, bool)> {
    use anthill_core::kb::resolve::ResolveConfig;
    let (query, r, first) = pattern_first_variable(kb, pattern);
    let mut stream = kb.resolve_lazy(&query, &ResolveConfig::default());
    let mut out = Vec::with_capacity(k);
    while out.len() < k {
        match stream.split_first(kb) {
            Ok(Some((sol, rest))) => {
                let v = kb
                    .answer_binding(r, &sol.subst)
                    .unwrap_or_else(|| kb.reify_value(&first, &sol.subst));
                out.push((v, sol.is_definite()));
                stream = rest;
            }
            Ok(None) => break,
            Err(failure) => panic!("first_pattern_unary: `{pattern}` did not end as an answer set: {failure}"),
        }
    }
    out
}

/// The typed query of `pattern`, the variable its goal's first argument is, and that argument
/// as written: what [`pattern_unary`] reads its answers at.
fn pattern_first_variable(
    kb: &mut KnowledgeBase,
    pattern: &str,
) -> (anthill_core::kb::TypedQuery, anthill_core::kb::term::VarId, eval::Value) {
    use anthill_core::kb::term::Var;
    use anthill_core::kb::term_view::TermView;
    let query = query_pattern_term(kb, pattern);
    // The goal the pattern writes: a typed variable adds its check (`domain(?r, T)`), a goal a
    // pass synthesized from the written one.
    let goal = (0..query.len())
        .filter_map(|i| query.occurrence(i))
        .find(|g| g.synthesized_by().is_none())
        .unwrap_or_else(|| panic!("`{pattern}` holds no written goal"))
        .clone();
    let written = load::query_goal_as_written(kb, &goal);
    let mut first = TermView::pos_arg(&written, kb, 0)
        .unwrap_or_else(|| panic!("`{pattern}` has no first argument"))
        .to_value();
    // A typed variable rides its mark, the variable and its type: the answer is the variable's.
    if first.index_var(kb).is_none() {
        if let anthill_core::kb::term_view::ViewHead::Functor { functor, .. } = TermView::head(&first, kb) {
            let marked = TermView::pos_arg(&first, kb, 0).map(|v| v.to_value());
            match marked {
                Some(var) if var.index_var(kb).is_some() => first = var,
                _ => panic!("`{pattern}`'s first argument is `{}`, no variable", kb.qualified_name_of(functor)),
            }
        }
    }
    let Some(Var::Global(r)) = first.index_var(kb) else {
        panic!("`{pattern}`'s first argument is no variable: {first:?}");
    };
    (query, r, first)
}

/// The FIRST `k` answers of `qn(?r)`, pulled one at a time off the resolver's LAZY stream
/// (`KnowledgeBase::resolve_lazy`), each paired with whether it is definite.
///
/// FOR A RELATION WITH INFINITELY MANY ANSWERS — a recursive type's domain, a generator of
/// skeletons. [`query_unary`] drains eagerly, so on such a relation it stops only where
/// the search hits its depth cap, and the rows it returns are a truncation, not an
/// answer: their count moves whenever a clause gains or loses a step. A prefix read
/// lazily is the answer's own first `k` rows, and the search never nears the cap.
///
/// A FAULT PANICS, naming it: a faulted search is neither rows nor the end of rows.
#[allow(dead_code)]
pub fn first_unary(kb: &mut KnowledgeBase, qn: &str, k: usize) -> Vec<(eval::Value, bool)> {
    use anthill_core::kb::resolve::ResolveConfig;
    use anthill_core::kb::term::{Term, Var};
    use smallvec::SmallVec;

    let sym = kb
        .try_resolve_symbol(qn)
        .unwrap_or_else(|| panic!("first_unary: `{qn}` does not resolve"));
    let r_sym = kb.intern("r");
    let r_vid = kb.fresh_var(r_sym);
    let r_var = kb.alloc(Term::Var(Var::Global(r_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::from_elem(r_var, 1),
        named_args: SmallVec::new(),
    });
    // Typed where it runs, as `query_unary`'s goal is (077 S3.5c).
    let query = kb
        .type_query(&[goal])
        .unwrap_or_else(|refused| panic!("first_unary: `{qn}(?r)` is refused: {refused}"));
    let mut stream = kb.resolve_lazy(&query, &ResolveConfig::default());
    let mut out = Vec::with_capacity(k);
    while out.len() < k {
        match stream.split_first(kb) {
            Ok(Some((sol, rest))) => {
                let v = kb
                    .answer_binding(r_vid, &sol.subst)
                    .unwrap_or_else(|| kb.reify(r_var, &sol.subst));
                out.push((v, sol.is_definite()));
                stream = rest;
            }
            Ok(None) => break,
            Err(failure) => panic!("first_unary: `{qn}` did not end as an answer set: {failure}"),
        }
    }
    out
}

/// [`query_unary`] KEEPING ONLY THE DEFINITE ANSWERS — what a test asserting that
/// something DECIDES must count.
///
/// WI-20260822-WZX6B. `query_unary` already carries definiteness in each pair's `bool`,
/// and callers were dropping it: `query_unary(..).len()` counts FLOUNDERED answers too,
/// and a floundered answer is a suspension — "I could not decide this" — which is the
/// one outcome that must never read as success. `Solution::is_definite`'s own doc
/// already says so ("a floundered solution must never be counted as a definite answer");
/// this is the ergonomic half, so the shortest thing to write is also the right one.
///
/// MEASURED, and it is not a corner: `=` is `PartialEq.eq`, a semantic equality TEST
/// that never binds (§8.3), so the common fixture idiom `rule p(?m) :- <goal>, ?m = 1`
/// SUSPENDS — `total = 1, definite = 0` — and four suites were asserting that 1 as a
/// decision, one of them a CONTROL whose message read "the control must answer, or
/// nothing below proves anything". Put the constant in the HEAD (`rule p(1) :- <goal>`)
/// and the same claim decides.
///
/// A test whose subject IS a residual should keep [`query_unary`] and assert the flag,
/// or count derivations and say at its site that that is what it is counting.
#[allow(dead_code)]
pub fn definite_unary(kb: &mut KnowledgeBase, qn: &str) -> Vec<eval::Value> {
    query_unary(kb, qn)
        .into_iter()
        .filter(|(_, definite)| *definite)
        .map(|(v, _)| v)
        .collect()
}

/// Every `SortProvidesInfo` fact as `(carrier qualified name, spec qualified
/// name)` — "who provides what", the question several suites ask of a loaded KB.
///
/// Lifted here (WI-931) rather than copied a fourth time: the same walk —
/// `rules_by_functor` → `is_fact` → `fact_head_named_args` → the `sort_ref` /
/// `spec` fields → unwrap `SortView(Spec, …bindings)` to its first positional —
/// is already hand-written in `wi858_pair_orderings_test`, `eval_test`'s
/// `wi362_stream_provides_iterable`, and `wi391_binding_extractability_test`.
/// Those predate this and are left as found; new readers should call this so the
/// count stops growing.
///
/// The loader's own `sort_ref_functor` / `provides_spec_base_sym` are
/// `pub(crate)`, which is why this reads the fields structurally rather than
/// calling them.
///
/// A field that is present but not name-like PANICS rather than being skipped: a
/// silent skip here would read as "no such provision" and quietly weaken whatever
/// the caller is asserting.
#[allow(dead_code)]
pub fn sort_provisions(kb: &KnowledgeBase) -> Vec<(String, String)> {
    sort_provisions_all(kb)
        .into_iter()
        // WI-20260919-HXGXF — `anthill.reflect.TypeValue` is derived for EVERY sort
        // (proposal 065 §2), so its row is present for every carrier in every fixture and
        // carries no information about what that fixture WROTE. Filtered HERE rather than
        // at each call site, which is the difference from the equality family below: those
        // three are derived only for carriers the classification reaches, so a fixture can
        // still mean something by asking about them, and a suite opts out per-probe. This
        // one is universal, so a fixture can never mean anything by it.
        //
        // MEASURED when the derivation landed: 20 tests across six files failed, every
        // diff the expected set plus one `(<sort>, "TypeValue")` per sort and nothing else.
        // A test that genuinely wants to see these rows calls [`sort_provisions_all`] —
        // `wi_hxgxf_*` does, because they are its subject.
        //
        // CURRENTLY INERT FOR MOST FIXTURES, and kept anyway. The derivation is
        // demand-gated: it fires only for a program that writes some `requires
        // TypeValue[…]`, and almost no fixture does — so for those, filtering removes
        // nothing. It bites for a fixture that DOES write the clause (the derivation then
        // covers every sort in that program, stdlib included), and it will bite
        // everywhere once 065 step 3 makes rigid value reads require `TypeValue`. Dropping
        // it would re-break the same 20 tests then.
        .filter(|(_, spec)| spec != "anthill.reflect.TypeValue")
        .collect()
}

/// Every fact of the relation `functor_qn`, each rendered through the term its head
/// lowers to, in relation order — so a fact held on another carrier than a term (a
/// provision or a requirement with a binding on an occurrence) reads as the fact it is.
/// A head with no term panics: nothing a test renders this way holds one.
#[allow(dead_code)]
pub fn rendered_facts(kb: &mut KnowledgeBase, functor_qn: &str) -> Vec<String> {
    use anthill_core::kb::node_occurrence::value_to_term;
    use anthill_core::persistence::print::TermPrinter;
    let Some(sym) = kb.try_resolve_symbol(functor_qn) else {
        return Vec::new();
    };
    let heads: Vec<eval::Value> = kb
        .rules_by_functor(sym)
        .into_iter()
        .map(|rid| kb.rule_head_value(rid).clone())
        .collect();
    let terms: Vec<_> = heads
        .iter()
        .map(|head| value_to_term(kb, head).expect("a rendered fact's head has a term"))
        .collect();
    let printer = TermPrinter::new(kb);
    terms.into_iter().map(|t| printer.print_term(t)).collect()
}

/// Every fact of the relation `functor_qn`, printed RELOAD-FAITHFULLY (WI-1099): a flat
/// `[…]` literal the loader left as written reads `ListLiteral(…)`, and a `cons`/`nil` spine
/// reads `[…]`, where the canonical print ([`rendered_facts`]) shows both as `[…]`. What a
/// row reads the stored shape of a fact by, now that a written query is typed as a rule body
/// and a `cons` pattern at a `Set` field is refused where it is read (077 S3.5c item 6).
#[allow(dead_code)]
pub fn stored_facts(kb: &mut KnowledgeBase, functor_qn: &str) -> Vec<String> {
    use anthill_core::kb::node_occurrence::value_to_term;
    use anthill_core::persistence::print::TermPrinter;
    let sym = kb
        .try_resolve_symbol(functor_qn)
        .unwrap_or_else(|| panic!("`{functor_qn}` names a relation"));
    let heads: Vec<eval::Value> = kb
        .rules_by_functor(sym)
        .into_iter()
        .map(|rid| kb.rule_head_value(rid).clone())
        .collect();
    let terms: Vec<_> = heads
        .iter()
        .map(|head| value_to_term(kb, head).expect("a stored fact's head has a term"))
        .collect();
    let printer = TermPrinter::reload_faithful(kb);
    terms.into_iter().map(|t| printer.print_term(t)).collect()
}

/// The head of every clause of `anthill.realization.ProofRecord`, in the order of the
/// relation — the order the records were asserted in. THE ONE WALK of the registry for
/// the tests that list it: four files each had a copy (WI-20261011-ZVPXS, /code-review).
#[allow(dead_code)]
pub fn proof_record_heads(kb: &KnowledgeBase) -> Vec<anthill_core::kb::term::TermId> {
    // WI-922: found by HEAD FUNCTOR, which is the RESOLVED symbol —
    // `kb.intern(qn)` mints a different one in a disjoint space.
    let relation = kb
        .try_resolve_symbol("anthill.realization.ProofRecord")
        .expect("resolve anthill.realization.ProofRecord");
    kb.rules_by_functor(relation)
        .into_iter()
        .map(|rid| kb.rule_head(rid))
        .collect()
}

/// Every `ProofRecord` of the KB as source text, SORTED — for a test that looks for a
/// record by what it says.
#[allow(dead_code)]
pub fn proof_records_rendered(kb: &KnowledgeBase) -> Vec<String> {
    let printer = anthill_core::persistence::print::TermPrinter::new(kb);
    let mut out: Vec<String> = proof_record_heads(kb)
        .into_iter()
        .map(|head| printer.print_term(head))
        .collect();
    out.sort();
    out
}

/// The named field `key` of the application `term`, found by the field's local name.
/// `None` when `term` is no application, and when it has no such field.
#[allow(dead_code)]
pub fn named_field_term(
    kb: &KnowledgeBase,
    term: anthill_core::kb::term::TermId,
    key: &str,
) -> Option<anthill_core::kb::term::TermId> {
    match kb.get_term(term) {
        anthill_core::kb::term::Term::Fn { named_args, .. } => named_args
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == key)
            .map(|(_, v)| *v),
        _ => None,
    }
}

/// One `ProofRecord` as a test of the registry reads it: the `rule` it is named by, and
/// its witness as source text.
#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofRecordRow {
    pub rule: String,
    pub witness: String,
}

#[allow(dead_code)]
impl ProofRecordRow {
    /// The scope axiom of the clause `requires <se>` of `scope` (proposal 030, "Record
    /// names"): named `<scope>.requires.<se>`, its witness's aspect `requires.<se>`.
    pub fn requirement(scope: &str, se: &str) -> ProofRecordRow {
        ProofRecordRow {
            rule: format!("{scope}.requires.{se}"),
            witness: format!(
                "ScopeAxiom(scope_kind: \"sort\", scope_qn: \"{scope}\", aspect: \"requires.{se}\")"
            ),
        }
    }

    /// The induction principle of the enum `sort`.
    pub fn induction(sort: &str) -> ProofRecordRow {
        ProofRecordRow {
            rule: format!("{sort}.induction"),
            witness: format!(
                "ScopeAxiom(scope_kind: \"sort\", scope_qn: \"{sort}\", aspect: \"induction\")"
            ),
        }
    }

    /// The specialization, at `provider provides spec[param = concrete]`, of the law
    /// `requires <se>` of `spec`: named `<provider>.provides.<spec>[<param> = <concrete>].<se>`,
    /// its witness the law's own record and the provision's one binding.
    pub fn specialization(
        provider: &str,
        spec: &str,
        (param, concrete): (&str, &str),
        se: &str,
    ) -> ProofRecordRow {
        ProofRecordRow {
            rule: format!("{provider}.provides.{spec}[{param} = {concrete}].{se}"),
            witness: format!(
                "Specialization(parametric: \"{spec}.requires.{se}\", substitution: \
                 [SortBinding(abstract_param: \"{param}\", concrete_sort: \"{concrete}\")], \
                 instances: nil)"
            ),
        }
    }
}

/// Every `ProofRecord` of the KB, in the order of the relation — the order they were
/// asserted in.
#[allow(dead_code)]
pub fn proof_record_rows(kb: &KnowledgeBase) -> Vec<ProofRecordRow> {
    use anthill_core::kb::term::{Literal, Term};
    let printer = anthill_core::persistence::print::TermPrinter::new(kb);
    let field = |term, key: &str| {
        named_field_term(kb, term, key)
            .unwrap_or_else(|| panic!("`{}` has a `{key}`", printer.print_term(term)))
    };
    proof_record_heads(kb)
        .into_iter()
        .map(|head| ProofRecordRow {
            rule: match kb.get_term(field(head, "rule")) {
                Term::Const(Literal::String(text)) => text.clone(),
                other => panic!("a record's `rule` is a string; got {other:?}"),
            },
            witness: printer.print_term(field(head, "witness")),
        })
        .collect()
}

/// `program` loaded into `kb` in a call of its own: the records that load ADDED, in the
/// order it asserted them. The records that were there are asserted to be there still,
/// each in its place.
#[allow(dead_code)]
pub fn proof_records_brought_by_a_later_load(
    kb: &mut KnowledgeBase,
    program: &str,
) -> Vec<ProofRecordRow> {
    let before = proof_record_rows(kb);
    if let Err(errors) = load_in_a_later_call(kb, program, load::LoadOptions::default()) {
        panic!("the program loads: {:?}", rendered_load_errors(errors));
    }
    let mut after = proof_record_rows(kb);
    let brought = after.split_off(before.len());
    assert_eq!(after, before, "a later load leaves the earlier records as they were");
    brought
}

/// The standard library and `programs` in ONE call: every record of that KB.
#[allow(dead_code)]
pub fn proof_records_of_one_call(programs: &[&str]) -> Vec<ProofRecordRow> {
    let kb = recipe_load(programs, None, load::LoadOptions::default(), LoadRecipe::OneShot, |_| {})
        .unwrap_or_else(|e| panic!("the programs load: {:?}", rendered_load_errors(e)))
        .0;
    proof_record_rows(&kb)
}

/// The `spec` of the provision whose provider is `provider_qn`, on the carrier its fact
/// holds it on: the first such fact, in relation order. Read through the view.
#[allow(dead_code)]
pub fn provision_spec_of(kb: &KnowledgeBase, provider_qn: &str) -> Option<eval::Value> {
    use anthill_core::kb::load::qn_of_sort_ref;
    use anthill_core::kb::op_info::{head_field_term, head_field_value};
    let sym = kb.try_resolve_symbol("anthill.reflect.SortProvidesInfo")?;
    kb.rules_by_functor(sym)
        .into_iter()
        .filter(|rid| kb.is_fact(*rid))
        .find_map(|rid| {
            let head = kb.rule_head_value(rid);
            let sort_ref = head_field_term(kb, head, "sort_ref")?;
            (qn_of_sort_ref(kb, sort_ref)? == provider_qn)
                .then(|| head_field_value(kb, head, "spec"))?
        })
}

/// [`sort_provisions`] WITHOUT the universal-`TypeValue` filter — every provision row the
/// KB holds. For a suite whose subject IS the derived `TypeValue` rows.
#[allow(dead_code)]
pub fn sort_provisions_all(kb: &KnowledgeBase) -> Vec<(String, String)> {
    use anthill_core::kb::op_info::head_field_value;
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let Some(sym) = kb.try_resolve_symbol("anthill.reflect.SortProvidesInfo") else {
        return Vec::new();
    };
    // Read through the view, so a provision is a row on whichever carrier its fact holds
    // the spec — one with a binding written through a type alias is no term.
    fn name_of<V: TermView>(kb: &KnowledgeBase, v: &V, field: &str) -> String {
        match v.head(kb) {
            ViewHead::Functor {
                functor: s, ..
            }
            | ViewHead::Ident(s) => kb.qualified_name_of(s).to_string(),
            other => panic!("SortProvidesInfo.{field} is not name-like: {other:?}"),
        }
    }
    let mut out = Vec::new();
    for rid in kb.rules_by_functor(sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let (Some(sr), Some(spec_view)) = (
            head_field_value(kb, head, "sort_ref"),
            head_field_value(kb, head, "spec"),
        ) else {
            continue;
        };
        // `SortView(Spec, …)` carries the spec as its first positional; a bare
        // reference is already the spec.
        let spec = match spec_view.head(kb) {
            ViewHead::Functor { pos_arity, .. } if pos_arity > 0 => {
                let base = spec_view.pos_arg(kb, 0).expect("a position within the arity");
                name_of(kb, &base, "spec")
            }
            _ => name_of(kb, &spec_view, "spec"),
        };
        out.push((name_of(kb, &sr, "sort_ref"), spec));
    }
    out
}

/// [`sort_provisions`] without the DOMAIN family (`SortDomain` / `Fillable`) — for a suite whose
/// question is what a carrier provides of some OTHER spec.
///
/// Proposal 077 S3.1 (WI-20261127-V69PS; §5.3, decided 2026-12-02): every sort with a domain
/// derives its `SortDomain` row and its `Fillable` row beside it, whatever the program asks. A
/// demand gate derived none until a written requirement named one, so a fixture listing its
/// carriers' provisions exactly read a population that grew under it when the gate went. A
/// filter by SPEC, as [`sort_provisions_outside_derived`]'s; a suite asking about domains reads
/// [`sort_provisions`] and names the rows it expects.
#[allow(dead_code)]
pub fn sort_provisions_outside_domain(kb: &KnowledgeBase) -> Vec<(String, String)> {
    sort_provisions(kb)
        .into_iter()
        .filter(|(_, spec)| !matches!(spec.as_str(), "anthill.reflect.SortDomain" | "anthill.reflect.Fillable"))
        .collect()
}

/// [`sort_provisions`] without the families derived for every carrier — the EQUALITY family
/// (`PartialEq` / `Eq` / `NonEq` / `Hash`) and the DOMAIN family
/// ([`sort_provisions_outside_domain`]) — for a suite whose question is "what does this carrier
/// provide" about some OTHER spec. `Hash` is derived wherever `Eq` is (library proposal 001-map).
///
/// WI-1098: those three are no longer a property of what a fixture WROTE. Every
/// composite carrier now derives one of the two classifications — `PartialEq`+`Eq`
/// when its fields are all lawful, `PartialEq`+`NonEq` when one reaches an IEEE
/// `Float` — so a two-field entity that says nothing about equality still contributes
/// two rows, and a fixture asserting an exact provision set for its own carrier was
/// reading a population that grew under it. Proposal 077 S3.1 did the same for the domain
/// family.
///
/// A filter by SPEC, not by provenance, and that is not a shortcut: a hand-written
/// `provides Eq[T = X]` is indistinguishable from a derived one at the fact layer —
/// deliberately, since the whole point of deriving is that the two are the same claim.
/// A fixture that means to assert something ABOUT equality must therefore call
/// [`sort_provisions`] and name the rows it expects.
#[allow(dead_code)]
pub fn sort_provisions_outside_derived(kb: &KnowledgeBase) -> Vec<(String, String)> {
    sort_provisions_outside_domain(kb)
        .into_iter()
        .filter(|(_, spec)| {
            !matches!(
                spec.as_str(),
                "anthill.prelude.PartialEq"
                    | "anthill.prelude.Eq"
                    | "anthill.prelude.NonEq"
                    | "anthill.prelude.Hash"
            )
        })
        .collect()
}

/// The `Var::Global` id backing `sort_sym` as a type parameter — the target of its
/// `SortAlias(<sort_sym>, ?V)` fact. `None` when the sort has no alias at all, and
/// also when its alias target is not a logic var (`sort T = Int64` aliases a concrete
/// sort; only `sort T = ?` and the WI-452 marked-param shape mint a backing var).
///
/// WI-956 — ONE reader for five suites (wi210, wi221, wi224, wi452, wi943) that each
/// hand-rolled this walk. Deliberately a HAND READ of the `SortAlias` relation and NOT
/// a call into the loader/typer's own `find_sort_alias_var` / `resolve_sort_alias`:
/// every one of those suites exists to assert that a production reader agrees with the
/// DECLARATION, and routing the expected side through the production reader would only
/// assert that it agrees with itself.
///
/// FIRST match in `rules_by_functor` order, which is the production scan's precedence.
/// Three of the five copies took the LAST match instead; that has never differed,
/// because the loader's `sort_alias_exists` dedup guard means a sort has at most one
/// `SortAlias` fact — but a test should not depend on a property it does not state.
#[allow(dead_code)]
pub fn sort_alias_backing_var(
    kb: &KnowledgeBase,
    sort_sym: anthill_core::intern::Symbol,
) -> Option<anthill_core::kb::term::VarId> {
    use anthill_core::kb::term::Term;
    let alias_sym = kb.try_resolve_symbol("SortAlias")?;
    // `rules_by_functor_iter`, as the production scan does: nothing here needs a
    // snapshot, and callers run this once per type-param in a loop.
    kb.rules_by_functor_iter(alias_sym)
        .filter(|rid| kb.is_fact(*rid))
        .find_map(|rid| {
            // `fact_head_term`, matching the readers under test: a `Value::Node` head
            // carries a denoted-bearing target, which is never a logic `Var`.
            let head = kb.fact_head_term(rid)?;
            let Term::Fn { pos_args, .. } = kb.get_term(head) else {
                return None;
            };
            // The NAME through the view, either spelling: a sort's nullary application is
            // its bare `Ref` since the two are one term (WI-20260902-JB6RS).
            use anthill_core::kb::term_view::{TermIdView, TermView, ViewHead};
            let ViewHead::Functor { functor: name, .. } = TermIdView(*pos_args.first()?).head(kb)
            else {
                return None;
            };
            if name != sort_sym {
                return None;
            }
            match kb.get_term(*pos_args.get(1)?) {
                Term::Var(v) => v.as_global(),
                _ => None,
            }
        })
}

/// The HEAD VALUES of a `cons`/`nil` list, in order — the element-type-agnostic
/// peer of [`list_ints`], for suites whose elements are not `Int` (a projected
/// relation drains to `Value::Tuple` rows, WI-762). Walks via [`cons_spine`].
///
/// Elements that are THEMSELVES entities used to be out of scope for both
/// helpers, because the old walk identified the tail as "the `Entity` among the
/// two fields" and so could not tell an entity element from the tail. Reading
/// head/tail BY POSITION removes that restriction (WI-733 review).
#[allow(dead_code)]
pub fn list_heads(v: &eval::Value) -> Vec<eval::Value> {
    cons_spine(v, "list_heads")
}

/// Walk an anthill cons-list `Value` into its `Int64` elements — [`list_heads`]
/// plus an `Int64` read on each element, LOUD if one is not an `Int`.
///
/// A list is a chain of `cons(head, tail)` entities terminated by a zero-field
/// `nil`. Several per-WI suites grew a private copy of this walk (wi714_*,
/// wi727, wi730); this is the shared one to reach for.
#[allow(dead_code)]
pub fn list_ints(v: &eval::Value) -> Vec<i64> {
    cons_spine(v, "list_ints")
        .into_iter()
        .map(|h| match h {
            eval::Value::Int(i) => i,
            other => panic!("list_ints: expected an Int64 element, got {other:?}"),
        })
        .collect()
}

/// WI-20260818-YQB1Y — the SOLE COLUMN's value of a one-column relation row.
///
/// 052 OQ5 option A dropped the schema 1-collapse, so a relation row is a named tuple at
/// EVERY arity: a one-column drain yields `(name: "alice")` where it used to yield the bare
/// `"alice"`. The suites that drain a one-column relation read the column through here.
///
/// STRICT, and that is the point: anything but a ONE-component named tuple panics. A lenient
/// "take the first named field" would keep passing if a fixture started draining a
/// two-column relation, reading its first column and reporting a pass — which is the exact
/// silent-wrong-answer shape this ticket removed from the typer.
#[allow(dead_code)]
pub fn sole_column(v: &eval::Value) -> eval::Value {
    match v {
        eval::Value::Tuple { pos, named } if pos.is_empty() && named.len() == 1 => {
            named[0].1.clone()
        }
        other => panic!(
            "sole_column: expected a ONE-column relation row (a one-component named tuple), \
             got {other:?}"
        ),
    }
}

/// Walk a one-column relation drain into its `String` column values — [`list_heads`], then
/// [`sole_column`] on each row, then a carrier-neutral string read. LOUD on any other shape.
///
/// WI-20260827-3ZNBC — the read goes through [`scalar_str`] and so needs a
/// `&KnowledgeBase`. A relation column is the bound value ON ITS OWN CARRIER now
/// (`materialize_solution`), so `Value::Str` names one of the three ways the same
/// string arrives; matching it was asking which variant carried the answer, not what
/// the answer was.
#[allow(dead_code)]
pub fn list_column_strings(kb: &KnowledgeBase, v: &eval::Value) -> Vec<String> {
    cons_spine(v, "list_column_strings")
        .into_iter()
        .map(|h| {
            let col = sole_column(&h);
            scalar_str(kb, &col).unwrap_or_else(|| {
                panic!("list_column_strings: expected a String column, got {col:?}")
            })
        })
        .collect()
}

/// Walk a one-column relation drain into its `Int64` column values — the [`list_ints`] of
/// [`list_column_strings`].
#[allow(dead_code)]
pub fn list_column_ints(kb: &KnowledgeBase, v: &eval::Value) -> Vec<i64> {
    cons_spine(v, "list_column_ints")
        .into_iter()
        .map(|h| {
            let col = sole_column(&h);
            scalar_int(kb, &col).unwrap_or_else(|| {
                panic!("list_column_ints: expected an Int64 column, got {col:?}")
            })
        })
        .collect()
}

/// The FUNCTOR SYMBOL of an entity value, whatever CARRIER it rides on.
///
/// Through [`TermView`] rather than a `Value::Entity` match, for the reason
/// [`entity_field`] spells out. WI-20260902-CZJ2N: a NULLARY constructor reads as a
/// `Functor` head at arity 0 like every other application — it used to read as a
/// separate `ViewHead::Ref`, which is why this had two arms.
#[allow(dead_code)]
pub fn entity_functor(kb: &KnowledgeBase, v: &eval::Value) -> Option<anthill_core::intern::Symbol> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    match v.head(kb) {
        ViewHead::Functor {
            functor: s, ..
        } => Some(s),
        _ => None,
    }
}

/// The QUALIFIED name of an entity value's constructor ([`entity_functor`]). Panics on a
/// value that is no entity.
#[allow(dead_code)]
#[track_caller]
pub fn constructor_qn(kb: &KnowledgeBase, v: &eval::Value) -> String {
    let sym = entity_functor(kb, v).unwrap_or_else(|| panic!("expected an entity, got {v:?}"));
    kb.qualified_name_of(sym).to_string()
}

/// The `Int64` an `ok` arm of `anthill.prelude.Result` carries. Panics on any other value.
#[allow(dead_code)]
#[track_caller]
pub fn result_ok_int(kb: &KnowledgeBase, result: &eval::Value) -> i64 {
    assert_eq!(constructor_qn(kb, result), "anthill.prelude.Result.ok");
    let v = entity_field(kb, result, "value", 0);
    scalar_int(kb, &v).unwrap_or_else(|| panic!("`value` is an Int64: {v:?}"))
}

/// The payload an `err` arm of `anthill.prelude.Result` carries. Panics on any other value.
#[allow(dead_code)]
#[track_caller]
pub fn result_err_payload(kb: &KnowledgeBase, result: &eval::Value) -> eval::Value {
    assert_eq!(constructor_qn(kb, result), "anthill.prelude.Result.err");
    entity_field(kb, result, "error", 0)
}

/// An entity's field BY DECLARED NAME, whatever CARRIER the entity rides on — the
/// test-side twin of `project_field` (`kb/resolve.rs`).
///
/// THROUGH [`TermView`], AND NOT BY MATCHING `Value::Entity`, which is the whole point.
/// One entity reaches a test on any of three carriers — `Value::Entity`, a hash-consed
/// `Value::Term(TermId)`, and a `Value::Node(occurrence)` — and an enum match reads the
/// first and panics on the other two, so the RECEIVER'S CARRIER decides whether its own
/// field is reachable. That is exactly the bug `project_field` was rewritten to stop
/// making, and hand-rolled `Value::Entity { pos, .. }` readers in the test tree had
/// re-created it: `cli_parse_test` and `wi733_relation_head_eval_test` each carried
/// their own copy, and both broke on WI-20260827-T2470 for that reason.
///
/// NAME FIRST, THEN THE POSITIONAL RANK, for the reason `project_field` asks both. A
/// canonical entity carries its args NAMED — every producer desugars positional→named
/// through `positional_to_named_plan` (WI-500/WI-433/WI-20260827-T2470) — but a
/// `Value::Entity` built directly in Rust by a host builtin or a bridge has no such
/// obligation and may still spell them positionally. `pos_rank` is the field's index in
/// the DECLARATION, which is the order the positional spelling fills.
///
/// LOUD when neither channel has the field: a silently-`None` field read is what turned
/// this ticket's regression into "the assert compares against nothing".
#[allow(dead_code)]
pub fn entity_field(
    kb: &KnowledgeBase,
    v: &eval::Value,
    name: &str,
    pos_rank: usize,
) -> eval::Value {
    use anthill_core::kb::term_view::TermView;
    if let Some(sym) = v
        .named_keys(kb)
        .into_iter()
        .find(|s| kb.local_name_of(*s) == name)
    {
        if let Some(item) = v.named_arg(kb, sym) {
            return item.to_value();
        }
    }
    v.pos_arg(kb, pos_rank)
        .map(|item| item.to_value())
        .unwrap_or_else(|| {
            panic!("entity_field: no field `{name}` and no pos[{pos_rank}] on {v:?}")
        })
}

/// A SCALAR read through the carrier-neutral view: `ViewHead::Const`.
///
/// SAME REASON AS [`entity_field`], one level down. The inherent `Value::as_str` /
/// `as_bool` answered only the `Value::Str` / `Value::Bool` carrier, so a test built on
/// them let the carrier decide whether a string is a string — and the same literal also
/// arrives as a hash-consed `Value::Term` over `Term::Const(Literal::String)` and as a
/// `Value::Node` over `Expr::Const`. `TermView::head` maps all three onto one
/// `ViewHead::Const`, which is what the resolver's own comparisons read.
/// WI-20260827-14EV6 DELETED the three inherent accessors, so this family is no longer
/// a better choice than a narrow one — it is the only one, and these three functions
/// are now one-line delegations to the `TermView::literal_*` they always duplicated.
///
/// `None` for a non-literal head and for a literal of the wrong TYPE — the caller
/// asserts, so a wrong-typed value must not read as absent-but-fine.
#[allow(dead_code)]
pub fn scalar_str(kb: &KnowledgeBase, v: &eval::Value) -> Option<String> {
    use anthill_core::kb::term_view::TermView;
    v.literal_string(kb)
}

/// The `Int64` a value DENOTES, read through the carrier-neutral view — the integer
/// peer of [`scalar_str`], and needed for the same reason (WI-20260827-3ZNBC): a
/// relation row column carries its value on whatever carrier the search proved it on,
/// so `matches!(col, Value::Int(_))` asks which VARIANT rather than which VALUE.
#[allow(dead_code)]
pub fn scalar_int(kb: &KnowledgeBase, v: &eval::Value) -> Option<i64> {
    use anthill_core::kb::term_view::TermView;
    v.literal_int64(kb)
}

/// The ONE DEFINITE answer of the unary relation `qn` ([`query_unary`]). Any other answer
/// set PANICS, naming it: none, several, or one that is not definite are no single answer —
/// so a conditional row beside the definite one fails here, where [`definite_unary`] would
/// drop it.
#[allow(dead_code)]
#[track_caller]
pub fn one_definite(kb: &mut KnowledgeBase, qn: &str) -> eval::Value {
    let rows = query_unary(kb, qn);
    match rows.as_slice() {
        [(v, true)] => v.clone(),
        _ => panic!("{qn}: expected one definite row, got {rows:?}"),
    }
}

/// [`one_definite`] over a goal written as a query is ([`pattern_unary`]): the type its
/// relation's column leaves open written on its variable.
#[allow(dead_code)]
#[track_caller]
pub fn one_definite_pattern(kb: &mut KnowledgeBase, pattern: &str) -> eval::Value {
    let rows = pattern_unary(kb, pattern);
    match rows.as_slice() {
        [(v, true)] => v.clone(),
        _ => panic!("{pattern}: expected one definite row, got {rows:?}"),
    }
}

/// [`shown_rows`] over a goal written as a query is ([`pattern_unary`]).
#[allow(dead_code)]
pub fn shown_pattern_rows(kb: &mut KnowledgeBase, pattern: &str) -> Vec<(String, bool)> {
    pattern_unary(kb, pattern)
        .into_iter()
        .map(|(v, definite)| (show_value(kb, &v), definite))
        .collect()
}

/// [`one_definite`] as the `Int64` it denotes ([`scalar_int`]) — `None` for a row that
/// denotes no `Int64`.
#[allow(dead_code)]
#[track_caller]
pub fn one_definite_int(kb: &mut KnowledgeBase, qn: &str) -> Option<i64> {
    let v = one_definite(kb, qn);
    scalar_int(kb, &v)
}

/// The UNDECIDED causes of each answer of the unary relation `qn` (`qn(?r)`), in answer order
/// — what tells an undecided row from a merely suspended one, which [`query_unary`] reports
/// alike as indefinite (WI-20260926-CYNPE).
#[allow(dead_code)]
pub fn undecided_causes(
    kb: &mut KnowledgeBase,
    qn: &str,
) -> Vec<Vec<anthill_core::kb::resolve::UnknownCause>> {
    let goal = query_pattern_term(kb, &format!("{qn}(?r)"));
    kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default())
        .iter()
        .map(|sol| sol.undecided.iter().map(|(_, cause)| *cause).collect())
        .collect()
}

/// A row value as `.anthill` text: a LITERAL on any carrier through `write_literal`, any
/// other value through `TermPrinter::print_value`, which reads every carrier through the view.
///
/// The literal row comes first and reads carrier-neutrally, as the CLI's `render_value`
/// does (WI-20260907-VM9Q7): an answered literal folds to its NATIVE carrier, and this
/// helper used to send that to the `Debug` arm — so a correct `1` read `"Int(1)"`.
#[allow(dead_code)]
pub fn show_value(kb: &KnowledgeBase, v: &eval::Value) -> String {
    use anthill_core::kb::term_view::TermView;
    use anthill_core::persistence::print::{write_literal, TermPrinter};
    if let Some(lit) = v.as_literal(kb) {
        let mut buf = String::new();
        write_literal(&lit, &mut buf);
        return buf;
    }
    TermPrinter::new(kb).print_value(v)
}

/// The answers of the unary relation `qn` ([`query_unary`]), each rendered ([`show_value`])
/// and marked whether it is definite.
#[allow(dead_code)]
pub fn shown_rows(kb: &mut KnowledgeBase, qn: &str) -> Vec<(String, bool)> {
    query_unary(kb, qn)
        .into_iter()
        .map(|(v, definite)| (show_value(kb, &v), definite))
        .collect()
}

/// Every CALL in the stored clause bodies of the relation `qn` — an `Expr::Apply`, or a
/// WOVEN `Expr::ApplyWithin` — as `(callee's local name, is it woven, the local names of the
/// woven calls nested inside it)`: what a requirement weave leaves behind, read off the stored
/// body. Sorted, so a comparison does not depend on the walk's order.
#[allow(dead_code)]
pub fn body_calls(kb: &KnowledgeBase, qn: &str) -> Vec<(String, bool, Vec<String>)> {
    use anthill_core::kb::node_occurrence::{for_each_child, Expr, NodeOccurrence};
    use std::rc::Rc;
    fn woven_below(kb: &KnowledgeBase, expr: &Expr) -> Vec<String> {
        let mut out = Vec::new();
        let mut stack: Vec<Rc<NodeOccurrence>> = Vec::new();
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
        while let Some(o) = stack.pop() {
            let Some(e) = o.as_expr() else { continue };
            if let Expr::ApplyWithin { functor, .. } = e {
                out.push(kb.local_name_of(*functor).to_string());
            }
            for_each_child(e, |c| stack.push(Rc::clone(c)));
        }
        out.sort();
        out
    }
    let mut calls = Vec::new();
    for rid in kb.rule_ids_by_qn(qn) {
        let mut stack: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        while let Some(o) = stack.pop() {
            let Some(expr) = o.as_expr() else { continue };
            match expr {
                Expr::ApplyWithin { functor, .. } => {
                    calls.push((kb.local_name_of(*functor).to_string(), true, woven_below(kb, expr)))
                }
                Expr::Apply { functor, .. } => {
                    calls.push((kb.local_name_of(*functor).to_string(), false, Vec::new()))
                }
                _ => {}
            }
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        }
    }
    calls.sort();
    calls
}

/// The `Bool` a value DENOTES, read through the carrier-neutral view — the peer of
/// [`scalar_str`] / [`scalar_int`], for the same reason (WI-20260827-3ZNBC).
#[allow(dead_code)]
pub fn scalar_bool(kb: &KnowledgeBase, v: &eval::Value) -> Option<bool> {
    use anthill_core::kb::term_view::TermView;
    v.literal_bool(kb)
}

/// ANY scalar a value denotes, rendered — for the suites that join a row's columns into
/// one comparable string and do not care which scalar sort each column is. LOUD (`None`)
/// on a non-literal, so a column that is not a scalar at all still fails its assertion
/// rather than reading as an empty field.
#[allow(dead_code)]
pub fn scalar_display(kb: &KnowledgeBase, v: &eval::Value) -> Option<String> {
    use anthill_core::kb::term::Literal;
    use anthill_core::kb::term_view::{TermView, ViewHead};
    match v.head(kb) {
        ViewHead::Const(Literal::String(s)) => Some(s),
        ViewHead::Const(Literal::Int(n)) => Some(n.to_string()),
        ViewHead::Const(Literal::BigInt(n)) => Some(n.to_string()),
        ViewHead::Const(Literal::Float(f)) => Some(f.into_inner().to_string()),
        ViewHead::Const(Literal::Bool(b)) => Some(b.to_string()),
        _ => None,
    }
}

/// The shared cons-spine walk behind [`list_heads`] and [`list_ints`].
///
/// Handles BOTH carriers a cons cell arrives in, because reading only one of them made a
/// positionally-built list walk out as an EMPTY vector, silently and with the doc
/// claiming the opposite (WI-733 review).
///
/// WHICH PRODUCER STILL BUILDS THE POSITIONAL ONE, restated because the original answer
/// expired: this used to say "`build_list_value` emits NAMED head/tail while
/// `classify_ctor_arg` pushes POSITIONALLY (eval.rs)". WI-20260827-T2470 made
/// `finish_constructor` desugar positional→named for every declared entity, and
/// `List.cons` is one — so a source-written `cons(x, nil)` now reaches here NAMED too,
/// and the positional arm is left for a cons cell built directly in Rust. The dual read
/// stays: which carrier arrives is still not this walker's to assume.
///
/// LOUD on a shape that is neither: a silent `break` here reads as "the list
/// ended" and turns a malformed value into a short answer, which is what the
/// production reader in `eval/builtins.rs` refuses to do.
///
/// RESIDUAL LIMITATION, stated because it cannot be fixed here: with no `&KnowledgeBase`
/// in hand this cannot check that the functors really are `List.cons`/`List.nil`, so
/// any 2-field entity walks as a cons and any nullary one ends the spine. A suite
/// that needs the functor checked must do it at its own site with a KB handle.
fn cons_spine(v: &eval::Value, who: &str) -> Vec<eval::Value> {
    use eval::Value;
    let mut out = Vec::new();
    let mut cur = v.clone();
    loop {
        let (pos, named) = match &cur {
            Value::Entity { pos, named, .. } => (pos.clone(), named.clone()),
            other => panic!("{who}: expected a cons/nil entity in the list spine, got {other:?}"),
        };
        if pos.is_empty() && named.is_empty() {
            return out; // nil
        }
        let (head, tail) = if pos.len() == 2 {
            (pos[0].clone(), pos[1].clone())
        } else if named.len() == 2 {
            (named[0].1.clone(), named[1].1.clone())
        } else {
            panic!("{who}: a cons cell carries head+tail; got pos={pos:?} named={named:?}")
        };
        out.push(head);
        cur = tail;
    }
}

// ── Tuple-cluster fixture builder (WI-786 / 788 / 803) ───────

/// Build `ap(f) = f(<lit>)` over a `Function[A = <ty>, B = Int64]`, driven by
/// `drive() = ap(<lam>)`.
///
/// ONE builder for the program shape the WI-775 → 786 → 788 → 804 → 803 cluster
/// is argued over: a tuple literal reaching a destructuring binder list through a
/// `Function` slot. It had been copy-pasted into three test files, and
/// `wi788_..`'s copy carried a doc comment claiming it was "the same builder as
/// `wi786_..`'s" — a claim nothing enforced, and exactly the property those files
/// need, since their value is being comparable line for line. WI-803 was about to
/// add a fourth copy.
///
/// `imports` is the brace-list body (e.g. `"Int64, String, Function"`).
#[allow(dead_code)]
pub fn function_slot_case(ns: &str, imports: &str, ty: &str, lit: &str, lam: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{{imports}}}
  operation ap(f: Function[A = {ty}, B = Int64]) -> Int64
    = f({lit})
  operation drive() -> Int64
    = ap({lam})
end
"#
    )
}

// ── Conditional-instance fixture (WI-817 / 822 / 855) ────────

/// Spec `Desc`, a LEAF instance at `Leaf` (describe → 1), and a CONDITIONAL
/// instance at `Wrap[E]` given `Desc[E]` (describe → 10·describe(inner) + 2).
///
/// ONE copy of the program shape the requirement-supply cluster is argued over.
/// The answers are DEPTH-CODED — `describe(wrapⁿ(leaf))` = 1, 12, 122, 1222, … —
/// so a wrong dictionary at any step shows up as a different number rather than
/// as an error, and that coding is what each file's assertions read. It had been
/// copy-pasted byte-identically into three files, two of which carried the
/// unenforced claim that they were "the same shape" as the first; WI-855 was
/// about to add a fourth copy.
///
/// Assign it to a file-local `const INSTANCES: &str = common::DESC_INSTANCES;`
/// so the surrounding programs can keep interpolating `{INSTANCES}` inline.
#[allow(dead_code)]
pub const DESC_INSTANCES: &str = r#"
  -- WI-20260825-KD9SW: `WrapDesc.describe` writes `add(mul(10, …), 2)` — WRITTEN names,
  -- not minted operators — so this fragment brings them into scope itself rather than
  -- leaning on every namespace that splices it. A minted `+`/`*` would need nothing.
  import anthill.prelude.Additive.{add}
  import anthill.prelude.Multiplicative.{mul}

  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end

  sort Leaf
    entity leaf
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Int64 = 1
  end

  sort Wrap
    sort A = ?
    entity wrap(inner: A)
  end

  sort WrapDesc
    sort E = ?
    requires Desc[T = E]
    provides Desc[T = Wrap[A = E]]
    operation describe(w: Wrap[A = E]) -> Int64 =
      add(mul(10, Desc.describe(w.inner)), 2)
  end
"#;

/// The WI-325 ladder's suggestion for [`DESC_INSTANCES`]' spec — what an UNCOVERED
/// abstract `Desc.describe` call is refused with, and what the requirement-supply
/// cluster's positive pins revert to when their fix is backed out.
///
/// Lifted here for the same reason [`DESC_INSTANCES`] was, at the same count: it had
/// been copy-pasted byte-identically into three files (`wi817_polyrec_requirement`,
/// `wi822_op_scoped_supply`, `wi824_abstract_mispin`) and WI-823 was about to add a
/// fourth. It is PRODUCER-COUPLED — the `format!` raising `MissingRequiresForSpecOp`
/// in `kb/typing.rs` — so a reworded diagnostic must desync one reader, not four
/// independently. It also carries a U+2026, easy to mistype and awkward to grep for.
///
/// Assign it to a file-local `const MISSING_REQUIRES: &str =
/// common::MISSING_DESC_REQUIRES;` so each file's assertions keep reading their own
/// short name. Pair it with the SITE (`<ns>.Desc.describe.requires`) when asserting:
/// `DESC_INSTANCES` contains its own abstract call in `WrapDesc.describe`, so the
/// text alone does not say WHICH call was refused.
#[allow(dead_code)]
pub const MISSING_DESC_REQUIRES: &str = "missing `requires Desc[T = …]`";

/// `src` with every `from` replaced by `to` — and a panic when nothing matched.
///
/// A fixture edited by string surgery whose needle no longer matches is the UNEDITED
/// program, and the row then asserts about it as though it had been changed. Two rows did
/// exactly that when their fixtures' receivers were rewritten (WI-20261001-80ZV8); both
/// happened to fail on a later assertion, which is luck and not a guard.
#[allow(dead_code)]
pub fn replace_in_fixture(src: &str, from: &str, to: &str) -> String {
    assert!(
        src.contains(from),
        "fixture drift: nothing in the fixture matches `{from}`"
    );
    src.replace(from, to)
}

/// The rewritten term for the call to `spec_op_qn` inside operation `op_qn` — the
/// site-scoped read that replaced `assert_req_param_spec` (WI-873).
///
/// `kb.dispatch_origin_iter()` is KB-GLOBAL, so "the rewrite for this spec op" is not
/// a question it can answer for a caller who means their OWN fixture's: `PartialEq.eq`
/// is deferred from a dozen stdlib bodies as well as the fixture's. Before WI-873 the
/// rewrite table kept exactly ONE entry per spec op for the whole image — every call
/// site of one functor collapsed onto one synthesized key — so the suites here took
/// "the first (or last) entry for this spec" and got whichever body won a `HashMap`
/// race. They could then only assert the SPEC of the requirement-param name, via a
/// tolerant `assert_req_param_spec` helper, because the disambiguating suffix belonged
/// to a stranger's chain.
///
/// WI-873 keyed the table by [`CallSite`], so every site's rewrite is recorded and the
/// enclosing OPERATION selects one. That is what lets these suites assert the exact
/// synthesized name again — the name is now their fixture's, by construction.
///
/// Panics unless exactly one rewrite matches: zero means the call was not classified
/// (or the operation name is wrong), and more than one means the operation calls the
/// spec op at several sites and the caller must say which.
#[allow(dead_code)]
pub fn rewrite_in_op(
    kb: &KnowledgeBase,
    op_qn: &str,
    spec_op_qn: &str,
) -> anthill_core::kb::term::TermId {
    let op_sym = kb
        .try_resolve_symbol(op_qn)
        .unwrap_or_else(|| panic!("no operation symbol `{op_qn}`"));
    let spec_sym = kb
        .try_resolve_symbol(spec_op_qn)
        .unwrap_or_else(|| panic!("no spec-op symbol `{spec_op_qn}`"));
    let hits: Vec<_> = kb
        .dispatch_rewrites_iter()
        .filter(|(site, r)| site.op == op_sym && r.spec_op == spec_sym)
        .map(|(_, r)| r.rewritten)
        .collect();
    assert_eq!(
        hits.len(),
        1,
        "expected exactly one recorded rewrite of `{spec_op_qn}` inside `{op_qn}`; \
         got {}. Zero means the call was never classified; more than one means the \
         body calls it at several sites and this read must name which.",
        hits.len(),
    );
    hits[0]
}

/// The `var_ref(name = …)` requirement-param symbol at the head of a rewritten
/// `apply_within`'s `requirements` channel — the one thing a defer-rewrite assertion
/// needs, without the six-step drill down `requirements` → `cons` → `head` → `name`.
///
/// `wi222_defer_rewrite_test` and `wi227_projection_search_test` keep their drills
/// inline on purpose and are NOT counted as callers here: each of their intermediate
/// assertions carries a message about the shape THAT test is pinning (names model,
/// Strategy 1, channel cardinality), and collapsing them into one call would trade
/// four located failures for one.
///
/// Panics with the shape it found when the channel is not a single-entry list of a
/// `var_ref`: a `requirement_at_sort` head means the rewrite was a TRANSITIVE
/// deferral, which is a different claim and must not be read as this one, and a
/// non-`nil` tail means the channel carries more than one dictionary — a shape change
/// against §"Channel cardinality (v0)" that these suites exist to catch.
///
/// THE TAIL CHECK IS NOT DECORATION: WI-873's review found this doc promising it
/// while the body read only `head`, so a second dispatching dict would have slipped
/// past three suites in silence, each of them still asserting confidently about the
/// first.
#[allow(dead_code)]
pub fn defer_dict_param_name(
    kb: &KnowledgeBase,
    rewritten: anthill_core::kb::term::TermId,
) -> anthill_core::intern::Symbol {
    use anthill_core::kb::term::Term;
    use anthill_core::kb::typing::get_named_arg;

    let named = match kb.get_term(rewritten) {
        Term::Fn { named_args, .. } => named_args.clone(),
        other => panic!("rewritten term must be a Fn; got {other:?}"),
    };
    let reqs =
        get_named_arg(kb, &named, "requirements").expect("apply_within must carry `requirements`");
    let reqs_named = match kb.get_term(reqs) {
        Term::Fn { named_args, .. } => named_args.clone(),
        other => panic!("requirements must be a cons cell; got {other:?}"),
    };
    let tail = get_named_arg(kb, &reqs_named, "tail").expect("cons must carry `tail`");
    let tail_functor = match kb.get_term(tail) {
        Term::Fn { functor, .. } => *functor,
        // WI-511: the empty list is canonicalized to the bare `Ref(nil)` form.
        Term::Ref(s) => *s,
        other => panic!("tail must be a Fn (nil) or Ref (nil); got {other:?}"),
    };
    let nil_sym = kb
        .try_resolve_symbol("anthill.prelude.List.nil")
        .expect("List.nil in stdlib");
    assert_eq!(
        tail_functor,
        nil_sym,
        "the requirements channel must hold exactly one dispatching dict \
         (§\"Channel cardinality (v0)\"); tail is {}",
        kb.qualified_name_of(tail_functor)
    );

    let head = get_named_arg(kb, &reqs_named, "head").expect("cons must carry `head`");
    let (head_functor, head_named) = match kb.get_term(head) {
        Term::Fn {
            functor,
            named_args,
            ..
        } => (*functor, named_args.clone()),
        other => panic!("dispatching dict must be a Fn; got {other:?}"),
    };
    let var_ref_sym = kb
        .try_resolve_symbol("anthill.reflect.Expr.var_ref")
        .expect("var_ref in stdlib");
    assert_eq!(
        head_functor,
        var_ref_sym,
        "dispatching dict for a DIRECT deferral must be `var_ref` (names model); got {}",
        kb.qualified_name_of(head_functor)
    );
    let name = get_named_arg(kb, &head_named, "name").expect("var_ref must carry `name`");
    match kb.get_term(name) {
        Term::Ref(s) => *s,
        other => panic!("var_ref name must be Term::Ref(<sym>); got {other:?}"),
    }
}

/// The short name of an occurrence's head functor (`test.ns.wrapped(…)` →
/// `"wrapped"`) — the assertion every `@[simp]`/macro suite makes about a rewritten
/// operation body: *which* functor the rewrite produced.
///
/// WI-902: byte-identical copies had accumulated in `wi669_defining_equations_test`,
/// `wi722_compile_time_macro_test` and `wi722_read_builtins_test`, and this ticket
/// was about to add a fourth — the same trigger under which `load_stdlib_kb`,
/// `function_slot_case` and `DESC_INSTANCES` were lifted here. (Not
/// `wi687_match_specialization_test`'s same-named helper, which also maps
/// `Expr::If` → `"if"` — a different assertion, deliberately left as its own.)
///
/// Panics on a non-`Apply` head: a suite reaching for this is asserting on a
/// rewritten CALL, so a `Const`/`DotApply` head means the rewrite under test did
/// not happen — louder as a panic naming the shape than as a silent mismatch.
#[allow(dead_code)]
pub fn head_short(
    kb: &KnowledgeBase,
    occ: &std::rc::Rc<anthill_core::kb::node_occurrence::NodeOccurrence>,
) -> String {
    use anthill_core::kb::node_occurrence::Expr;
    match occ.as_expr() {
        Some(Expr::Apply { functor, .. }) => kb
            .local_name_of(*functor)
            .rsplit('.')
            .next()
            .unwrap_or("")
            .to_string(),
        other => panic!("expected a functor application, got {other:?}"),
    }
}

/// The functor SYMBOL a query pattern binds, through the shipped entry point: `fact
/// <pattern>`, `scan_definitions`, then `load::convert_query_term` at `<global>` — the
/// exact path `anthill query --pattern` takes, rather than a private resolver helper.
///
/// WI-907: lifted here at the second LIVE copy (`wi040_reserved_vocab_test` and this
/// ticket's; `wi752_dotted_ladder_test` carried a third that nothing called — the
/// dotted-ladder suite reaches this resolver through a proof target instead — and the
/// lift is what surfaced it). `head_short` and `load_kb_bare` were lifted on the same
/// trigger. The SYMBOL is the primitive: a test asking "which of these symbols?" cannot
/// ask it of a string.
///
/// Panics on a pattern that produces no `Term::Fn`: a caller reaching for this is
/// asserting about a functor, so a var/literal pattern is a test-authoring bug.
#[allow(dead_code)]
pub fn query_pattern_functor(
    kb: &mut KnowledgeBase,
    pattern: &str,
) -> anthill_core::intern::Symbol {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let t = query_pattern(kb, pattern);
    // The goal as written, not the citation marker a routed query rides in (073 §6.2).
    let t = load::query_goal_as_written(kb, &t);
    // WI-20260904-J0RM4: read the head through `TermView`, not through a `Term::Fn`
    // match — the pattern rides the transient occurrence carrier now. `ViewHead::Functor`
    // is the same head its hash-consed twin reported, which is the whole contract of the
    // carrier change (an `Ident`/`Ref`/var/literal head still panics, as before).
    match TermView::head(&t, kb) {
        ViewHead::Functor {
            functor: f, ..
        } => f,
        other => panic!("query pattern `{pattern}` is not an application: {other:?}"),
    }
}

/// Load `src` and resolve the query `pattern` over it: the solutions, and the messages of
/// the faults the search recorded (`ResolveStats::errors`) — what a bridged operation that
/// raised, or asked a handler for an effect, reports to the rule that read it.
#[allow(dead_code)]
pub fn resolve_with_messages(
    src: &str,
    pattern: &str,
) -> (Vec<anthill_core::kb::resolve::Solution>, Vec<String>) {
    let mut kb = load_kb_with(src);
    let goal = query_pattern_term(&mut kb, pattern);
    let (sols, stats) =
        kb.resolve_typed_with_stats(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    (sols, stats.errors.iter().map(|e| e.message.clone()).collect())
}

/// How many solutions the query `pattern` gets over `kb`, its names written in full: a goal
/// built at run time, which the load does not type — what a row asks whose subject is the run
/// time over a clause the load would refuse.
#[allow(dead_code)]
pub fn pattern_hits(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goal = query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default())
        .len()
}

/// How many answers the query `pattern` gets over `kb`, its names written in full, and how many
/// of them are definite: `(definite, total)`.
#[allow(dead_code)]
pub fn pattern_answer_counts(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
    let goal = query_pattern_term(kb, pattern);
    let sols = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    (sols.iter().filter(|s| s.is_definite()).count(), sols.len())
}

/// The definite integer answers the query `pattern` gives at its LAST argument, sorted —
/// read off the goal as written, since a query passing its callee a requirement rides in
/// the citation marker that carries it (proposal 073 §6.2).
#[allow(dead_code)]
pub fn pattern_last_ints(kb: &mut KnowledgeBase, pattern: &str) -> Vec<i64> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let goal = query_pattern_term(kb, pattern);
    let written = load::query_goal_as_written(kb, goal.occurrence(0).expect("a written goal is an occurrence"));
    let last = match TermView::head(&written, kb) {
        ViewHead::Functor { pos_arity, .. } if pos_arity > 0 => TermView::pos_arg(&written, kb, pos_arity - 1)
            .expect("the last argument is readable")
            .to_value(),
        other => panic!("`{pattern}` is no application with an argument: {other:?}"),
    };
    let mut out: Vec<i64> = kb
        .resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default())
        .iter()
        .filter(|sol| sol.is_definite())
        .map(|sol| {
            let v = kb.reify_value(&last, &sol.subst);
            scalar_int(kb, &v).unwrap_or_else(|| panic!("`{pattern}` answers an integer; got {v:?}"))
        })
        .collect();
    out.sort_unstable();
    out
}

/// [`resolve_with_messages`]' fault messages alone.
#[allow(dead_code)]
pub fn fault_messages(src: &str, pattern: &str) -> Vec<String> {
    resolve_with_messages(src, pattern).1
}

/// The WHOLE pattern a query converts to, by the same shipped path
/// [`query_pattern_functor`] reads its head off (WI-917 lifted this out of it): a test
/// asking about a NESTED position — a disjunction branch, a data slot — cannot ask it of
/// the head symbol alone.
///
/// 077 S3.5c — a TYPED QUERY of one goal (`anthill_core::kb::TypedQuery`): the query is typed
/// where it is read, and runs through the typed doors (`kb.resolve_typed(&query, …)`), never
/// typed again. A test that needs to read its STRUCTURE takes the goal's occurrence
/// ([`query_pattern`]) and asks `TermView::head` / `pos_arg` / `named_arg` of it
/// (WI-20260904-J0RM4: the converter does not intern).
#[allow(dead_code)]
pub fn query_pattern_term(
    kb: &mut KnowledgeBase,
    pattern: &str,
) -> anthill_core::kb::TypedQuery {
    let src = format!("fact {pattern}");
    let parsed = parse::parse(&src).expect("parse query pattern");
    // WI-966: MEASURED empty for every pattern the suites pass here, so the
    // scan's verdict is asserted rather than dropped — a pattern that stops
    // scanning clean must not reach `convert_query_term` unnoticed.
    // `scan_query_definitions`, not `scan_definitions` (WI-20260821-RDGQC): this helper
    // carries the pattern as `fact <pattern>` exactly as the CLI does, and a fact head
    // DECLARES now — so the Program role would make every pattern declare the functor it
    // is asking about.
    let errs = load::scan_query_definitions(kb, &[&parsed]);
    assert!(
        errs.is_empty(),
        "query pattern `{pattern}` failed to scan: {:?}",
        errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
    );
    let global_scope = kb.global_scope();
    let mut var_map = std::collections::HashMap::new();
    for item in &parsed.items {
        if let anthill_core::parse::ir::Item::Fact(f) = item {
            return load::convert_query_term(kb, &parsed, f.term, global_scope, &mut var_map)
                .unwrap_or_else(|errs| {
                    panic!(
                        "query pattern `{pattern}` failed to convert: {:?}",
                        errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
                    )
                });
        }
    }
    panic!("query pattern `{pattern}` produced no fact item");
}

/// The goal of the query `pattern`, typed as [`query_pattern_term`] types it, as the occurrence
/// the typing read: for a test reading the goal's STRUCTURE (`load::query_goal_as_written`,
/// `load::query_passed_dictionaries`, `TermView::head`). It runs as `query_pattern_term`'s query.
#[allow(dead_code)]
pub fn query_pattern(kb: &mut KnowledgeBase, pattern: &str) -> anthill_core::kb::load::QueryPattern {
    query_pattern_term(kb, pattern)
        .occurrence(0)
        .cloned()
        .expect("a written query's typed goal is an occurrence")
}

/// What converting the query `pattern` refuses, rendered — empty when it converts. The scan
/// must be clean, as [`query_pattern_term`] asserts; a query's typer-free checks, such as a
/// call that does not fill its operation's parameters, are made by the conversion.
#[allow(dead_code)]
pub fn query_pattern_refusals(kb: &mut KnowledgeBase, pattern: &str) -> Vec<String> {
    let parsed = parse::parse(&format!("fact {pattern}")).expect("parse query pattern");
    let errs = load::scan_query_definitions(kb, &[&parsed]);
    assert!(errs.is_empty(), "query pattern `{pattern}` failed to scan: {errs:?}");
    let anthill_core::parse::ir::Item::Fact(fact) = &parsed.items[0] else {
        panic!("query pattern `{pattern}` produced no fact item");
    };
    let scope = kb.global_scope();
    let mut var_map = std::collections::HashMap::new();
    match load::convert_query_term(kb, &parsed, fact.term, scope, &mut var_map) {
        Ok(_) => Vec::new(),
        Err(errors) => errors.iter().map(|e| e.to_string()).collect(),
    }
}

/// Several query goals, as [`query_pattern_term`] converts one, sharing their variables, typed
/// together as one written query: the typed query (077 S3.5c).
#[allow(dead_code)]
pub fn query_goals(
    kb: &mut KnowledgeBase,
    patterns: &[&str],
) -> anthill_core::kb::TypedQuery {
    let src: String = patterns.iter().map(|p| format!("fact {p}\n")).collect();
    let parsed = parse::parse(&src).expect("parse query goals");
    let errs = load::scan_query_definitions(kb, &[&parsed]);
    assert!(
        errs.is_empty(),
        "query goals {patterns:?} failed to scan: {:?}",
        errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
    );
    let global_scope = kb.global_scope();
    let mut var_map = std::collections::HashMap::new();
    let ids: Vec<_> = parsed
        .items
        .iter()
        .filter_map(|item| match item {
            anthill_core::parse::ir::Item::Fact(f) => Some(f.term),
            _ => None,
        })
        .collect();
    // One query: its goals typed together, as a rule body's are (proposal 073 §6.2).
    let goals = load::convert_query_terms(kb, &parsed, &ids, global_scope, &mut var_map)
        .unwrap_or_else(|errs| {
            panic!(
                "query goals {patterns:?} failed to convert: {:?}",
                errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
            )
        });
    assert_eq!(goals.len(), patterns.len(), "one goal per pattern");
    goals
}

/// Goals built at run time from `patterns`, its names written in full: converted as a query's
/// goals are, and typed by no load ([`load::convert_patterns_untyped`]). The raw doors type them
/// where they are asked (`kb.resolve`), as a written query is typed (077 S3.5c), refusals
/// included: what a row driving that typing asks.
#[allow(dead_code)]
pub fn run_time_goals(
    kb: &mut KnowledgeBase,
    patterns: &[&str],
) -> Vec<anthill_core::kb::load::QueryPattern> {
    let src: String = patterns.iter().map(|p| format!("fact {p}\n")).collect();
    let parsed = parse::parse(&src).expect("parse run-time goals");
    let errs = load::scan_query_definitions(kb, &[&parsed]);
    assert!(errs.is_empty(), "run-time goals {patterns:?} failed to scan: {errs:?}");
    let global_scope = kb.global_scope();
    let mut var_map = std::collections::HashMap::new();
    let ids: Vec<_> = parsed
        .items
        .iter()
        .filter_map(|item| match item {
            anthill_core::parse::ir::Item::Fact(f) => Some(f.term),
            _ => None,
        })
        .collect();
    let goals = load::convert_patterns_untyped(kb, &parsed, &ids, global_scope, &mut var_map)
        .unwrap_or_else(|errs| {
            panic!(
                "run-time goals {patterns:?} failed to convert: {:?}",
                errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
            )
        });
    assert_eq!(goals.len(), patterns.len(), "one goal per pattern");
    goals
}

/// [`run_time_goals`] of one pattern.
#[allow(dead_code)]
pub fn run_time_goal(kb: &mut KnowledgeBase, pattern: &str) -> anthill_core::kb::load::QueryPattern {
    run_time_goals(kb, &[pattern]).remove(0)
}

/// The answers of the goal built at run time from `pattern` ([`run_time_goal`]), asked at the raw
/// door, which types it where it is asked (077 S3.5c): each as `(its last positional's `Int64`,
/// the answer is definite)`, sorted, beside the faults the search raised. A refusal fails the
/// test, naming it.
#[allow(dead_code)]
pub fn run_time_last_ints(kb: &mut KnowledgeBase, pattern: &str) -> (Vec<(Option<i64>, bool)>, Vec<String>) {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let goal = run_time_goal(kb, pattern);
    let last = match TermView::head(&goal, kb) {
        ViewHead::Functor { pos_arity, .. } if pos_arity > 0 => TermView::pos_arg(&goal, kb, pos_arity - 1)
            .expect("the last argument is readable")
            .to_value(),
        other => panic!("`{pattern}` is no application with an argument: {other:?}"),
    };
    let (sols, stats) = kb
        .resolve_with_stats(&[goal], &anthill_core::kb::resolve::ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("`{pattern}` built at run time is refused: {refused}"));
    let mut out: Vec<(Option<i64>, bool)> = sols
        .iter()
        .map(|sol| {
            let v = kb.reify_value(&last, &sol.subst);
            (scalar_int(kb, &v), sol.is_definite())
        })
        .collect();
    out.sort_unstable();
    (out, stats.errors.iter().map(|e| e.message.clone()).collect())
}

/// [`query_pattern_functor`]'s answer as a qualified name — what a suite asserting
/// WHERE a spelling lands wants (`wi040`, `wi752`).
#[allow(dead_code)]
pub fn query_pattern_functor_qn(kb: &mut KnowledgeBase, pattern: &str) -> String {
    let sym = query_pattern_functor(kb, pattern);
    kb.qualified_name_of(sym).to_string()
}

/// WI-995 — supply imports the way `anthill query -i <ns>` does: through the
/// INVOCATION, not through a file.
///
/// Since imports became file-local, a top-level `import ns.*` written into a PROGRAM
/// source is local to that source, so it no longer reaches a query pattern or a
/// host-supplied name — those have no file to be local to. The `-i` flag is the channel
/// that does reach them, because it belongs to the run rather than to any file
/// ([`load::ImportAttribution::Invocation`]). This is the in-process spelling of it, so
/// a test that means "the query is run with these namespaces in scope" says exactly
/// that instead of relying on a program file's imports leaking outward.
///
/// Each `spec` is a flag body as the CLI takes it — `"wi907.alpha.*"`, `"a.b.{X}"`.
#[allow(dead_code)]
pub fn supply_invocation_imports(kb: &mut KnowledgeBase, specs: &[&str]) {
    for spec in specs {
        let src = format!("import {spec}\n");
        let parsed = parse::parse(&src).unwrap_or_else(|e| panic!("parse `-i {spec}`: {e:?}"));
        let ids = load::register_sources(kb, &[&parsed]);
        // `SourceRole::Query` — this is the in-process spelling of a `-i` FLAG, which
        // belongs to the query run and declares nothing (WI-20260821-RDGQC).
        let errs = load::scan_definitions_with_sources(
            kb,
            &[&parsed],
            &ids,
            load::ImportAttribution::Invocation,
            load::SourceRole::Query,
        );
        assert!(errs.is_empty(), "`-i {spec}` did not resolve: {errs:?}");
    }
}

/// Mount an empty in-memory extent under `name` — the live `resolve_name_in_global`
/// caller, since `register_extent_owner` resolves every `owned()` name to a `Symbol`.
/// WI-907: lifted at the second copy (`wi908_global_name_ladder_test` was the first);
/// the mount seam has already moved once under it (WI-797's `ResidentCollision`).
#[allow(dead_code)]
pub fn mount_extent(
    kb: &mut KnowledgeBase,
    name: &str,
) -> Result<(), anthill_core::kb::extent::ExtentRegError> {
    use anthill_core::kb::extent::{ArgKey, InMemoryExtentSource};
    let key = ArgKey::Named(kb.intern("id"));
    let src = InMemoryExtentSource::new(kb, name, key, vec![]).expect("no rows to key");
    kb.register_extent_owner(Box::new(src)).map(|_| ())
}

/// WI-1023 — a KB whose only rules are ALTERNATIVES FOR ONE GOAL, each binding
/// the goal's var to an arbitrary `Value` carrier. Returns `(kb, the goal's var
/// TERM, the goal TERM)`.
///
/// The gadget is `resolve_sort_instantiation_param(SortView(T: <v>), T, ?out)`,
/// which hands `?out` the `SortView`'s `T` slot **in that value's own carrier**
/// (`finish_result_value`, WI-1015). Splicing an arbitrary `Value` into that slot
/// is how a test puts an arbitrary carrier into σ.
///
/// TWO PROPERTIES THE CALLERS DEPEND ON, both learned the hard way:
///
///  - **The alternatives are for ONE goal.** Historically load-bearing: dedup used to
///    fingerprint the NEAREST ancestor ChoicePoint's goal, so two routes reached
///    through a disjunction in a rule BODY were keyed on that body goal (whose two
///    answers genuinely differ) and measured nothing — WI-1016's first shape.
///    WI-FFPGD moved the projection onto the QUERY's goals, which would catch the
///    body-disjunction shape too, so the constraint is no longer needed for
///    correctness. It is KEPT because the shape it produces is the simplest one that
///    isolates a carrier: a builtin-only body pushes no ChoicePoint and adds no
///    intermediate goal, so `wi1023_p(?x)` is both the head goal and the whole
///    query, and a row's count moves only with the carrier under test.
///  - **`build` mints inside THIS kb.** A `Symbol` indexes one KB's symbol table and
///    a `TermId` one KB's term store, so a value built elsewhere names something
///    else entirely — a mistake that reads as a green `assert_ne!` on carriers that
///    were never the pair they claimed to be.
///
/// Each inner `Vec` is one alternative: its LAST value lands in the head var (so it
/// is goal-reachable) and any earlier ones in rule-local vars the goal never
/// mentions — the domain distinction answer dedup's two guards turn on.
#[allow(dead_code)]
pub fn one_goal_carrier_fixture(
    functor_name: &str,
    build: impl FnOnce(&mut KnowledgeBase) -> Vec<Vec<eval::Value>>,
) -> (
    KnowledgeBase,
    anthill_core::kb::term::TermId,
    anthill_core::kb::term::TermId,
) {
    use anthill_core::kb::node_occurrence::{Expr, NodeOccurrence};
    use anthill_core::kb::term::{Term, Var};
    use anthill_core::kb::ClauseKind;
    use anthill_core::span::{SourceId, SourceSpan};
    use eval::Value;
    use smallvec::SmallVec;
    use std::rc::Rc;

    let mut kb = load_kb_with("namespace test.wi1023_fixture\nend\n");
    let alternatives = build(&mut kb);
    assert!(
        !alternatives.is_empty(),
        "a fixture with no alternative measures nothing"
    );

    let domain = kb.intern("test");
    let span = SourceSpan::new(SourceId::from_raw(0), 0, 4);
    let p = kb.intern(functor_name);
    let sort_view = kb.intern("SortView");
    let t_param = kb.intern("T");
    let rsip = kb.resolve_symbol("anthill.reflect.resolve_sort_instantiation_param");

    for slots in alternatives {
        let v = {
            let n = kb.intern("?v");
            kb.fresh_var(n)
        };
        let v_term = kb.alloc(Term::Var(Var::Global(v)));
        let head = kb.alloc(Term::Fn {
            functor: p,
            pos_args: SmallVec::from_elem(v_term, 1),
            named_args: SmallVec::new(),
        });
        let last = slots.len() - 1;
        let body: Vec<Rc<NodeOccurrence>> = slots
            .into_iter()
            .enumerate()
            .map(|(i, slot)| {
                let out = if i == last {
                    v
                } else {
                    let n = kb.intern("?w");
                    kb.fresh_var(n)
                };
                let inst = Value::Entity {
                    functor: sort_view,
                    pos: Rc::from(Vec::<Value>::new()),
                    named: Rc::from(vec![(t_param, slot)]),
                };
                NodeOccurrence::new_expr(
                    Expr::Apply {
                        recv_type: None,
                        functor: rsip,
                        pos_args: vec![
                            NodeOccurrence::new_expr(Expr::Spliced(inst), span, None),
                            NodeOccurrence::new_expr(
                                Expr::Spliced(Value::SymbolRef(t_param)),
                                span,
                                None,
                            ),
                            NodeOccurrence::new_expr(Expr::Var(Var::Global(out)), span, None),
                        ],
                        named_args: Vec::new(),
                        type_args: Vec::new(),
                    },
                    span,
                    None,
                )
            })
            .collect();
        kb.assert_rule_debruijn_with_nodes(
            Value::term(head),
            body,
            ClauseKind::Rule,
            domain,
            None,
            ClauseLabel::Runtime,
        );
    }

    let q = {
        let n = kb.intern("?q");
        kb.fresh_var(n)
    };
    let q_term = kb.alloc(Term::Var(Var::Global(q)));
    let goal = kb.alloc(Term::Fn {
        functor: p,
        pos_args: SmallVec::from_elem(q_term, 1),
        named_args: SmallVec::new(),
    });
    (kb, q_term, goal)
}

/// WI-1045 — a requirement dictionary `Dictionary(subs…, impl: impl_sym)`, the
/// one construction path a test has.
///
/// WI-867: the UNCHECKED constructor on purpose — these fixtures drive the value
/// carrier (a projection reading slot `k`, `Dictionary.impl` reading a symbol back),
/// where the (spec, provider) pair is not a claim about any spec and a layout would be
/// a fiction invented to satisfy. A host builds no evidence: its call is typed, and the
/// typer builds the call's dictionaries (`Interpreter::call`).
///
/// It goes through the interpreter rather than assembling a
/// `Value::Entity` by hand ON PURPOSE: a test that spelled the functor and the
/// `impl` key itself would keep passing if the production spelling moved, which
/// is exactly the drift `dictionary_view_syms` exists to make impossible.
/// Panics in a KB that never loaded `anthill.realization.runtime` — for a test
/// that is a broken fixture, not a state to handle.
#[allow(dead_code)]
pub fn dict(
    interp: &Interpreter,
    impl_sym: anthill_core::intern::Symbol,
    subs: impl IntoIterator<Item = eval::value::Dictionary>,
) -> eval::value::Dictionary {
    interp
        .alloc_dictionary_unchecked(impl_sym, subs)
        .expect("the loaded stdlib declares anthill.realization.runtime.Dictionary")
}

/// WI-20261216-P0R3N — [`dict`] for a dictionary OF `spec`, holding what `impl_sym` runs for
/// each of its operations: a dispatch through it reads the implementation as one through a
/// typer-built dictionary does. [`dict`]'s is a dictionary of no spec, which dispatches nothing.
pub fn spec_dict(
    interp: &Interpreter,
    spec: anthill_core::intern::Symbol,
    impl_sym: anthill_core::intern::Symbol,
    subs: impl IntoIterator<Item = eval::value::Dictionary>,
) -> eval::value::Dictionary {
    interp
        .alloc_spec_dictionary_unchecked(spec, impl_sym, subs)
        .unwrap_or_else(|why| panic!("a dictionary of the spec: {why}"))
}

/// WI-1045 — the dictionary IR CONSTRUCTION node,
/// `Dictionary(sub₀ … subₙ₋₁, impl: impl_sym)`.
///
/// ONE SPELLING with the value (`requirement-channel.md` §9): same functor, same
/// key set. This resolves both names the way the typer's `build_dictionary_term`
/// does — the QUALIFIED accessor for `impl`, not a bare `intern("impl")`, which
/// is a different symbol and would build a node the materializer reads as having
/// no `impl` at all.
#[allow(dead_code)]
pub fn dict_term(
    kb: &mut KnowledgeBase,
    impl_sym: anthill_core::intern::Symbol,
    subs: &[anthill_core::kb::term::TermId],
) -> anthill_core::kb::term::TermId {
    use anthill_core::kb::term::Term;
    let ctor = kb
        .try_resolve_symbol("anthill.realization.runtime.Dictionary")
        .expect("the loaded stdlib declares anthill.realization.runtime.Dictionary");
    let impl_key = kb
        .try_resolve_symbol("anthill.realization.runtime.Dictionary.impl")
        .expect("the loaded stdlib declares Dictionary.impl");
    let impl_ref = kb.alloc(Term::Ref(impl_sym));
    kb.alloc(Term::Fn {
        functor: ctor,
        pos_args: subs.iter().copied().collect(),
        named_args: smallvec::SmallVec::from_slice(&[(impl_key, impl_ref)]),
    })
}

/// WI-20261216-P0R3N — [`dict_term`] holding `ops`, the `(spec op, implementation)` pairs a
/// dispatch through it reads: a hand-built dictionary dispatches only what its `ops` name, as a
/// typer-built one does.
#[allow(dead_code)]
pub fn dict_term_with_ops(
    kb: &mut KnowledgeBase,
    impl_sym: anthill_core::intern::Symbol,
    subs: &[anthill_core::kb::term::TermId],
    ops: &[(anthill_core::intern::Symbol, anthill_core::intern::Symbol)],
) -> anthill_core::kb::term::TermId {
    use anthill_core::kb::term::Term;
    let bare = dict_term(kb, impl_sym, subs);
    let Term::Fn {
        functor,
        pos_args,
        mut named_args,
    } = kb.get_term(bare).clone()
    else {
        unreachable!("`dict_term` builds an application")
    };
    let ops_key = kb
        .try_resolve_symbol("anthill.realization.runtime.Dictionary.ops")
        .expect("the loaded stdlib declares Dictionary.ops");
    let pair = |op, implementation| eval::Value::Tuple {
        pos: std::rc::Rc::from([eval::Value::SymbolRef(op), eval::Value::SymbolRef(implementation)]),
        named: std::rc::Rc::from([]),
    };
    let value = eval::Value::Tuple {
        pos: ops.iter().map(|&(op, implementation)| pair(op, implementation)).collect(),
        named: std::rc::Rc::from([]),
    };
    let ops_term = anthill_core::kb::node_occurrence::value_to_term(kb, &value).expect("a tuple of symbols is a term");
    named_args.push((ops_key, ops_term));
    // A dictionary's keys in the order every builder writes them: by symbol.
    named_args.sort_by_key(|(k, _)| k.to_bits());
    kb.alloc(Term::Fn {
        functor,
        pos_args,
        named_args,
    })
}

/// A type application read through the view, whatever carries it: its base sort and its
/// bindings, each `(parameter, argument)` — `Cell[V = Int64]` is `(Cell, [(V, Int64)])`.
/// `None` for a value that is no application with bindings.
#[allow(dead_code)]
pub fn type_application(
    kb: &KnowledgeBase,
    v: &eval::Value,
) -> Option<(anthill_core::intern::Symbol, Vec<(anthill_core::intern::Symbol, eval::Value)>)> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let ViewHead::Functor {
        functor,
        pos_arity: 0,
        named_arity,
    } = v.head(kb)
    else {
        return None;
    };
    if named_arity == 0 {
        return None;
    }
    let bindings = v
        .named_keys(kb)
        .into_iter()
        .map(|k| {
            let arg = v
                .named_arg(kb, k)
                .expect("a view reports a child for every key it lists")
                .to_value();
            (k, arg)
        })
        .collect();
    Some((functor, bindings))
}

/// The short name of the sort a value names bare, read through the view — `Int64` for the
/// type `Int64` on any carrier. `None` for anything else.
#[allow(dead_code)]
pub fn bare_sort_name(kb: &KnowledgeBase, v: &eval::Value) -> Option<String> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    match v.head(kb) {
        ViewHead::Ident(s)
        | ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => Some(kb.local_name_of(s).to_string()),
        _ => None,
    }
}

/// `Cell` — what a BARE nominal type evaluates to, read through the view. Proposal 055 §7:
/// the bare sort, not an application with bindings.
#[allow(dead_code)]
pub fn assert_bare_cell(kb: &KnowledgeBase, v: &eval::Value, what: &str) {
    assert_eq!(
        bare_sort_name(kb, v).as_deref(),
        Some("Cell"),
        "{what}: expected the bare sort `Cell`, got {v:?}"
    );
}

/// `Cell[V = Int64]` — the parameterized type an APPLIED nominal type evaluates to, read
/// through the view, argument included (the argument is classified by the same loader rule,
/// so a row that stopped at the head would not notice it going back to a var-ref).
#[allow(dead_code)]
pub fn assert_applied_cell(kb: &KnowledgeBase, v: &eval::Value, what: &str) {
    let Some((functor, named)) = type_application(kb, v) else {
        panic!("{what}: expected `Cell[V = Int64]`, got {v:?}");
    };
    assert_eq!(kb.local_name_of(functor), "Cell", "{what}: the head sort");
    assert_eq!(named.len(), 1, "{what}: one type argument");
    assert_eq!(kb.local_name_of(named[0].0), "V", "{what}: the label");
    assert_eq!(
        bare_sort_name(kb, &named[0].1).as_deref(),
        Some("Int64"),
        "{what}: V binds Int64, got {:?}",
        named[0].1
    );
}
