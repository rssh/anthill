use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};

use anthill_core::codegen::{collect_sorts, generate_rust_with_context};
use anthill_core::fs_util;
use anthill_core::intern::{ResolveResult, ScopeId, GLOBAL_SCOPE_NAME};
use anthill_core::kb::load::{self, FileSourceResolver, QueryPattern};
use anthill_core::kb::resolve::{ResolveConfig, Solution};
use anthill_core::kb::term::VarId;
use anthill_core::kb::{KnowledgeBase, ProgramClause, ProgramClauseMatch};
use anthill_core::parse;
use anthill_core::parse::error::ParseError;
use anthill_core::parse::ir::{Item, ParseTermId, ParsedFile};
use anthill_core::persistence::print::TermPrinter;
use anthill_core::persistence::term_ser;

mod check;
mod prove;
mod run;
mod witness;

// ── CLI types ───────────────────────────────────────────────────────

#[derive(Parser)]
#[command(
    name = "anthill",
    about = "Anthill language toolkit",
    version = anthill_version::clap_version!()
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Generate host-language code from .anthill sources
    Codegen {
        #[command(subcommand)]
        target: CodegenTarget,
    },
    /// Load .anthill files into the knowledge base and report stats
    Load(LoadArgs),
    /// Query the knowledge base
    Query(QueryArgs),
    /// Check constraints (scaffold)
    Check(CheckArgs),
    /// Run an anthill program (entry via `requires anthill.cli.Main`)
    Run(run::RunArgs),
    /// Discharge proof obligations declared via `proof <rule> by ...` blocks
    Prove(ProveArgs),
}

#[derive(Subcommand)]
enum CodegenTarget {
    /// Generate Rust skeleton code (traits, structs, enums)
    Rust(RustCodegenArgs),
    /// Generate a C++17/20 namespace header from anthill specs
    Cpp(CppCodegenArgs),
    /// Scaffold a complete C++ controller project (Makefile + copies
    /// of hand-authored sources alongside generated headers)
    CppProject(CppProjectArgs),
    /// Bundle anthill sources into a Rust crate (`rust+anthill` profile).
    /// Emits a self-contained crate that embeds the spec and dispatches
    /// the named entry op via the interpreter at runtime.
    Bundle(BundleArgs),
}

#[derive(Parser)]
struct BundleArgs {
    /// .anthill source files / directories to bundle. Every `.anthill`
    /// file under the given paths is vendored into the output crate.
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    /// Output directory for the generated crate. Created if absent;
    /// existing files in it are overwritten without warning.
    #[arg(short, long)]
    output_dir: PathBuf,

    /// Crate name (and binary name) for the generated project.
    #[arg(short = 'n', long = "name")]
    project_name: String,

    /// Operation qualified name to dispatch as `main(args: List[String]) -> Int`.
    /// Example: `my.app.main`.
    #[arg(short, long)]
    entry: String,

    /// One-line description for the generated `Cargo.toml`. Omitted from
    /// the emitted manifest when not set. Cargo (and `cargo publish`)
    /// reject empty quoted descriptions, so leave this off rather than
    /// passing an empty string.
    #[arg(long)]
    description: Option<String>,

    /// Reference anthill-core via a git URL instead of a local path. When
    /// set, the generated Cargo.toml uses `{ git = ..., rev = ... }`. The
    /// resulting bundle is portable across machines (build needs git +
    /// network, but no local checkout). Must be paired with `--git-rev`.
    #[arg(long = "git-url", requires = "git_rev")]
    git_url: Option<String>,

    /// Pin the git dependency to this commit / tag / branch ref. Must
    /// be paired with `--git-url`.
    #[arg(long = "git-rev", requires = "git_url")]
    git_rev: Option<String>,
}

#[derive(Parser)]
struct CppCodegenArgs {
    /// .anthill source files / directories to load (in addition to
    /// the embedded stdlib).
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    /// Anthill namespace to emit. Produces its header (`anthill.a.b` →
    /// `anthill_a_b.hpp`) covering all entities, sum sorts, and traits
    /// classes declared directly under the namespace, plus the header of
    /// every namespace that one references, transitively.
    #[arg(short = 'n', long = "namespace")]
    namespace: String,

    /// Output directory. Headers land here; `anthill_runtime.hpp` is
    /// copied alongside.
    #[arg(short, long, default_value = "./generated")]
    output_dir: PathBuf,

    /// Print emitted contents to stdout instead of writing files.
    #[arg(long)]
    dry_run: bool,
}

#[derive(Parser)]
struct CppProjectArgs {
    /// .anthill source files / directories to load.
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    /// Anthill namespace selecting the controller targets: every
    /// `fact Generated(kind: "controller", language: "cpp")` whose source
    /// lies at or under it — or, when none is declared, every traits class
    /// directly under it. Each controller gets the header of the namespace
    /// declaring it plus every header that one includes.
    #[arg(short = 'n', long = "namespace")]
    namespace: String,

    /// Directory holding hand-authored C++ sources to copy verbatim
    /// into each generated controller folder (e.g. `mavic_base.cpp`,
    /// `*_main.cpp`). Files are copied byte-for-byte; the generated
    /// Makefile compiles them alongside the generated header.
    #[arg(long = "cpp-sources", default_value = "./cpp")]
    cpp_sources: PathBuf,

    /// Directory holding `.wbt` world files (and any other Webots
    /// project assets) to copy into `<output>/worlds/` verbatim.
    /// Optional — when the directory doesn't exist, no worlds are
    /// copied and the user must drop a `.wbt` in by hand before
    /// launching Webots.
    #[arg(long = "worlds-dir", default_value = "./worlds")]
    worlds_dir: PathBuf,

    /// Output directory for the generated project. One subdirectory
    /// per controller, each self-contained (sources + Makefile + a
    /// copy of every generated header it includes) so the result drops
    /// into a fresh Webots install without requiring any reference
    /// project.
    #[arg(short, long, default_value = "./generated")]
    output_dir: PathBuf,

    /// Print intended actions without writing files.
    #[arg(long)]
    dry_run: bool,
}

/// The settings of a load, for every command that loads a program ([`load::LoadOptions`]).
#[derive(clap::Args, Clone, Copy, Debug)]
pub(crate) struct LoadSettings {
    /// The most `@[simp]` rewrites a chain may take at one call. A call an equation still
    /// applies to after this many rewrites is a load error.
    #[arg(long = "simp-limit", value_name = "N", default_value_t = load::DEFAULT_SIMP_LIMIT)]
    simp_limit: std::num::NonZeroUsize,
}

impl LoadSettings {
    /// The load's options: these settings, and the defaults for the rest.
    pub(crate) fn options(&self) -> load::LoadOptions {
        load::LoadOptions {
            simp_limit: self.simp_limit,
            ..Default::default()
        }
    }
}

#[derive(Parser)]
struct ProveArgs {
    /// .anthill source files / directories to load (in addition to
    /// the embedded stdlib).
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    #[command(flatten)]
    load: LoadSettings,

    /// Discharge only this proof (qualified rule name, e.g.
    /// `anthill.examples.lf1.safety.lower_violation`). When omitted,
    /// discharges every proof in the loaded KB.
    #[arg(long = "rule")]
    rule: Option<String>,

    /// External solver binary to invoke for `by z3` strategies.
    /// Default `z3`. Override for non-standard installs or alt-prover
    /// experiments.
    #[arg(long, default_value = "z3")]
    solver: String,

    /// Print emitted SMT-LIB to stdout instead of running the solver.
    /// Useful for debugging or when `z3` isn't on $PATH.
    #[arg(long)]
    dry_run: bool,

    /// Print extra progress info.
    #[arg(short, long)]
    verbose: bool,

    /// Bypass the proof cache for this run — every proof goes to the
    /// solver. (Cache reads AND writes are disabled.)
    #[arg(long = "no-cache")]
    no_cache: bool,

    /// Force re-run of every proof and overwrite cached entries.
    /// Useful after a solver upgrade or when debugging stale results.
    #[arg(long = "refresh-cache")]
    refresh_cache: bool,

    /// Print cached entries (key, verdict, age) for the loaded KB and
    /// exit. No proofs are dispatched.
    #[arg(long = "show-cache")]
    show_cache: bool,

    /// Override the cache root directory. Default: XDG cache (e.g.
    /// `~/.cache/anthill/` on Linux, `~/Library/Caches/anthill/` on
    /// macOS). Also honoured: `$ANTHILL_CACHE_DIR`.
    #[arg(long = "cache-dir")]
    cache_dir: Option<PathBuf>,

    /// Garbage-collect cache entries older than N days for the
    /// current project's subtree, then exit.
    #[arg(long = "gc-cache")]
    gc_cache: Option<u32>,

    /// After the run, print a summary of cache hits / misses / writes.
    #[arg(long = "stats")]
    stats: bool,
}

#[derive(Parser)]
struct RustCodegenArgs {
    /// .anthill files or directories to process
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    /// Output directory for generated .rs files
    #[arg(short, long, default_value = "./generated")]
    output_dir: PathBuf,

    /// Print what would be generated without writing files
    #[arg(long)]
    dry_run: bool,
}

#[derive(Parser)]
struct LoadArgs {
    /// .anthill files or directories to load
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    #[command(flatten)]
    load: LoadSettings,

    /// Additional import names to load (e.g. anthill.prelude.List)
    #[arg(short = 'i', long = "import")]
    imports: Vec<String>,

    /// Print verbose output
    #[arg(long)]
    verbose: bool,

    /// Do not auto-include the embedded standard library. By default
    /// `anthill load` loads the stdlib first, on its own, so that prelude /
    /// reflect / realization references resolve, and the requested paths
    /// after it, as a program. With this flag the paths are ONE load: a
    /// standard library named among them is loaded together with the rest,
    /// which is then part of the library and not a program over it.
    #[arg(long = "no-stdlib")]
    no_stdlib: bool,
}

#[derive(Parser)]
struct QueryArgs {
    /// Inline query pattern (e.g. 'EntityOf(?x, List)')
    pattern: Option<String>,

    #[command(flatten)]
    load: LoadSettings,

    /// Read queries from a .anthill file (imports + fact declarations)
    #[arg(long)]
    query_file: Option<PathBuf>,

    /// Import names into query scope (e.g. -i anthill.prelude.List, or
    /// -i anthill.prelude.* for every name in it — an `-i` flag reads exactly as
    /// the same `import` line in source does, WI-1089)
    #[arg(short = 'i', long = "import")]
    imports: Vec<String>,

    /// .anthill files or directories to load into the KB
    #[arg(short = 'p', long = "path", required = true)]
    paths: Vec<PathBuf>,

    /// Query mode
    #[arg(long, default_value = "pattern")]
    mode: QueryMode,

    /// Maximum number of results (0 = unlimited)
    #[arg(long, default_value = "100")]
    max_results: usize,

    /// SLD resolution (the default since WI-767; flag kept for compatibility)
    #[arg(long)]
    resolve: bool,

    /// Match KB fact/rule heads structurally instead of resolving. A rule is
    /// listed as its head with fresh variables — its body is NOT evaluated.
    #[arg(long = "match", conflicts_with = "resolve")]
    match_heads: bool,

    /// The deepest a goal may be NESTED (default 100): a goal opened from a
    /// clause's body is one deeper than the goal the clause answered, and every
    /// other goal keeps its own depth (WI-20261115-0WT09). Resolution-only, so an
    /// explicit value is refused — not silently dropped — under --match
    /// or a listing mode; `Option` keeps "user passed it" detectable.
    #[arg(long)]
    max_depth: Option<usize>,

    /// FUEL: the most steps the whole search may take, across every branch
    /// (WI-20261115-0WT09; default `anthill_core::kb::resolve::DEFAULT_MAX_STEPS`).
    /// Out of it the search stops, and a missing answer is UNDECIDED. Resolution-only,
    /// refused where --max-depth is.
    #[arg(long)]
    max_steps: Option<u64>,

    /// Answer from the given paths ALONE, without the embedded stdlib. WI-1047:
    /// the stdlib is included by DEFAULT (as it already was for `check`) — this
    /// is the opt-out, and the same spelling `check` uses. The paths are then
    /// ONE load, a standard library named among them included.
    #[arg(long)]
    no_stdlib: bool,
}

/// Default SLD depth budget for `query` (the pre-WI-767 `--max-depth` default).
const DEFAULT_QUERY_DEPTH: usize = 100;

/// A listing mode selects by a NAME, read through the top-level ladder — with
/// ONE argument that is not, `--mode domain '<global>'` (see that arm; WI-923).
///
/// There is deliberately no mode selecting by a clause's `sort` key (WI-921).
/// Two reasons, and each alone is sufficient. The key is not a classification
/// fit to publish: it spans clause-kind tags (`Fact`, `Rule`, …) and user sorts
/// at once, so a selector over it answered "no clauses" about declared sorts
/// that had some — WI-922 owns unpicking it. And "a declared sort's clauses" is
/// not a dimension at all but `head functor ∈ constructors(S)`, a family inside
/// the FUNCTOR one: get the constructors (`--mode domain <sort>`, or the pattern
/// `SortInfo(name: ?s, constructors: ?c)`), then `--mode functor` each.
#[derive(Clone, ValueEnum)]
enum QueryMode {
    /// Resolve a goal pattern via SLD (or head-match it under --match)
    Pattern,
    /// List clauses by functor name, resolved at the top level (`-i` applies)
    Functor,
    /// List clauses in a domain, resolved at the top level (`-i` applies).
    /// For clauses outside any namespace, name the top-level scope: `'<global>'`
    Domain,
}

#[derive(Parser)]
struct CheckArgs {
    /// .anthill files or directories to check
    #[arg(required = true)]
    paths: Vec<PathBuf>,

    #[command(flatten)]
    load: LoadSettings,

    /// Skip the witness-replay step; only verify state-hash and
    /// structural integrity. Faster but doesn't catch a Z3-says-
    /// different-now drift; mainly useful as a smoke-test in
    /// pre-commit hooks.
    #[arg(long, conflicts_with = "deep")]
    shallow: bool,

    /// Full witness replay (the default). Specified explicitly when
    /// pairing with `--report-stale` etc. — if neither --shallow
    /// nor --deep is set, --deep semantics apply.
    #[arg(long)]
    deep: bool,

    /// List stale ProofRecords (state-hash differs from current KB
    /// state) without re-running the witness check. Useful as the
    /// "what would change?" query before a `prove --refresh-cache`.
    #[arg(long)]
    report_stale: bool,

    /// List every ProofRecord whose witness tree contains a
    /// TrustedAxiom — surfaces the trust dependencies a project
    /// has accumulated.
    #[arg(long)]
    report_trust: bool,

    /// Restrict checking to ProofRecords whose rule QN matches the
    /// glob. Standard glob syntax (`*` matches any segment chars
    /// including `.`). Repeatable to combine multiple patterns.
    #[arg(long)]
    filter: Vec<String>,

    /// Solver binary used for SmtDischarge replay. Default `z3`.
    #[arg(long, default_value = "z3")]
    solver: String,

    /// WI-564: treat any relied-upon proof that is not verified — failed,
    /// refuted, or unconfirmable because the solver is unavailable / timed out —
    /// as a hard error rather than a warning. By default `check` chains the
    /// proof-discharge pass and degrades to a loud warning (so a z3-less dev/CI
    /// run still completes); this flag makes the gate airtight for CI.
    #[arg(long = "require-proofs")]
    require_proofs: bool,
}

// ── File collection ─────────────────────────────────────────────────
//
// The recursive directory walk itself is `anthill_core::fs_util` (WI-747); only
// the per-command POLICY — which paths count as an error — stays here. `load`
// errors on a path it was told to load but cannot; a directory-read fault from
// the walk joins those in the same `Vec<String>`.

/// `.anthill` sources from the named paths. A path that does not exist, or a
/// file without the `.anthill` extension, is an error — `anthill load` was told
/// to load it.
fn collect_anthill_files(paths: &[PathBuf]) -> Result<Vec<PathBuf>, Vec<String>> {
    let mut files = Vec::new();
    let mut errors = Vec::new();

    for path in paths {
        if !path.exists() {
            errors.push(format!("path does not exist: {}", path.display()));
            continue;
        }
        if path.is_dir() {
            if let Err(e) = fs_util::collect_files_recursive(path, &["anthill"], &mut files) {
                errors.push(e);
            }
        } else if fs_util::has_extension(path, &["anthill"]) {
            files.push(path.clone());
        } else {
            errors.push(format!("not an .anthill file: {}", path.display()));
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    files.sort();
    files.dedup();
    Ok(files)
}

/// The conventional data-file stem. A directory's `anthill.toml` / `anthill.json`
/// — and nothing else on disk — is read as anthill data (proposal 021 names this
/// file; see [`conventional_data_files`]).
const DATA_STEM: &str = "anthill";

/// The data files of the named paths: `<dir>/anthill.{toml,json}` for each path
/// that is a DIRECTORY. Not recursive, and no other name qualifies.
///
/// WI-746 — data is OPT-IN, by convention rather than by discovery. This used to
/// walk each directory recursively and claim EVERY `.toml`/`.json` under it,
/// which conflated "in the directory" with "addressed to us": pointing `anthill
/// load` at this repo's root read and parsed 1620 files, 1588 of them Cargo
/// build-cache fingerprints, to find zero data files. Worse, intent was
/// unobservable — a `Cargo.toml` and a genuine-but-malformed data file are
/// indistinguishable once you are guessing from shape — so WI-744 had to sniff
/// for a `meta.entity` envelope and SILENTLY skip anything without one. That
/// bought quiet at the cost of dropping two things it should have shouted about:
/// a data file with a syntax error (no parse ⇒ no envelope ⇒ "not ours"), and one
/// whose author forgot the envelope.
///
/// A fixed name dissolves both. `anthill.toml` is not a name a foreign project
/// picks by accident, so a file sitting at one IS a declaration — and every fault
/// in it is reported loudly (see the load site in [`load_kb_with_stdlib`]). The
/// envelope sniff is gone with the walk that needed it; there is no longer
/// anything to guess.
///
/// Data files elsewhere, or under other names, are not a CLI concern: they are
/// tool output (proposal 021), and `term_ser::load_toml` / `load_json` load them
/// programmatically.
///
/// ON THE NAME. Proposal 028 §"Non-goals" reserves `anthill.toml` for a future
/// PROJECT MANIFEST, which reads like a collision and is not one: 021 §"Stage 0:
/// anthill.toml (config)" already spends this name on precisely what loads here,
/// a file of `Project` / `ToolDef` FACTS. A manifest in this system is data — the
/// sibling `project.anthill` is the same content in `.anthill` syntax — so if 028
/// ever wants one, it wants this file, arriving through this path, and gets it
/// for free. What must NOT happen is `anthill.toml` growing a second, non-fact
/// schema (build settings, dependency resolution) parsed somewhere else; that
/// would put two readers on one name.
///
/// A path that is a plain FILE contributes no data — `anthill load prog.anthill`
/// names one source and means it. Non-existent paths are left to
/// [`collect_anthill_files`], which runs first and reports them.
fn conventional_data_files(paths: &[PathBuf]) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for path in paths {
        if !path.is_dir() {
            continue;
        }
        // Keyed off the reader's own extension list, so a format we can read is
        // never one we fail to look for (and vice versa). BOTH are collected when
        // both exist: each is equally a declaration, so loading one and ignoring
        // the other would be the silent skip in a new place.
        for ext in term_ser::DATA_EXTENSIONS {
            let candidate = path.join(format!("{DATA_STEM}.{ext}"));
            // ABSENT vs UNREADABLE, and only `NotFound` means absent. An
            // `is_file()` probe conflates the two — it answers false for a
            // dangling symlink, a directory wearing the name, and any stat
            // failure — which would drop a DECLARED data file without a word,
            // the exact silent skip this function exists to end. (`fs_util`
            // tolerates the same gap in its walk, but its reason inverts here:
            // there a dangling symlink was never ours to claim; at a
            // conventional name it is ours by definition.)
            //
            // So anything that is not provably absent is collected, and the
            // load site's `read_to_string` reports what is actually wrong with
            // it. `symlink_metadata` rather than `metadata` because it must not
            // follow the link — resolving it would turn a dangling symlink back
            // into `NotFound` and re-open the hole.
            match fs::symlink_metadata(&candidate) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                _ => files.push(candidate),
            }
        }
    }
    files.sort();
    files.dedup();
    files
}

// ── Output naming ───────────────────────────────────────────────────

fn output_filename(input: &Path) -> String {
    let stem = input.file_stem().and_then(|s| s.to_str()).unwrap_or("out");
    format!("{stem}.rs")
}

// ── Shared KB loader ────────────────────────────────────────────────

/// WI-1047 — the KB `query` answers from: the user's paths PLUS the embedded stdlib,
/// unless `--no-stdlib` is passed.
///
/// It used to hard-code `include_stdlib = false`, with no flag either way, which made
/// every stdlib clause invisible to `anthill query` — and invisible SILENTLY, because a
/// rule whose body calls one still loads and simply answers nothing. MEASURED on the
/// kernel disjunction, the smallest case: `rule either(?x) :- l(?x) | r(?x)` answered
/// `no solutions` through the CLI and 2 solutions in-process over the same files, since
/// `a | b` lowers to `anthill.kernel.or`, whose only clause is in `kernel.anthill`.
/// `push_choice` kept working throughout and is what made the shape confusing: it is a
/// BUILTIN registered by `register_prelude`, not a stdlib clause.
///
/// `check` already loaded the stdlib and already had `--no-stdlib`; `query` was the one
/// command with neither, which is what marks this an oversight rather than a policy.
fn load_kb(
    paths: &[PathBuf],
    verbose: bool,
    include_stdlib: bool,
    options: load::LoadOptions,
) -> Result<KnowledgeBase, i32> {
    load_kb_with_stdlib(paths, verbose, Library::embedded(include_stdlib), options)
}

/// WI-20261009-AN6CQ — what the CLI loads BEFORE the paths it is given, as their
/// LIBRARY: in a load of its own, sealed (`load::load_program`).
///
/// An enum and not "a flag and a list of extras", which could also say "host bindings
/// and no standard library": the bindings would then have been loaded alone, without
/// the library they bind, and sealed as one (/code-review).
#[derive(Clone, Copy)]
enum Library {
    /// `--no-stdlib`: no library. The paths are ONE load whatever they hold — a
    /// standard library named on the command line is loaded together with the rest,
    /// which is the only way the CLI has to load a library's own files.
    None,
    /// The embedded standard library, whose list ends with the Rust host bindings.
    Stdlib,
    /// The embedded standard library, and these embedded `(label, source)` host
    /// bindings straight after it — the same position and ordering rationale as
    /// `anthill::stdlib::SOURCES`' own trailing binding entries.
    StdlibAnd(&'static [(&'static str, &'static str)]),
}

impl Library {
    /// The embedded standard library, or none at all.
    fn embedded(include_stdlib: bool) -> Self {
        if include_stdlib {
            Library::Stdlib
        } else {
            Library::None
        }
    }
}

/// WI-886 — the KB a C++ codegen run needs: the embedded stdlib PLUS this
/// toolchain's `provides <carrier> language cpp` binding blocks, which are what say
/// how each primitive operation is spelled in C++ (`anthill_cpp_gen::BINDING_SOURCES`).
///
/// Loaded only for the cpp targets, not unconditionally the way the RUST bindings sit
/// at the tail of `anthill::stdlib::SOURCES`: these blocks assert `fact Eq[T = Int64]`
/// and friends a SECOND time beside the rust ones — harmless (measured: `anthill load`
/// over the cpp binding directory alongside the full stdlib is clean), but there is no
/// reason for `anthill run` to carry another language's realization facts. The
/// principled end state is "the binding set is a property of the selected target",
/// which would pull the rust bindings out of `SOURCES` too; one non-rust backend does
/// not pay for that mechanism yet.
fn load_kb_for_cpp_codegen(paths: &[PathBuf], verbose: bool) -> Result<KnowledgeBase, i32> {
    load_kb_with_stdlib(
        paths,
        verbose,
        Library::StdlibAnd(anthill_cpp_gen::BINDING_SOURCES),
        load::LoadOptions::default(),
    )
}

/// The KB over `paths`, with `library` loaded before them — see [`Library`] — both
/// with `options`.
fn load_kb_with_stdlib(
    paths: &[PathBuf],
    verbose: bool,
    library: Library,
    options: load::LoadOptions,
) -> Result<KnowledgeBase, i32> {
    let (include_stdlib, embedded_extras): (bool, &[(&str, &str)]) = match library {
        Library::None => (false, &[]),
        Library::Stdlib => (true, &[]),
        Library::StdlibAnd(bindings) => (true, bindings),
    };
    let files = match collect_anthill_files(paths) {
        Ok(f) => f,
        Err(errs) => {
            for e in &errs {
                eprintln!("error: {e}");
            }
            return Err(1);
        }
    };

    if files.is_empty() {
        eprintln!("error: no .anthill files found");
        return Err(1);
    }

    // Parse all files
    let mut parsed_files = Vec::new();
    let mut errors = Vec::new();

    if include_stdlib {
        let (stdlib_files, stdlib_errors) = anthill::stdlib::parse_embedded();
        if verbose {
            eprintln!("included {} embedded stdlib file(s)", stdlib_files.len());
        }
        parsed_files.extend(stdlib_files);
        for e in &stdlib_errors {
            errors.push(e.clone());
        }
    }

    if !embedded_extras.is_empty() {
        let (extra_files, extra_errors) =
            anthill::stdlib::parse_embedded_sources(embedded_extras, "host binding");
        if verbose {
            eprintln!(
                "included {} embedded host-binding file(s)",
                extra_files.len()
            );
        }
        parsed_files.extend(extra_files);
        errors.extend(extra_errors);
    }

    // WI-20261009-AN6CQ: everything parsed so far is the LIBRARY ([`Library`]) and is
    // loaded first, on its own, and sealed; what the user named is the program, a
    // later load (`load::load_program`). With no library this is 0, and the paths are
    // one load.
    let library_len = parsed_files.len();

    for file in &files {
        let source = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                errors.push(format!("{}: read error: {e}", file.display()));
                continue;
            }
        };
        match parse::parse(&source) {
            // WI-745: stamp the path so a load error renders `path:line:col`.
            Ok(p) => parsed_files.push(p.with_path(file.clone())),
            // WI-852: `path:line:col`, the same rendering a load error gets —
            // which STAGE found the fault must not decide whether the author gets
            // a location or a byte offset to count to. Rendered as a BATCH so the
            // source is indexed once, not walked per error.
            Err(parse_errors) => {
                errors.extend(ParseError::all_located(&parse_errors, file, &source));
            }
        }
    }

    if !errors.is_empty() {
        for e in &errors {
            eprintln!("error: {e}");
        }
        return Err(1);
    }

    if verbose {
        eprintln!("parsed {} file(s)", parsed_files.len());
    }

    // Build KB
    let mut kb = KnowledgeBase::new();

    // Build FileSourceResolver from parent dirs of input paths
    let base_dirs: Vec<PathBuf> = paths
        .iter()
        .filter_map(|p| {
            if p.is_dir() {
                // For a directory like stdlib/anthill/prelude/, we want the grandparent
                // (stdlib/) so that "anthill.prelude.List" resolves to
                // stdlib/anthill/prelude/List.anthill
                p.parent().map(|pp| pp.to_path_buf())
            } else {
                p.parent()
                    .and_then(|pp| pp.parent())
                    .map(|pp| pp.to_path_buf())
            }
        })
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect();
    let resolver = FileSourceResolver::new(base_dirs);

    let refs: Vec<&ParsedFile> = parsed_files.iter().collect();
    let (library, program) = refs.split_at(library_len);
    match load::load_program_with(&mut kb, library, program, &resolver, options) {
        Ok(loaded) => {
            // WI-346: surface advisory load warnings (e.g. requires-shadow).
            for w in loaded.warnings() {
                eprintln!("{w}");
            }
        }
        // WI-744: every `LoadError` blocks (see `LoadError`'s doc); an advisory
        // rides `result.warnings` on the Ok path above.
        // Rendered as a BATCH: each file's line index is built once, not once
        // per error (WI-852 follow-up).
        Err(load_errors) => {
            for e in load::LoadError::render_all(&load_errors) {
                eprintln!("error: {e}");
            }
            return Err(1);
        }
    }

    if let Err(errs) = load_conventional_data(&mut kb, paths, verbose) {
        for e in &errs {
            eprintln!("error: {e}");
        }
        return Err(1);
    }

    Ok(kb)
}

/// Load the conventional data files of `paths` into `kb`, returning every fault
/// found rather than the first.
///
/// Call this only AFTER the `.anthill` sources are loaded: the deserializer reads
/// each entity's schema from the KB to interpret its fields, so a data file loaded
/// first would fail with `unknown entity` for entities that are merely not defined
/// yet.
///
/// EVERY fault is an error — unreadable, unparseable, or rejected by the
/// deserializer. WI-744: these used to warn and `continue`, so the facts never
/// landed and the KB answered from data the user had supplied but which was never
/// there — a confident wrong answer, worse than not answering. WI-746 makes the
/// *parse* arm loud too: a file at `anthill.toml` was put there to be loaded, so a
/// syntax error in it is a fault to report, not evidence that the file was never
/// ours.
///
/// SHARED between `load_kb_with_stdlib` (load/check/query/codegen-cpp) and
/// `run::build_kb`, which builds its own KB and would otherwise need a second
/// copy. That copy is the whole reason this is a function: `anthill run` shipped
/// blind to data files precisely because its KB was assembled somewhere else, so
/// `anthill query <dir>` and `anthill run <dir>` disagreed about the same
/// project's facts. Returns the faults instead of printing and exiting, because
/// the two callers use different exit codes (1 vs `runner::EXIT_COMPILE`).
fn load_conventional_data(
    kb: &mut KnowledgeBase,
    paths: &[PathBuf],
    verbose: bool,
) -> Result<(), Vec<String>> {
    let data_files = conventional_data_files(paths);
    if data_files.is_empty() {
        return Ok(());
    }
    let domain = kb.intern("_data");
    let mut data_errors: Vec<String> = Vec::new();
    for file in &data_files {
        let source = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                data_errors.push(format!("{}: read error: {e}", file.display()));
                continue;
            }
        };
        let loaded = match file.extension().and_then(|e| e.to_str()) {
            Some("toml") => term_ser::load_toml(kb, &source, domain),
            Some("json") => term_ser::load_json(kb, &source, domain),
            // Unreachable: `conventional_data_files` builds these names from
            // `DATA_EXTENSIONS`, the reader's own list. Loud rather than
            // skipped, so the two cannot drift apart in silence.
            other => {
                data_errors.push(format!(
                    "{}: no reader for extension {:?}",
                    file.display(),
                    other.unwrap_or("")
                ));
                continue;
            }
        };
        match loaded {
            Ok(n) => {
                if verbose {
                    eprintln!("loaded {} fact(s) from {}", n, file.display());
                }
            }
            Err(errs) => {
                data_errors.extend(errs.iter().map(|e| format!("{}: {e}", file.display())));
            }
        }
    }
    if data_errors.is_empty() {
        Ok(())
    } else {
        Err(data_errors)
    }
}

// ── Codegen driver ──────────────────────────────────────────────────

fn run_codegen_bundle(args: &BundleArgs) -> Result<(), i32> {
    let files = match collect_anthill_files(&args.paths) {
        Ok(f) => f,
        Err(errs) => {
            for e in &errs {
                eprintln!("error: {e}");
            }
            return Err(1);
        }
    };
    if files.is_empty() {
        eprintln!("error: no .anthill files found");
        return Err(1);
    }

    // The generated crate vendors copies of each user source. For paths we
    // store inside the bundle, prefer the file name relative to the FIRST
    // ancestor that's a directory among `paths` so the layout stays sane;
    // fall back to the file's own basename when no parent dir is given.
    let mut user_sources: Vec<(String, String)> = Vec::with_capacity(files.len());
    for file in &files {
        let content = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: read {}: {e}", file.display());
                return Err(1);
            }
        };
        let rel = relative_under_paths(file, &args.paths).unwrap_or_else(|| {
            file.file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned()
        });
        user_sources.push((rel, content));
    }

    // git mode: pairing is enforced by clap's `requires` (see BundleArgs).
    // path mode: auto-locate the workspace via env var or by walking up.
    let (stdlib_dir, anthill_core_dep) = match (&args.git_url, &args.git_rev) {
        (Some(url), Some(rev)) => {
            let stdlib_dir = match locate_stdlib_dir() {
                Some(d) => d,
                None => {
                    eprintln!("error: cannot locate stdlib relative to this binary");
                    return Err(1);
                }
            };
            (
                stdlib_dir,
                anthill_rust_gen::CoreDep::Git {
                    url: url.clone(),
                    rev: rev.clone(),
                },
            )
        }
        _ => {
            let (stdlib_dir, core_path) = match locate_workspace_paths() {
                Some(t) => t,
                None => {
                    eprintln!(
                        "error: cannot locate stdlib or anthill-core relative to this binary"
                    );
                    return Err(1);
                }
            };
            (stdlib_dir, anthill_rust_gen::CoreDep::Path(core_path))
        }
    };

    // WI-880 — the RUST HOST BINDINGS, beside the stdlib. Derived from `stdlib_dir`
    // rather than located separately: the two are fixed siblings in the workspace
    // (`stdlib/anthill` and `rustland/anthill-stl/anthill`), and a second locator would
    // be a second thing that can disagree.
    //
    // WI-20260922-BRT4Y — an ERROR when absent, where it was a warning: the stdlib's
    // host-backed operations are declared `@[host_implemented]`, so a bundle without its
    // binding layer does not load at all (see `BundleOptions::bindings_dir`).
    let Some(bindings_dir) = stdlib_dir
        .parent()
        .and_then(|p| p.parent())
        .map(|root| root.join("rustland/anthill-stl/anthill"))
        .filter(|p| p.is_dir())
    else {
        eprintln!(
            "error: rust host bindings not found beside {} — a bundle without them does \
             not load: the stdlib's host-backed operations are declared \
             `@[host_implemented]` and nothing would supply them",
            stdlib_dir.display()
        );
        return Err(1);
    };

    let opts = anthill_rust_gen::BundleOptions {
        project_name: args.project_name.clone(),
        description: args.description.clone(),
        entry_qname: args.entry.clone(),
        user_sources,
        stdlib_dir,
        bindings_dir,
        anthill_core_dep,
    };

    if let Err(e) = anthill_rust_gen::generate_bundle(&opts, &args.output_dir) {
        eprintln!("error: {e}");
        return Err(1);
    }
    println!("bundle written to {}", args.output_dir.display());
    Ok(())
}

/// Compute the path to display inside the bundle for `file`. If `file`
/// lives under one of the user-supplied input directories in `paths`,
/// the returned name is relative to that directory; else None.
fn relative_under_paths(file: &Path, paths: &[PathBuf]) -> Option<String> {
    for p in paths {
        if p.is_dir() {
            if let Ok(stripped) = file.strip_prefix(p) {
                return Some(stripped.to_string_lossy().into_owned());
            }
        }
    }
    None
}

/// Locate the stdlib/anthill directory only (used by git-mode bundling,
/// where anthill-core is referenced via git rather than a local path).
fn locate_stdlib_dir() -> Option<PathBuf> {
    locate_workspace_paths().map(|(stdlib, _)| stdlib)
}

/// Locate the stdlib/anthill and anthill-core paths in the running workspace.
/// First tries env var ANTHILL_WORKSPACE_ROOT; else walks parents of the
/// running binary looking for a `stdlib/anthill` directory.
fn locate_workspace_paths() -> Option<(PathBuf, PathBuf)> {
    if let Ok(root) = std::env::var("ANTHILL_WORKSPACE_ROOT") {
        let root = PathBuf::from(root);
        let stdlib = root.join("stdlib/anthill");
        let core = root.join("rustland/anthill-core");
        if stdlib.is_dir() && core.is_dir() {
            return Some((stdlib, core));
        }
    }
    let exe = std::env::current_exe().ok()?;
    let mut dir = exe.parent()?.to_path_buf();
    for _ in 0..6 {
        let stdlib = dir.join("stdlib/anthill");
        let core = dir.join("rustland/anthill-core");
        if stdlib.is_dir() && core.is_dir() {
            return Some((stdlib, core));
        }
        if !dir.pop() {
            break;
        }
    }
    None
}

fn run_codegen_rust(args: &RustCodegenArgs) -> Result<(), i32> {
    let files = match collect_anthill_files(&args.paths) {
        Ok(f) => f,
        Err(errs) => {
            for e in &errs {
                eprintln!("error: {e}");
            }
            return Err(1);
        }
    };

    if files.is_empty() {
        eprintln!("error: no .anthill files found");
        return Err(1);
    }

    if !args.dry_run {
        if let Err(e) = fs::create_dir_all(&args.output_dir) {
            eprintln!(
                "error: cannot create output directory {}: {e}",
                args.output_dir.display()
            );
            return Err(1);
        }
    }

    let mut errors: Vec<String> = Vec::new();
    let mut generated = 0u32;

    // Every file is parsed before any is generated: a file names the sorts of the
    // others, and is written against their declarations (`collect_sorts`).
    let mut parsed_files = Vec::with_capacity(files.len());
    for file in &files {
        let source = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                errors.push(format!("{}: read error: {e}", file.display()));
                continue;
            }
        };
        match parse::parse(&source) {
            Ok(p) => parsed_files.push((file, p)),
            Err(parse_errors) => {
                // WI-852: `path:line:col` — see `load_kb_with_stdlib`.
                errors.extend(ParseError::all_located(&parse_errors, file, &source));
            }
        }
    }
    let refs: Vec<_> = parsed_files.iter().map(|(_, p)| p).collect();
    let catalog = collect_sorts(&refs);

    for (file, parsed) in &parsed_files {
        let rust_code = match generate_rust_with_context(parsed, &catalog) {
            Ok(code) => code,
            Err(errs) => {
                for e in &errs {
                    errors.push(format!("{}: {e}", file.display()));
                }
                continue;
            }
        };
        let out_name = output_filename(file);
        let out_path = args.output_dir.join(&out_name);

        if args.dry_run {
            println!("[dry-run] {} -> {}", file.display(), out_path.display());
        } else {
            if let Err(e) = fs::write(&out_path, &rust_code) {
                errors.push(format!("{}: write error: {e}", out_path.display()));
                continue;
            }
            println!("{} -> {}", file.display(), out_path.display());
        }
        generated += 1;
    }

    if !errors.is_empty() {
        eprintln!();
        for e in &errors {
            eprintln!("error: {e}");
        }
        eprintln!();
    }

    let verb = if args.dry_run {
        "would generate"
    } else {
        "generated"
    };
    eprintln!("{verb} {generated} file(s), {} error(s)", errors.len());

    if errors.is_empty() {
        Ok(())
    } else {
        Err(1)
    }
}

// ── C++ codegen command ─────────────────────────────────────────────

/// WI-089(a): the compilation profile to emit `namespace` under, read from the
/// `Generated` facts at or under it (`source == namespace`, or — since a
/// controller's `source` is its fully-qualified sort name — any `source` under
/// `namespace.`). One emitted header carries one profile, so the cpp `Generated`
/// facts in scope are expected to agree; we take their single distinct profile.
/// `None` when nothing is declared (language base only). If facts genuinely
/// disagree we take the lexicographically-first profile deterministically rather
/// than guess by fact order — a multi-profile namespace is a project smell the
/// per-controller project-layout path handles instead.
fn profile_for_namespace(
    kb: &KnowledgeBase,
    namespace: &str,
) -> Result<Option<String>, anthill_cpp_gen::CppCodegenError> {
    let ns_prefix = format!("{namespace}.");
    // WI-771: `generated_targets` now refuses a bodied `Generated` rule loudly.
    let mut profiles: Vec<String> = anthill_cpp_gen::generated_targets(kb)?
        .into_iter()
        .filter(|t| t.language == "cpp")
        .filter(|t| t.source == namespace || t.source.starts_with(&ns_prefix))
        .filter_map(|t| t.profile)
        .collect();
    profiles.sort();
    profiles.dedup();
    Ok(profiles.into_iter().next())
}

fn run_codegen_cpp(args: &CppCodegenArgs) -> Result<(), i32> {
    // WI-760: codegen threads `&mut` so realization lookups can run SLD.
    let mut kb = load_kb_for_cpp_codegen(&args.paths, false)?;

    // WI-089(a): the active compilation profile selects profile-keyed
    // TypeMapping / EffectMapping overlays. Read it from the namespace's
    // `Generated` fact (the spec-side declaration of what to emit); None when
    // nothing is declared, in which case only the language base applies.
    let profile = profile_for_namespace(&kb, &args.namespace).map_err(|e| {
        eprintln!("error: {}", e.message);
        1
    })?;

    // WI-20260823-ZW6N5: the namespace's header AND every header it includes,
    // written under the names those `#include`s spell — a lone `<short>.hpp` left
    // each cross-namespace include dangling.
    let headers = anthill_cpp_gen::emit_namespace_header_closure(&mut kb, &args.namespace, profile)
        .map_err(|e| {
            eprintln!("error: {}", e.message);
            1
        })?;

    if args.dry_run {
        for h in &headers {
            println!(
                "[dry-run] {} -> {}/{}",
                h.namespace,
                args.output_dir.display(),
                h.filename
            );
        }
        return Ok(());
    }

    if let Err(e) = fs::create_dir_all(&args.output_dir) {
        eprintln!(
            "error: cannot create output dir {}: {e}",
            args.output_dir.display()
        );
        return Err(1);
    }

    for h in &headers {
        let header_path = args.output_dir.join(&h.filename);
        if let Err(e) = fs::write(&header_path, &h.text) {
            eprintln!("error: write {}: {e}", header_path.display());
            return Err(1);
        }
        println!("{} -> {}", h.namespace, header_path.display());
    }

    let runtime_path = args.output_dir.join("anthill_runtime.hpp");
    if let Err(e) = fs::write(&runtime_path, anthill_cpp_gen::emit_runtime_header()) {
        eprintln!("error: write {}: {e}", runtime_path.display());
        return Err(1);
    }
    println!("anthill_runtime.hpp -> {}", runtime_path.display());

    Ok(())
}

// ── C++ project layout command ──────────────────────────────────────

fn run_codegen_cpp_project(args: &CppProjectArgs) -> Result<(), i32> {
    // WI-760: codegen threads `&mut` so realization lookups can run SLD.
    let mut kb = load_kb_for_cpp_codegen(&args.paths, false)?;

    // Source of truth: `fact Generated(kind: "controller", language: "cpp", ...)`
    // entries scoped to the requested namespace. Each fact names one
    // controller binary and provides its profile / artifact path.
    // When no facts are declared, fall back to "every traits class
    // under the namespace becomes a controller" — keeps the existing
    // CLI flow working until projects opt into spec-declared
    // generation.
    let ns_prefix = format!("{}.", args.namespace);
    // WI-771: `generated_targets` / `traits_classes_in_namespace` now refuse a
    // bodied `Generated` / `OperationInfo` rule loudly (exit 1) rather than
    // head-matching it with its guard skipped.
    let render_err = |e: anthill_cpp_gen::CppCodegenError| {
        eprintln!("error: {}", e.message);
        1
    };
    let declared: Vec<anthill_cpp_gen::GeneratedTarget> = anthill_cpp_gen::generated_targets(&kb)
        .map_err(render_err)?
        .into_iter()
        .filter(|t| t.language == "cpp")
        .filter(|t| t.kind == "controller")
        .filter(|t| t.source == args.namespace || t.source.starts_with(&ns_prefix))
        .collect();
    // (controller name, the namespace DECLARING its sort). WI-20260823-ZW6N5: the
    // controller's headers are rooted at the declaring namespace, not at
    // `--namespace` — which only SELECTS targets by prefix, and may declare nothing
    // itself once a spec is split per controller (lf1's `lf1.leader` / …).
    let controllers: Vec<(String, String)> = if declared.is_empty() {
        anthill_cpp_gen::traits_classes_in_namespace(&mut kb, &args.namespace)
            .map_err(render_err)?
            .into_iter()
            .map(|name| (name, args.namespace.clone()))
            .collect()
    } else {
        let mut out = Vec::new();
        for t in &declared {
            let Some((namespace, short)) = t.source.rsplit_once('.') else {
                eprintln!(
                    "error: `Generated` source '{}' is not a namespace-qualified sort name",
                    t.source
                );
                return Err(1);
            };
            out.push((
                anthill_cpp_gen::cpp_identifier(short),
                namespace.to_string(),
            ));
        }
        out
    };
    if controllers.is_empty() {
        eprintln!(
            "error: namespace '{}' has no `fact Generated(kind: \"controller\")` \
             declarations and no traits classes to fall back on — \
             nothing to scaffold",
            args.namespace
        );
        return Err(1);
    }

    // WI-089(a): the profile that selects profile-keyed overlays — the single
    // distinct profile of the `Generated` facts at/under this namespace. Same
    // helper as `run_codegen_cpp` so both entry points agree. None on the
    // traits-class fallback (no Generated facts declared).
    let profile = profile_for_namespace(&kb, &args.namespace).map_err(render_err)?;
    // Every controller's header closure, emitted before anything is written so a
    // lowering failure leaves no half-scaffolded tree. Keyed by the declaring
    // namespace: controllers sharing one share its closure.
    let mut closures: BTreeMap<String, Vec<anthill_cpp_gen::NamespaceHeader>> = BTreeMap::new();
    for (_, namespace) in &controllers {
        if !closures.contains_key(namespace) {
            let headers =
                anthill_cpp_gen::emit_namespace_header_closure(&mut kb, namespace, profile.clone())
                    .map_err(render_err)?;
            closures.insert(namespace.clone(), headers);
        }
    }
    let controller_names: Vec<String> = controllers.iter().map(|(n, _)| n.clone()).collect();
    let runtime = anthill_cpp_gen::emit_runtime_header();

    let cpp_files = match list_cpp_sources(&args.cpp_sources) {
        Ok(v) => v,
        Err(e) => {
            eprintln!(
                "error: scanning cpp sources at {}: {e}",
                args.cpp_sources.display()
            );
            return Err(1);
        }
    };
    // WI-20260823-ZW6N5: a controller folder with no source of its own has no
    // `main` — `make` there fails at LINK, long after the scaffold said it
    // succeeded. Refuse it here, before anything is written.
    for ctor_name in &controller_names {
        let has_own_source = cpp_files.iter().any(|src| {
            let is_translation_unit = matches!(
                src.extension().and_then(|e| e.to_str()),
                Some("cpp" | "cc" | "cxx")
            );
            let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            is_translation_unit && stem_belongs_to(stem, ctor_name)
        });
        if !has_own_source {
            eprintln!(
                "error: controller '{ctor_name}' has no hand-authored entry point in {}: \
                 expected `{ctor_name}_main.cpp` (or another `{ctor_name}.cpp` / \
                 `{ctor_name}_*.cpp`) — its scaffolded folder would not link",
                args.cpp_sources.display()
            );
            return Err(1);
        }
    }

    for (ctor_name, namespace) in &controllers {
        let dir = args.output_dir.join("controllers").join(ctor_name);
        if args.dry_run {
            println!(
                "[dry-run] would scaffold controller '{ctor_name}' under {}",
                dir.display()
            );
            continue;
        }
        if let Err(e) = fs::create_dir_all(&dir) {
            eprintln!("error: mkdir {}: {e}", dir.display());
            return Err(1);
        }

        // Generated headers — a header shared by two controllers is copied
        // into both, intentionally (Webots wants self-contained controller dirs).
        let mut wrote: Vec<String> = Vec::new();
        for h in &closures[namespace] {
            write_or_err(&dir.join(&h.filename), &h.text, &mut wrote)?;
        }
        write_or_err(&dir.join("anthill_runtime.hpp"), runtime, &mut wrote)?;

        // Hand-authored sources copied verbatim. A file named
        // `<OtherCtor>.cpp`, `<OtherCtor>_main.cpp`, or `<OtherCtor>.hpp`
        // belongs to a different controller and is skipped — only
        // shared helpers (mavic_base.{cpp,hpp}, etc.) and this
        // controller's own `<ctor_name>{,_main}.{cpp,hpp}` are
        // copied. Filename-based, so renaming a source moves it to a
        // different bucket.
        for src in &cpp_files {
            let fname = match src.file_name().and_then(|s| s.to_str()) {
                Some(f) => f,
                None => continue,
            };
            if !file_belongs_to_controller(fname, ctor_name, &controller_names) {
                continue;
            }
            let dst = dir.join(fname);
            if let Err(e) = fs::copy(src, &dst) {
                eprintln!("error: copy {} → {}: {e}", src.display(), dst.display());
                return Err(1);
            }
            wrote.push(fname.to_string());
        }

        // Per-controller Makefile. Compiles every .cpp in the dir
        // and links them against the Webots controller library.
        let makefile = render_controller_makefile(ctor_name);
        write_or_err(&dir.join("Makefile"), &makefile, &mut wrote)?;

        println!("scaffolded {} ({} files)", dir.display(), wrote.len());
    }

    // Copy world files (`.wbt` + any sibling textures / protos) into
    // `<output>/worlds/`. Webots opens the .wbt as the entry point,
    // so without this step the scaffolded project has nowhere to
    // launch the controllers from.
    if !args.dry_run && args.worlds_dir.exists() {
        let worlds_dst = args.output_dir.join("worlds");
        if let Err(e) = fs::create_dir_all(&worlds_dst) {
            eprintln!("error: mkdir {}: {e}", worlds_dst.display());
            return Err(1);
        }
        let world_files = match list_world_files(&args.worlds_dir) {
            Ok(v) => v,
            Err(e) => {
                eprintln!(
                    "error: scanning worlds at {}: {e}",
                    args.worlds_dir.display()
                );
                return Err(1);
            }
        };
        for src in &world_files {
            let Some(fname) = src.file_name() else {
                continue;
            };
            let dst = worlds_dst.join(fname);
            if let Err(e) = fs::copy(src, &dst) {
                eprintln!("error: copy {} → {}: {e}", src.display(), dst.display());
                return Err(1);
            }
        }
        if !world_files.is_empty() {
            println!(
                "copied {} world file(s) → {}",
                world_files.len(),
                worlds_dst.display()
            );
        }
    }

    Ok(())
}

fn list_world_files(dir: &Path) -> Result<Vec<PathBuf>, std::io::Error> {
    let mut out = Vec::new();
    if !dir.exists() {
        return Ok(out);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(ext, "wbt" | "proto" | "wbproj") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

/// Decide whether `fname` should be copied into `current_ctor`'s
/// folder. Files whose stem starts with a *different* controller's
/// name (e.g. `LeaderController_main.cpp` when current is
/// `FollowerController`) are filtered out. Everything else — shared
/// helpers, the current controller's own files — is kept.
fn file_belongs_to_controller(fname: &str, current_ctor: &str, controllers: &[String]) -> bool {
    let stem = fname.rsplit_once('.').map(|(s, _)| s).unwrap_or(fname);
    !controllers
        .iter()
        .any(|other| other != current_ctor && stem_belongs_to(stem, other))
}

/// Is a source with file stem `stem` one of `ctor`'s own — `<ctor>` itself or
/// `<ctor>_main`, `<ctor>_impl`, …? A separator is required after the prefix, so
/// `LeaderController_helper` is not `Leader`'s.
fn stem_belongs_to(stem: &str, ctor: &str) -> bool {
    stem.strip_prefix(ctor)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('_'))
}

fn list_cpp_sources(dir: &Path) -> Result<Vec<PathBuf>, std::io::Error> {
    let mut out = Vec::new();
    if !dir.exists() {
        return Ok(out);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(ext, "cpp" | "hpp" | "h" | "cc" | "cxx" | "hh") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn write_or_err(path: &Path, contents: &str, wrote: &mut Vec<String>) -> Result<(), i32> {
    if let Err(e) = fs::write(path, contents) {
        eprintln!("error: write {}: {e}", path.display());
        return Err(1);
    }
    if let Some(name) = path.file_name() {
        wrote.push(name.to_string_lossy().to_string());
    }
    Ok(())
}

/// v0 Makefile for a Webots C++ controller. Mirrors the standard
/// `controllers/<name>/Makefile` shape Cyberbotics ships: pulls in
/// `$(WEBOTS_HOME)/resources/Makefile.include` which fills in
/// CFLAGS / LFLAGS / the libController link. We just declare the
/// target name + list every .cpp in the directory as a source.
fn render_controller_makefile(controller: &str) -> String {
    format!(
        r#"# Generated by anthill — controller scaffold.
# Compiles every .cpp in this directory against the Webots
# controller library. Re-run `anthill codegen cpp-project ...` to
# refresh generated headers when the .anthill specs change.
#
# Layout follows the Cyberbotics convention: include
# `Makefile.os.include` first, then declare sources, then include
# `Makefile.include`, *then* extend CFLAGS — `Makefile.include`
# resets CFLAGS, so std/warning flags must come after.

null :=
space := $(null) $(null)
WEBOTS_HOME_PATH ?= $(subst $(space),\ ,$(strip $(subst \,/,$(WEBOTS_HOME))))

ifndef WEBOTS_HOME
$(error set WEBOTS_HOME to your Webots install)
endif

include $(WEBOTS_HOME_PATH)/resources/Makefile.os.include

CXX_SOURCES = $(wildcard *.cpp)
TARGET = {controller}

include $(WEBOTS_HOME_PATH)/resources/Makefile.include

CFLAGS += -std=c++20 -Wall -Wextra
"#,
    )
}

// ── Load command ────────────────────────────────────────────────────

fn run_load(args: &LoadArgs) -> Result<(), i32> {
    let kb = load_kb_with_stdlib(
        &args.paths,
        args.verbose,
        Library::embedded(!args.no_stdlib),
        args.load.options(),
    )?;
    println!(
        "loaded: {} facts, {} rules",
        kb.fact_count(),
        kb.rule_count()
    );
    Ok(())
}

// ── Query command ───────────────────────────────────────────────────

fn run_query(args: &QueryArgs) -> Result<(), i32> {
    if args.pattern.is_none() && args.query_file.is_none() {
        eprintln!("error: provide either a pattern argument or --query-file");
        return Err(1);
    }
    if args.pattern.is_some() && args.query_file.is_some() {
        eprintln!("error: provide either a pattern argument or --query-file, not both");
        return Err(1);
    }

    // --match / --resolve select the PATTERN answering strategy and
    // --max-depth budgets resolution; where they cannot apply they are
    // refused, not silently dropped (WI-767 review).
    let listing_mode = !matches!(args.mode, QueryMode::Pattern);
    if listing_mode && (args.match_heads || args.resolve) {
        eprintln!("error: --match/--resolve apply only to --mode pattern");
        return Err(1);
    }
    // The resolution budgets, refused together where nothing resolves (WI-20261115-0WT09
    // added the fuel beside the depth).
    for (flag, given) in [
        ("--max-depth", args.max_depth.is_some()),
        ("--max-steps", args.max_steps.is_some()),
    ] {
        if (listing_mode || args.match_heads) && given {
            eprintln!("error: {flag} applies only to resolution (--mode pattern, without --match)");
            return Err(1);
        }
    }

    let mut kb = load_kb(&args.paths, false, !args.no_stdlib, args.load.options())?;
    // WI-914: the `-i` flags before the mode dispatch, not inside `collect_queries` —
    // the listing modes resolve their argument at `<global>` too, so they must see the
    // same imports the pattern modes do. WI-853's ordering is otherwise unchanged: the
    // KB is loaded first, then each flag is scanned as a source of its own.
    supply_import_flags(&mut kb, &args.imports)?;

    // Dispatch on mode
    match args.mode {
        QueryMode::Functor => {
            let name = args.pattern.as_deref().ok_or_else(|| {
                eprintln!("error: --mode functor requires a pattern argument (functor name)");
                1
            })?;
            let sym = resolve_listing_name(&kb, name, "functor", None)?;
            let results = kb.program_clauses_by_functor(sym);
            print_program_clause_results(&kb, &results, args.max_results);
        }
        QueryMode::Domain => {
            let name = args.pattern.as_deref().ok_or_else(|| {
                eprintln!("error: --mode domain requires a pattern argument (domain name)");
                1
            })?;
            // A domain is a declared Symbol — the namespace or sort a clause was
            // loaded under — so the ladder reads it (WI-914). With ONE reserved
            // spelling: `<global>`, the loader's tag for the TOP-LEVEL domain, which
            // like a clause-kind tag is a raw intern that no declaration owns and the
            // ladder can therefore never return. Matched here explicitly rather than
            // left to a lookup fallback: a fallback would silently re-admit every
            // unresolvable name, and every clause loaded outside a namespace (242 of
            // them on the stdlib alone) would otherwise become unlistable. A SECOND
            // SPELLING of a scope identity the loader already owns is still a second
            // spelling — whether the top-level scope can instead simply BE declared,
            // so the ladder answers it and this arm deletes, is WI-923.
            //
            // WI-987 — the reserved argument now needs SHELL QUOTING (`--mode domain
            // '<global>'`), which is the visible price of a sentinel no identifier can
            // collide with. It buys the arm its premise back: while the tag was
            // `_global` a user COULD declare that namespace, and this arm then shadowed
            // their declaration with the loader's tag — the ladder was never consulted,
            // so the name they wrote was unlistable by the only spelling it has.
            let domain = if name == GLOBAL_SCOPE_NAME {
                kb.intern(name)
            } else {
                resolve_listing_name(
                    &kb,
                    name,
                    "domain",
                    // WI-987 — the clauses loaded outside any namespace (242 on the
                    // stdlib alone) are under the TOP-LEVEL scope, whose name is no
                    // identifier, so the ladder above can never reach it and the
                    // qualify/import advice cannot apply to it. Said here because a
                    // user who wants that listing has no other way to learn the
                    // spelling — and it needs shell quoting, which is the half a bare
                    // mention would leave them to discover by redirect.
                    Some(&format!(
                        "For the clauses loaded outside any namespace, name the \
                         top-level scope: --mode domain '{GLOBAL_SCOPE_NAME}' \
                         (quoted — the shell reads it as a redirect otherwise)."
                    )),
                )?
            };
            let results = kb.program_clauses_by_domain(domain);
            print_program_clause_results(&kb, &results, args.max_results);
        }
        QueryMode::Pattern => {
            let (global_scope, queries) = collect_queries(args, &mut kb)?;
            let multi = queries.len() > 1;

            // WI-754: an unknown-functor query is reported as it is met but does
            // NOT abort the run — a `--query-file` with several patterns must
            // attempt every one, or an unknown pattern would silently drop the
            // queries after it. The failure is banked here and surfaced as a
            // non-zero exit once all have run.
            let mut any_unknown = false;

            for (label, query_terms) in &queries {
                if multi {
                    println!("--- query: {} ---", label);
                }

                for goal in query_terms {
                    let qt = &goal.pattern;
                    // WI-917: a CONTESTED name refuses the pattern in either mode and
                    // wherever it is written. Ahead of the run, not after it: unlike an
                    // undefined functor (WI-754 — resolution can still succeed, so the
                    // refusal must wait), a name the loader could not read has no single
                    // reading for the run to be an answer TO.
                    if report_contested_query_names(&kb, global_scope, qt) {
                        any_unknown = true;
                        continue;
                    }
                    if args.match_heads {
                        // Structural browse: which facts / rule heads unify
                        // with the pattern, no body evaluation.
                        let results = kb.browse_program_clauses_matching(qt);
                        // WI-754: nothing matched — if the head names no known
                        // functor, that is an unresolved name, not an empty
                        // browse. Checked AFTER browsing so a defined functor
                        // with no matching clause still reports `0 result(s)`.
                        // Head-only here, deliberately: a structural browse never
                        // evaluates a body, so the nested-goal NAF-laundering the
                        // resolve path's `undefined_query_goal_functors` guards
                        // (WI-863) cannot arise — an unknown nested functor just
                        // fails to match and reports `0 result(s)`, not a false answer.
                        // Head-only for an UNKNOWN name, that is: a contested one was
                        // refused above, in both modes, because it is a defect of the
                        // pattern rather than of what the pattern finds (WI-917).
                        if results.is_empty() && report_if_unknown_functor(&kb, global_scope, qt) {
                            any_unknown = true;
                            continue;
                        }
                        print_program_clause_match_results(&kb, &results, args.max_results);
                    } else {
                        // WI-1044: a spec-op call in the pattern whose carrier has TWO
                        // suppliers. Ahead of the run, for the reason
                        // `report_contested_query_names` is: such a call has no single
                        // reading for the run to be an answer TO, and once resolution
                        // starts the resolver has no diagnostic channel, so the tie can
                        // only report by not answering — the silence this replaces
                        // (MEASURED: it answered the spec's DEFAULT, definite).
                        //
                        // THE RESOLVE PATH ONLY, and NOT beside the contested-name
                        // refusal above, which fires in both modes. That refusal is
                        // about a pattern the loader could not READ, which is a defect
                        // of the text wherever it is used; a supplier tie is a defect
                        // of a DISPATCH, and `--match` performs none — it browses which
                        // clause heads unify, evaluating no body. Refusing a browse
                        // would reject a legal question about a legal program.
                        if report_ambiguous_query_dispatch(&kb, qt) {
                            any_unknown = true;
                            continue;
                        }
                        // WI-20261029-50361: a namespace is not a goal, and one answered
                        // `true` through the clause its declaration files under its name.
                        // Ahead of the run, as the tie is: the pattern has no reading.
                        if report_namespace_query_goals(&kb, qt) {
                            any_unknown = true;
                            continue;
                        }
                        // WI-767: SLD resolution is the default — the old
                        // head-match default reported a rule-head unification
                        // (variables unbound) as an answer.
                        let cap = args.max_results;
                        let config = ResolveConfig {
                            max_depth: args.max_depth.unwrap_or(DEFAULT_QUERY_DEPTH),
                            max_steps: args
                                .max_steps
                                .unwrap_or(anthill_core::kb::resolve::DEFAULT_MAX_STEPS),
                            // One PAST the display cap: a solution beyond `cap`
                            // proves the cap cut the answer set, so the summary
                            // can say so rather than pass a capped count off as
                            // a complete enumeration (0 stays "unlimited";
                            // saturating: `--max-results usize::MAX` must not
                            // wrap the sentinel back to 0 = unlimited).
                            max_solutions: if cap == 0 { 0 } else { cap.saturating_add(1) },
                            simplify: false,
                            // Interactive query: keep residual solutions so
                            // `print_solutions` can DISPLAY the `residual:` line
                            // (floundered goals) rather than hide them (WI-519).
                            residuals: anthill_core::kb::resolve::Residuals::Yield,
                            // `gamma` (WI-537 Γ overlay) defaults to None; `..Default`
                            // fills it without naming that crate-private type here.
                            ..Default::default()
                        };
                        // With the stats: a depth-truncated "no solutions" is UNDECIDED,
                        // not a refutation (WI-628). The goal was typed where the query
                        // was read (077 S3.5c), and runs as typed.
                        let typed = goal.typed.as_ref().expect("a resolved query's goals are typed");
                        let (solutions, stats) = kb.resolve_typed_with_stats(typed, &config);
                        // WI-863: refuse a query naming an undefined functor in a
                        // position COMMITTED to its truth — the head, or anywhere
                        // inside a `not` (directly or a connective deep,
                        // `not(p | absent)`). Checked after resolution, so
                        // resolve-first (WI-754) holds — an arity-0 proposition
                        // reachable only through a rule body still answers, cleared
                        // per node by the discrim backstop — but NOT gated on
                        // emptiness: `not(absent(42))` resolves the undefined inner
                        // goal to a complete-empty search that NAF launders into a
                        // confident `true`, so the old empty-only gate never saw it.
                        // A bare disjunction / quantifier branch is left to
                        // resolution (its undefined name may be tolerated), and a
                        // known functor with no matching row prints `no solutions`.
                        // THE RESOLVER'S OWN DIAGNOSTICS. `ResolveStats::errors`
                        // carries faults the search DETECTED — an ill-typed comparison,
                        // an unsupported ordering dispatch — which the resolver used to
                        // write straight to stderr from `trace_no_order` because
                        // `BuiltinResult` had no error channel. Now that it has one,
                        // this is the site that has to render them, or converting that
                        // `eprintln` would simply have DELETED the diagnostic: measured,
                        // `anthill query` over `gt("a", 1)` explained itself before and
                        // printed nothing after.
                        //
                        // Before the rows, not after: it explains why a query that looks
                        // like it should answer comes back with a residual or nothing.
                        for err in &stats.errors {
                            eprintln!("warning: {}", err.message);
                        }
                        let unknown = kb.undefined_query_goal_functors(qt);
                        if !unknown.is_empty() {
                            for &sym in &unknown {
                                report_unknown_functor_name(&kb, global_scope, sym);
                            }
                            any_unknown = true;
                            continue;
                        }
                        print_solutions(
                            &mut kb,
                            &solutions,
                            qt,
                            cap,
                            stats.truncated,
                            stats.out_of_fuel,
                            !stats.errors.is_empty(),
                        );
                    }
                }

                if multi {
                    println!();
                }
            }

            // WI-754: every query ran; fail now if any named an unknown functor.
            if any_unknown {
                return Err(1);
            }
        }
    }

    Ok(())
}

/// WI-853: parse a source the query command SYNTHESIZED from one argument —
/// `import <name>` for a `-i` flag, `fact <pattern>` for an inline `--pattern` —
/// reporting any fault against `origin`, the flag it came from.
///
/// No `line:col`: the position would index text this function wrapped AROUND the
/// argument (the `import` / `fact` keyword), pointing at something the author
/// never wrote. One visible argument is the whole of the origin, so naming the
/// flag IS its location — WI-852's rule for `--pattern`, now shared with `-i`.
///
/// WI-852 got the `-i` half of that by JOINING one `import` line per flag onto
/// the user's text, recording where the two met, and splitting each span back
/// across the boundary. Nothing is joined any more: each flag is its own source
/// and the query file is parsed ALONE, so the split point, the span shift and
/// the "which flags does this span cover" range are gone with it (WI-853's
/// second fallout), and a recovery node can no longer merge a flag's fault with
/// the file's — the case that split had to be re-fixed for.
fn parse_flag_source(origin: &str, text: &str) -> Result<ParsedFile, i32> {
    parse::parse(text).map_err(|errs| {
        for e in &errs {
            eprintln!("error: {origin}: {}", e.message);
        }
        1
    })
}

/// Scan one query-side source into `kb` so its names resolve. WI-744: every
/// `LoadError` blocks (see `LoadError`'s doc).
///
/// `origin` is `Some(flag)` for a source the CLI synthesized and `None` for a
/// real file — whose errors carry their own `path:line:col`, since the
/// `ParsedFile` was stamped with the path it was read from. A synthesized
/// source has no path, and a bare `line:col` from one would read as a position
/// in the query FILE; the flag prefix says which argument it is a position in.
/// WI-995 — `attribution` says whose imports these are. A real query FILE's imports
/// are its own (`PerFile`); a `-i` flag's are the INVOCATION's, because the flag is
/// parsed from a synthetic one-line source and a file-local rule would then hide it
/// from the very query it was passed to serve.
fn scan_query_source(
    kb: &mut KnowledgeBase,
    parsed: &ParsedFile,
    origin: Option<&str>,
    attribution: load::ImportAttribution,
) -> Result<(), i32> {
    let source_ids = load::register_sources(kb, &[parsed]);
    // WI-20260821-RDGQC — `SourceRole::Query`: everything this function scans is query
    // text. The `--pattern` arm literally parses `fact <pattern>` and `--query-file`
    // reads a file OF fact declarations, so a goal reaches the scan wearing a clause's
    // shape; without the role, the pattern's own head would DECLARE the functor the
    // query is asking about and WI-754's unknown-functor refusal would report nothing.
    let errors = load::scan_definitions_with_sources(
        kb,
        &[parsed],
        &source_ids,
        attribution,
        load::SourceRole::Query,
    );
    // WI-995 — the query text that follows resolves on THIS source's behalf, so its own
    // top-level imports reach it and no other file's do. Only for a real query SOURCE: a
    // `-i` flag is parsed from a synthetic one-line source that is nobody's text, and
    // naming it as the asking file would make the next resolution answer on behalf of a
    // "file" the author never wrote. Its imports do not need it either — they are
    // `Invocation`-scoped, visible whoever asks.
    if attribution == load::ImportAttribution::PerFile {
        kb.set_asking_file(source_ids.first().copied());
    }
    if errors.is_empty() {
        return Ok(());
    }
    Err(report_query_errors(&errors, origin))
}

/// Print a query source's load errors, as [`scan_query_source`] reports them, and answer
/// the exit code.
fn report_query_errors(errors: &[load::LoadError], origin: Option<&str>) -> i32 {
    for e in load::LoadError::render_all(errors) {
        match origin {
            Some(origin) => eprintln!("error: {origin}: {e}"),
            None => eprintln!("error: {e}"),
        }
    }
    1
}

/// Print why a query pattern was refused where it was read, and answer the exit code.
///
/// 077 S3.5c item 6 — A CONTESTED NAME IS REFUSED AS THE AMBIGUITY (WI-917), not as what the
/// typing makes of the bare intern the ladder leaves for it. A pattern is typed where it is
/// read, as a rule body is, and a contested name in a data slot is refused by that typing as a
/// name that names nothing: MEASURED, `box917(inner: load917(n: ?n))` was told nothing
/// declares `load917`, which two imports declare (`wi917_…_in_a_data_slot_is_refused`). So a
/// refused pattern is read again without the typing, and a contested name in it is reported
/// in [`report_unknown_functor_name`]'s words, as the run loop reports one in a pattern the
/// typing passed. With none, the typing's refusals are printed.
fn report_refused_query(
    kb: &mut KnowledgeBase,
    parsed: &ParsedFile,
    ids: &[ParseTermId],
    scope: ScopeId,
    errors: &[load::LoadError],
    origin: Option<&str>,
) -> i32 {
    if let Ok(patterns) = load::convert_patterns_untyped(kb, parsed, ids, scope, &mut HashMap::new()) {
        let mut contested = false;
        for pattern in &patterns {
            contested |= report_contested_query_names(kb, scope, pattern);
        }
        if contested {
            return 1;
        }
    }
    report_query_errors(errors, origin)
}

/// Supply the `-i` flags to the scope the query pattern is resolved in.
///
/// The import enters `<global>` — the scope `convert_query_term` resolves the
/// pattern in, and the one a top-level `sort` / `fact` / `rule` is defined in —
/// because the flag is parsed as a TOP-LEVEL `import`, which the grammar admits
/// as of WI-853. That is the whole fix: the flag has never had a namespace to
/// sit in, so every `-i` run failed the parse. Wrapping the flags in a synthetic
/// `namespace` would parse, but would import into THAT namespace's scope, which
/// the pattern is not resolved in.
///
/// One source per flag, so a diagnostic names EXACTLY the flag it came from and
/// no flag's fault can displace another's spans. Every flag is reported, not
/// only the first: they are independent arguments, and stopping at the first
/// would cost a CLI run per typo.
fn supply_import_flags(kb: &mut KnowledgeBase, imports: &[String]) -> Result<(), i32> {
    let mut failed = false;
    for flag in imports {
        let origin = format!("--import `{flag}`");
        match parse_flag_source(&origin, &format!("import {flag}\n")) {
            Ok(parsed) => {
                failed |= scan_query_source(
                    kb,
                    &parsed,
                    Some(&origin),
                    load::ImportAttribution::Invocation,
                )
                .is_err()
            }
            Err(_) => failed = true,
        }
    }
    if failed {
        Err(1)
    } else {
        Ok(())
    }
}

/// A goal of a query: the pattern the checks ahead of the run read, and, on the resolve path,
/// the typed query that runs it (077 S3.5c) — the goal alone, with the typing its query gave it.
/// A structural browse (`--match`) types nothing and runs nothing.
struct QueryGoal {
    pattern: QueryPattern,
    typed: Option<anthill_core::kb::TypedQuery>,
}

/// The goals of a browse: patterns, untyped.
fn browsed_goals(patterns: Vec<QueryPattern>) -> Vec<QueryGoal> {
    patterns.into_iter().map(|pattern| QueryGoal { pattern, typed: None }).collect()
}

/// The goals of a typed query, each run alone, with the typing the query gave it.
fn resolved_goals(kb: &KnowledgeBase, query: &anthill_core::kb::TypedQuery) -> Vec<QueryGoal> {
    (0..query.len())
        .map(|i| QueryGoal {
            pattern: query.occurrence(i).cloned().expect("a written query's typed goal is an occurrence"),
            typed: query.goal_alone(kb, i),
        })
        .collect()
}

/// Collect query terms from either an inline pattern or a query file.
/// Returns the SCOPE the patterns were converted in — `<global>` — and (label,
/// vec-of-term-ids) pairs. The scope is returned rather than re-derived by the caller so
/// a later reading of a pattern's name (the unknown-name reporter) cannot read it in a
/// different one.
fn collect_queries(
    args: &QueryArgs,
    kb: &mut KnowledgeBase,
) -> Result<(ScopeId, Vec<(String, Vec<QueryGoal>)>), i32> {
    // WI-853: the `-i` flags are supplied on their OWN sources — the pattern / file
    // below is parsed with nothing prepended to it — and they entered `<global>` in
    // `run_query` before this, so the query text scanned here resolves against them.
    // (WI-914 hoisted the supply out of here: the listing modes name into `<global>`
    // too, so the imports cannot belong to the pattern path alone.)
    let global_scope = kb.global_scope();

    if let Some(ref pattern) = args.pattern {
        // The query IR reaches a pattern term through a `fact`.
        let parsed = parse_flag_source("--pattern", &format!("fact {pattern}"))?;
        scan_query_source(
            kb,
            &parsed,
            Some("--pattern"),
            load::ImportAttribution::PerFile,
        )?;

        // Extract the fact terms and reintern into KB: one query, its goals typed together.
        let mut var_map = HashMap::new();
        let ids: Vec<_> = parsed
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Fact(fact) => Some(fact.term),
                _ => None,
            })
            .collect();
        let converted = if args.match_heads {
            load::convert_patterns_untyped(kb, &parsed, &ids, global_scope, &mut var_map).map(browsed_goals)
        } else {
            load::convert_query_terms(kb, &parsed, &ids, global_scope, &mut var_map).map(|q| resolved_goals(kb, &q))
        };
        let terms = converted
            .map_err(|errors| report_refused_query(kb, &parsed, &ids, global_scope, &errors, Some("--pattern")))?;
        if terms.is_empty() {
            eprintln!("error: no valid query pattern found");
            return Err(1);
        }
        Ok((global_scope, vec![(pattern.clone(), terms)]))
    } else if let Some(ref query_file) = args.query_file {
        let file_source = match fs::read_to_string(query_file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error: cannot read {}: {e}", query_file.display());
                return Err(1);
            }
        };
        // WI-853: the parsed source IS the file — the `-i` flags were supplied
        // as sources of their own — so it is stamped with the path it was read
        // from and EVERY diagnostic from it, parse or load, names that file and
        // a position in it. Under the old join both halves shared one source, so
        // stamping would have attributed a flag's fault to the file (WI-853's
        // first fallout: the two load printers here named no file at all,
        // because with a prefix in the source naming one would have lied).
        let parsed = match parse::parse(&file_source) {
            Ok(p) => p.with_path(query_file.clone()),
            Err(errs) => {
                for e in ParseError::all_located(&errs, query_file, &file_source) {
                    eprintln!("error: {e}");
                }
                return Err(1);
            }
        };

        scan_query_source(kb, &parsed, None, load::ImportAttribution::PerFile)?;

        // Extract all fact items as queries
        let mut queries = Vec::new();
        let mut var_map = HashMap::new();
        for item in &parsed.items {
            if let Item::Fact(fact) = item {
                let converted = if args.match_heads {
                    load::convert_patterns_untyped(kb, &parsed, &[fact.term], global_scope, &mut var_map)
                        .map(browsed_goals)
                } else {
                    load::convert_query_term(kb, &parsed, fact.term, global_scope, &mut var_map)
                        .map(|q| resolved_goals(kb, &q))
                };
                let goals = converted
                    .map_err(|errors| report_refused_query(kb, &parsed, &[fact.term], global_scope, &errors, None))?;
                let label = TermPrinter::new(kb).print_occurrence(&goals[0].pattern);
                queries.push((label, goals));
            }
        }
        if queries.is_empty() {
            eprintln!(
                "error: no fact declarations found in {}",
                query_file.display()
            );
            return Err(1);
        }
        Ok((global_scope, queries))
    } else {
        unreachable!()
    }
}

/// WI-754: report — to stderr — a query that produced NO answer whose head names
/// a concrete functor the KB does not resolve, returning `true` when it did.
/// Otherwise `no solutions` reads as "no such fact" when the truth is "that name
/// could not resolve". Called AFTER the query resolved/browsed to empty, never
/// before: resolving first lets an arity-0 proposition (reachable only through a
/// rule body, so in no functor table) answer normally when it is TRUE, and keeps a
/// KNOWN functor with no matching row at `no solutions`. A non-functor head (`?x`,
/// a literal) and a resolver scoping marker (`forall_in` / …) are never reported —
/// `undefined_functor` returns `None`.
///
/// Returns a bool rather than `Err` so the caller can attempt EVERY query in a
/// `--query-file` before failing: one unknown pattern must not silently drop the
/// queries after it (the caller records the failure and exits non-zero once all
/// have run).
///
/// The discrim-index check is the backstop for the one case
/// `undefined_functor` cannot see: a TOP-LEVEL arity-0 rule head that
/// evaluated to FALSE (so resolution is empty) sits in neither enumeration table
/// — it matches only through the discrimination tree, under a symbol the bare
/// query re-interns — yet it IS declared. `browse_program_clauses_matching`
/// consults that tree, so such a proposition is recognised as known-and-false
/// (`no solutions`), while a genuinely absent name (and a namespaced name queried
/// out of scope, whose qualified head the bare query does not match) still heads
/// no clause and is reported.
fn report_if_unknown_functor(kb: &KnowledgeBase, global_scope: ScopeId, qt: &QueryPattern) -> bool {
    let Some(sym) = kb.undefined_functor(qt) else {
        return false;
    };
    if !kb.browse_program_clauses_matching(qt).is_empty() {
        return false;
    }
    report_unknown_functor_name(kb, global_scope, sym);
    true
}

/// WI-917: report every AMBIGUOUS name in query pattern `qt`, and say whether there
/// was one. `ambiguous_query_names` walks the WHOLE pattern — including the positions
/// that tolerate an unresolvable name (a bare disjunction branch, a quantifier body, a
/// data slot), because WI-863's tolerance is an argument about ABSENCE and does not
/// transfer; the reason is stated at `undefined_query_goal_functors`.
///
/// The per-name message is [`report_unknown_functor_name`]'s ambiguity arm, so a
/// contested head — which reaches that function the OTHER way, through the
/// undefined-functor walk — and a contested nested name are refused identically.
fn report_contested_query_names(
    kb: &KnowledgeBase,
    global_scope: ScopeId,
    qt: &QueryPattern,
) -> bool {
    let contested = kb.ambiguous_query_names(qt, global_scope);
    for &sym in &contested {
        report_unknown_functor_name(kb, global_scope, sym);
    }
    !contested.is_empty()
}

/// WI-1044 — report every SPEC-OP SUPPLIER TIE the query pattern names, and say
/// whether any fired (the caller then skips the run and exits non-zero).
///
/// The message body is the shared one
/// (`typing::ambiguous_spec_op_dispatch_message`, via
/// `KnowledgeBase::ambiguous_query_dispatch`), so the query face of this refusal reads
/// exactly like its load and eval faces — including naming each rival by its SUPPLY
/// ROUTE, which is what tells the author which of three syntaxes to delete.
///
/// Unlocated, deliberately and unlike the load face: a query pattern is a whole
/// argument, so `--pattern '<text>'` IS the location, and the multi-pattern
/// `--query-file` path already prints a `--- query: <label> ---` header above it.
fn report_ambiguous_query_dispatch(kb: &KnowledgeBase, qt: &QueryPattern) -> bool {
    let ties = kb.ambiguous_query_dispatch(qt);
    for msg in &ties {
        eprintln!("error: {msg}");
    }
    !ties.is_empty()
}

/// WI-20261029-50361 — report every namespace the query pattern writes as a goal
/// (`KnowledgeBase::namespace_goals`), in the load refusal's wording, and say whether any
/// was. Unlocated, as [`report_ambiguous_query_dispatch`] is and for its reason.
fn report_namespace_query_goals(kb: &KnowledgeBase, qt: &QueryPattern) -> bool {
    let namespaces = kb.namespace_goals(qt);
    for &ns in &namespaces {
        eprintln!(
            "error: {}",
            load::namespace_as_goal_message("query goal", kb.qualified_name_of(ns))
        );
    }
    !namespaces.is_empty()
}

/// The WI-754 unknown-functor diagnostic for one `sym`. Shared by the head-only
/// [`report_if_unknown_functor`] (--match browse) and the goal-position walk
/// `undefined_query_goal_functors` (resolve path, WI-863), so both spell the
/// refusal identically.
///
/// WI-907: a name the pattern could not bind is not always an ABSENT one — it is also
/// how an AMBIGUOUS one arrives here, since the ladder stops at an ambiguity rather than
/// guessing past it and the conversion then interns the bare name. Re-reading the ladder
/// (`global_scope` is the scope the pattern was converted in) is what tells the two apart;
/// without it an author with two same-named imports is told that nothing declares the
/// name, when two things do.
///
/// WI-917 widened WHERE this is reached, in the two ways WI-907 left it narrow. A dotted
/// path whose HEAD SEGMENT is contested now reaches the ambiguity arm rather than the
/// absence one below it (the ladder answers `Ambiguous` for it, instead of standing both
/// rungs down indistinguishably from a miss). And [`report_contested_query_names`] brings
/// every name in the pattern here, not just the ones in a position committed to its
/// truth — WI-863's tolerance is about an ABSENT name, and does not transfer.
fn report_unknown_functor_name(
    kb: &KnowledgeBase,
    global_scope: ScopeId,
    sym: anthill_core::intern::Symbol,
) {
    // What makes re-reading the ladder faithful: the name asked about is the text the
    // author wrote, because an undefined symbol is a bare intern of it.
    debug_assert!(
        kb.kinds(sym).is_empty(),
        "the unknown-functor reporters must only pass an undefined (bare-interned) \
         functor; `{}` is declared, and `local_name_of` would hand its SHORT name to the \
         ladder — reporting a qualified pattern as an ambiguity it never had",
        kb.local_name_of(sym),
    );
    let name = kb.local_name_of(sym);
    let read = load::resolve_name_in_kb(kb, name, global_scope);
    report_unresolved_name(kb, name, &read, "query pattern", "functor", None);
}

/// THE refusal vocabulary for a name the `<global>` ladder could not bind to ONE symbol,
/// in whichever position the CLI read it. Two messages, one spelling each: an AMBIGUITY
/// names its candidates, an ABSENCE says nothing declares the name. `position` is where
/// the text was written (`query pattern`, `--mode functor`) and `noun` is what that
/// position was naming — a listing mode's `--mode domain` argument is not a functor, and
/// telling its author it "does not resolve to a known functor" sends them looking for the
/// wrong kind of declaration.
///
/// Shared rather than re-spelled per position for the WI-908 reason one rung up: the
/// pattern and the listing modes now run the SAME ladder (WI-914), so a name they both
/// refuse must be refused in the same words — a second spelling is how the two drift back
/// apart, this time in the diagnostic rather than in the lookup.
///
/// `hint` is the ONE thing the shared vocabulary cannot know: a position may have an
/// argument the ladder is not the route to. `--mode domain` has exactly one (WI-987),
/// and without it the absence message's advice — qualify, import — is advice that
/// cannot work for the reserved spelling, in the only mode that has one. Threaded as a
/// parameter rather than branched on `position`: the caller knows what its reserved
/// arguments are, and matching on the diagnostic's own display string to recover that
/// is how the two would drift.
fn report_unresolved_name(
    kb: &KnowledgeBase,
    name: &str,
    read: &ResolveResult,
    position: &str,
    noun: &str,
    hint: Option<&str>,
) {
    if let ResolveResult::Ambiguous(cands, contested) = read {
        eprintln!(
            "error: '{name}' in {position} is ambiguous — {} {:?}. Qualify \
             the name, or drop one of the imports that brought them into scope.",
            contested.candidates_label(),
            kb.candidate_names(cands),
        );
        return;
    }
    eprintln!(
        "error: '{name}' in {position} does not resolve to a known {noun} — no \
         rule, fact, or declaration is in scope for it. Qualify the name, \
         import it with `-i <ns>.{name}`, or bring the whole namespace into scope \
         with `-i <ns>.*`.{}",
        hint.map(|h| format!(" {h}")).unwrap_or_default(),
    );
}

/// WI-914 — read a LISTING MODE's user-supplied argument (`--mode functor` /
/// `--mode domain`) as the name it is: through [`KnowledgeBase::resolve_name_in_global`],
/// the one ladder every other position runs (WI-908, kernel-language.md §8.6 "the ladder
/// is position-independent").
///
/// A CLI argument is the most KB-external text there is, and it names into the same
/// `<global>` scope `-i` imports into and `--mode pattern` resolves in — so
/// `--mode functor <short>` denotes exactly what `--mode pattern '<short>(…)'` denotes.
/// Before this it was looked up by ABSOLUTE name only, and a name the ladder would have
/// bound instead fell to a bare intern that indexes nothing — reported as `0 result(s)`,
/// an EMPTY LISTING, rather than as the unreadable name it was.
///
/// `kind` is both halves of the diagnostic: the mode is `--mode {kind}` and what it names
/// IS a `kind` (a functor, a domain). One parameter because they cannot disagree.
///
/// Since WI-921 deleted `--mode sort` — the one MODE whose argument was a raw
/// clause-kind tag rather than a name — this is the only reading of a listing
/// argument. Not of every listing ARGUMENT, though: `--mode domain`'s reserved
/// `<global>` spelling still bypasses it by hand, and WI-923 owns that.
fn resolve_listing_name(
    kb: &KnowledgeBase,
    name: &str,
    kind: &str,
    hint: Option<&str>,
) -> Result<anthill_core::intern::Symbol, i32> {
    let read = kb.resolve_name_in_global(name);
    if let ResolveResult::Found(sym) = read {
        return Ok(sym);
    }
    report_unresolved_name(kb, name, &read, &format!("--mode {kind}"), kind, hint);
    Err(1)
}

// ── Check command ───────────────────────────────────────────────────

fn run_check(args: &CheckArgs) -> Result<(), i32> {
    let mut kb = load_kb_with_stdlib(&args.paths, false, Library::Stdlib, args.load.options())?;
    println!(
        "loaded: {} facts, {} rules",
        kb.fact_count(),
        kb.rule_count()
    );
    let opts = check::CheckOpts {
        shallow: args.shallow,
        report_stale_only: args.report_stale,
        report_trust_only: args.report_trust,
        filters: args.filter.clone(),
    };
    // Existing β.1 pass: replay recorded witnesses (drift / tamper detection).
    let outcomes = check::run_check_with(&args.paths, &kb, &args.solver, None, &opts)?;
    let failed = check::print_summary(&outcomes);

    // WI-564 — chain the discharge pass (local-proof.md OQ-A): `load → type`
    // already ran (`load_all`), so now `discharge-pending` flips every
    // `ProofRecord` to Discharged | Failed via the SAME both-tier dispatch
    // `anthill prove` uses. A green `check` then MEANS "verified", with no
    // separate prove step. Filters/report-only modes leave proofs alone — they
    // are inspection queries, not a full verification run.
    let discharges = !args.report_stale && !args.report_trust && args.filter.is_empty();
    // A STALE sidecar is evidence about a KB that no longer exists, so nothing has
    // verified the current claim — the discharge pass below does. Without it, the
    // stale records are unverified proofs like any other (OQ-B: warn, and escalate
    // under `--require-proofs`), not a silent exit 0.
    let stale = outcomes
        .iter()
        .filter(|o| matches!(o.status, check::CheckStatus::Stale(_)))
        .count();
    if !discharges && stale > 0 {
        eprintln!(
            "warning: {stale} stale proof(s) not re-verified — this mode skips the \
             discharge pass; run `anthill check` without filters, or `anthill prove`"
        );
        if args.require_proofs {
            eprintln!("error: --require-proofs: {stale} stale proof(s) not re-verified");
            return Err(1);
        }
    }
    if discharges {
        let prove_args = prove_args_for_check(args);
        let report = prove::discharge_loaded_kb(&mut kb, &prove_args, false);
        let unverified = report.unverified();
        if unverified > 0 {
            // OQ-B — degrade, don't silently trust: warn by default; the strict
            // `--require-proofs` flag escalates to an error for airtight CI.
            eprintln!(
                "warning: relied on {unverified} unverified proof(s); not fully verified \
                 (re-run with --require-proofs to make this an error)"
            );
            if args.require_proofs {
                eprintln!("error: --require-proofs: {unverified} proof obligation(s) not verified");
                return Err(1);
            }
        }
    }

    if failed > 0 {
        Err(1)
    } else {
        Ok(())
    }
}

/// WI-564: build the `prove` parameters for the discharge pass chained into
/// `check` — same source paths and solver, all-proofs (no `--rule` filter), and
/// the default cache behaviour (reuse the proof cache; the `Γ`-snapshot staleness
/// key keeps a chained discharge fast). The standalone `anthill prove` flags
/// (`--show-cache`, `--gc-cache`, `--stats`, `--dry-run`, …) do not apply here.
fn prove_args_for_check(args: &CheckArgs) -> ProveArgs {
    ProveArgs {
        paths: args.paths.clone(),
        load: args.load,
        rule: None,
        solver: args.solver.clone(),
        dry_run: false,
        verbose: false,
        no_cache: false,
        refresh_cache: false,
        show_cache: false,
        cache_dir: None,
        gc_cache: None,
        stats: false,
    }
}

// ── Display helpers ─────────────────────────────────────────────────

/// Render a carrier-agnostic `Value` for display (WI-348). A fact head or a
/// query binding may be a `Value::Term` (hash-consed), a `Value::Node`
/// (occurrence — e.g. a `denoted` effect on an `OperationInfo` value fact), or
/// a structural `Value::Entity`/`Tuple`. Reading it "as a term" (`rule_head`, or
/// narrowing a binding to `Value::Term`) panics on a value head and drops `Node`
/// bindings, so the query output reads the `Value`.
///
/// Through `TermPrinter::print_value`, the one walk that prints every carrier through the
/// view (WI-20261022-DRGCP). This was a per-carrier match of its own, the fourth printer of
/// a value, and it wrote an entity headed by a TYPE with parentheses — `Box(V: Int64)`, a
/// spelling the loader refuses — where its term twin is `Box[V = Int64]`. Its literal and
/// leaf arms had been unified onto the shared writers one at a time (WI-20260907-VM9Q7: a
/// `Float` or a `String` printed two ways by carrier; WI-20260905-N20EZ: a `Value::Var`
/// printed its `Debug` form); now the whole value is.
///
/// An OPAQUE carrier — a closure, a stream — has no surface; the printer names it by its kind
/// (`<Closure>`), at the top of an answer as inside one. Its `Debug` form, which this printed
/// at the top, named an arena slot.
fn render_value(printer: &TermPrinter<'_, KnowledgeBase>, v: &anthill_core::eval::Value) -> String {
    printer.print_value(v)
}

fn print_program_clause_results(kb: &KnowledgeBase, results: &[ProgramClause], max: usize) {
    let printer = TermPrinter::new(kb);
    let limit = if max == 0 {
        results.len()
    } else {
        max.min(results.len())
    };

    for clause in &results[..limit] {
        let head = render_value(&printer, &clause.head);
        // Facts have no body; rule body atoms are occurrences (WI-246).
        let body = &clause.body_nodes;
        if body.is_empty() {
            println!("  {head}");
        } else {
            let body_strs: Vec<String> = body
                .iter()
                .map(|atom| printer.print_occurrence(atom))
                .collect();
            println!("  {} :- {}", head, body_strs.join(", "));
        }
    }

    let total = results.len();
    if max > 0 && total > max {
        println!("  ... ({} more, {} total)", total - max, total);
    } else {
        println!("{total} result(s)");
    }
}

fn print_program_clause_match_results(
    kb: &KnowledgeBase,
    results: &[ProgramClauseMatch],
    max: usize,
) {
    let printer = TermPrinter::new(kb);
    let limit = if max == 0 {
        results.len()
    } else {
        max.min(results.len())
    };

    for matched in &results[..limit] {
        let clause = &matched.clause;
        print!("  {}", render_value(&printer, &clause.head));
        // A bodied rule's head match is NOT an answer — show the body so the
        // row reads as the rule it is, not as bindings that failed to ground
        // (the WI-767 misread).
        let body = &clause.body_nodes;
        if !body.is_empty() {
            let body_strs: Vec<String> = body
                .iter()
                .map(|atom| printer.print_occurrence(atom))
                .collect();
            print!(" :- {}", body_strs.join(", "));
        }
        // Print bindings if any — carrier-agnostic (a binding may be a Node).
        let bindings: Vec<String> = matched
            .bindings
            .iter()
            .map(|(vid, val)| {
                format!(
                    "?{} = {}",
                    kb.local_name_of(vid.name()),
                    render_value(&printer, val)
                )
            })
            .collect();
        if !bindings.is_empty() {
            print!("  [{}]", bindings.join(", "));
        }
        println!();
    }

    let total = results.len();
    if max > 0 && total > max {
        println!("  ... ({} more, {} total)", total - max, total);
    } else {
        println!("{total} result(s)");
    }
}

fn print_solutions(
    kb: &mut KnowledgeBase,
    solutions: &[Solution],
    query_term: &QueryPattern,
    max: usize,
    truncated: bool,
    out_of_fuel: bool,
    faulted: bool,
) {
    // A depth-truncated search abandoned branches, so an absent answer is
    // UNDECIDED — without this line "no solutions" reads as a refutation
    // (WI-628 / WI-767 review).
    //
    // WI-20260911-0V0F7 — `truncated` HAS A SECOND CAUSE and this line named only the
    // first. A goal the resolver could not EVALUATE marks the stream incomplete too,
    // and since a bridged raise became a fault that is the common case rather than a
    // corner: measured, `guardExhaustible(0, ?r)` printed the raise on the line above
    // and then blamed a depth cap the search never approached. `BuiltinResult::Delay`'s
    // own doc records the same complaint about the same wording. The faults have
    // already been printed by the caller, so this says WHICH incompleteness it means
    // and stops pointing at `--max-depth`.
    let depth_note = || {
        if !truncated {
            return;
        }
        if faulted {
            // "FOR THE REASON ABOVE" WAS A LIE IN TWO WAYS, both raised by
            // `/code-review`: the faults are printed to STDERR while this goes to
            // stdout, so a redirected stream leaves it pointing at nothing; and on a
            // non-empty answer this line runs at the END of the listing, many rows
            // later. It also dropped `--max-depth`, which stays the actionable half
            // when a search both faulted and truncated — `ResolveStats` carries one
            // `truncated` bit for two causes, so neither can be ruled out here.
            println!(
                "note: the search is INCOMPLETE — a goal could not be evaluated (see \
                 the warning(s) on stderr), and/or a branch was cut at {}; a \
                 missing answer is UNDECIDED, not refuted",
                if out_of_fuel { "--max-steps" } else { "--max-depth" }
            );
        } else if out_of_fuel {
            // WI-20261115-0WT09 — the FUEL ran out: the search stopped with branches open.
            println!(
                "note: search stopped at --max-steps; a missing answer is UNDECIDED, not refuted"
            );
        } else {
            println!(
                "note: search truncated at --max-depth; a missing answer is UNDECIDED, not refuted"
            );
        }
    };

    let limit = if max == 0 {
        solutions.len()
    } else {
        max.min(solutions.len())
    };

    if solutions.is_empty() {
        println!("  no solutions");
        depth_note();
        return;
    }

    // Collect vars from query for display
    let mut query_vars = kb.collect_vars(query_term);
    query_vars.retain(|v| !anthill_core::kb::typing::is_added_to_a_query(kb, *v));

    for sol in &solutions[..limit] {
        // WI-20260827-2YHZ3 — read this solution's bindings, then print them.
        // The two steps are separate statements rather than one expression
        // because reading needs `&mut kb` while `TermPrinter` holds `&kb`; they
        // stay INSIDE the per-solution loop so output still streams (a capped
        // read of a large answer set prints its first line without materializing
        // the rest).
        //
        // WI-348: read as a `Value` — narrowing to a term would drop a
        // `Value::Node` binding (e.g. a `denoted` effect label). `answer_binding`,
        // not `resolve_as_value`: a head var bound by a rule-body BUILTIN sits
        // behind an uncompressed link, and a one-hop read renders it `?_` — an
        // answer the resolver got right, printed as unbound.
        let row: Vec<(VarId, anthill_core::eval::Value)> = query_vars
            .iter()
            .filter_map(|vid| kb.answer_binding(*vid, &sol.subst).map(|v| (*vid, v)))
            .collect();
        let printer = TermPrinter::new(&*kb);
        let bindings: Vec<String> = row
            .iter()
            .map(|(vid, val)| {
                format!(
                    "?{} = {}",
                    kb.local_name_of(vid.name()),
                    render_value(&printer, val)
                )
            })
            .collect();
        // A floundered solution proved nothing — saying "true" would present
        // an undischarged proof as an answer (WI-519's is_definite split).
        if bindings.is_empty() {
            println!(
                "  {}",
                if sol.residual.is_empty() {
                    "true"
                } else {
                    "conditional"
                }
            );
        } else {
            println!("  {}", bindings.join(", "));
        }
        if !sol.residual.is_empty() {
            // WI-348: residual goals are carrier-agnostic `Value`s — render each
            // carrier (a delayed goal may mention a `Value::Node`).
            let residuals: Vec<String> = sol
                .residual
                .iter()
                .map(|v| render_value(&printer, v))
                .collect();
            println!("    residual: {}", residuals.join(", "));
        }
    }

    let total = solutions.len();
    let conditional = solutions[..limit]
        .iter()
        .filter(|s| !s.residual.is_empty())
        .count();
    let cond_suffix = if conditional > 0 {
        format!(", {conditional} conditional (residual goals undischarged)")
    } else {
        String::new()
    };
    if max > 0 && total > max {
        // The resolver was asked for one solution PAST the cap (run_query), so
        // landing here means the cap cut the answer set — an exact "(N more,
        // M total)" would misstate a total the search never finished counting.
        println!("{limit} solution(s) shown{cond_suffix} — more exist, raise --max-results");
    } else {
        println!("{total} solution(s){cond_suffix}");
    }
    depth_note();
}

// ── Entry point ─────────────────────────────────────────────────────

fn main() -> ExitCode {
    let cli = Cli::parse();

    // `Run` carries its own exit code (the program's return value plus
    // distinct codes for compile vs runtime failure) and bypasses the
    // SUCCESS/FAILURE collapse used by the other commands.
    let result = match cli.command {
        Command::Codegen { target } => match target {
            CodegenTarget::Rust(ref args) => run_codegen_rust(args),
            CodegenTarget::Cpp(ref args) => run_codegen_cpp(args),
            CodegenTarget::CppProject(ref args) => run_codegen_cpp_project(args),
            CodegenTarget::Bundle(ref args) => run_codegen_bundle(args),
        },
        Command::Load(ref args) => run_load(args),
        Command::Query(ref args) => run_query(args),
        Command::Check(ref args) => run_check(args),
        Command::Run(ref args) => return ExitCode::from(run::run(args) as u8),
        Command::Prove(ref args) => prove::run_prove(args),
    };

    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(_) => ExitCode::FAILURE,
    }
}
