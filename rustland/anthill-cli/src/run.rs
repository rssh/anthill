//! `anthill run` — execute an anthill program. Discovers entry points by
//! querying SortRequiresInfo facts that refine `anthill.cli.Main`, then
//! invokes the chosen sort's `main(args: List[String]) -> Int` with the
//! post-`--` CLI arguments. Proposal 028.

use std::fs;
use std::path::PathBuf;

use anthill::{runner, stdlib};
use anthill_core::eval::Interpreter;
use anthill_core::intern::Symbol;
use anthill_core::kb::load::{self, FileSourceResolver};
use anthill_core::kb::term::{Term, TermId};
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;
use anthill_core::parse;
use anthill_core::parse::error::ParseError;
use anthill_core::parse::ir::ParsedFile;
use clap::Parser;

// Exit-code conventions (EXIT_COMPILE / EXIT_RUNTIME / EXIT_OUT_OF_RANGE), the
// builtins/effect-handler registration, and the `main`-result → exit-code
// mapping are shared with anthill-todo via `anthill::runner`.

// ── Args ────────────────────────────────────────────────────────────

#[derive(Parser)]
pub struct RunArgs {
    /// Qualified name of the sort providing `anthill.cli.Main` to run.
    /// Required when more than one sort provides Main.
    #[arg(long)]
    pub entry: Option<String>,

    /// User .anthill files or directories.
    #[arg(required = true)]
    pub paths: Vec<PathBuf>,

    #[command(flatten)]
    pub load: crate::LoadSettings,

    /// Arguments passed to the program as `args: List[String]`.
    /// Place after `--`.
    #[arg(last = true)]
    pub args: Vec<String>,
}

// ── Entry discovery ─────────────────────────────────────────────────

/// Return the fully-qualified symbol of every sort whose
/// resolved `SortRequiresInfo` row names `anthill.cli.Main`. Deterministically
/// sorted by qualified name.
fn find_main_providers(kb: &mut KnowledgeBase) -> Result<Vec<Symbol>, String> {
    let main_sym = match kb.try_resolve_symbol("anthill.cli.Main") {
        Some(s) => s,
        None => return Ok(Vec::new()),
    };
    let requires_sym = match kb.try_resolve_symbol("anthill.reflect.SortRequiresInfo") {
        Some(s) => s,
        None => return Ok(Vec::new()),
    };
    let view_sym = match kb.try_resolve_symbol("anthill.reflect.SortView") {
        Some(s) => s,
        None => return Ok(Vec::new()),
    };

    let sort_ref_field = kb.intern("sort_ref");
    let spec_field = kb.intern("spec");

    let mut providers: Vec<Symbol> = Vec::new();
    let requires = kb
        .read_facts_resolved(requires_sym, &[])
        .map_err(|e| format!("reading SortRequiresInfo facts: {e}"))?;
    for row in requires {
        // `read_facts_resolved` reifies a successful goal as a Value::Entity.
        // Read it through TermView rather than assuming that representation at
        // this boundary. Missing fields retain the old incomplete-record skip;
        // a present non-term field is loud because the sort-reference decoder
        // below is explicitly TermId-based.
        let field_term = |field: Symbol, name: &str| -> Result<Option<TermId>, String> {
            match row.named_arg(kb, field) {
                None => Ok(None),
                Some(value) => value.as_term_id().map(Some).ok_or_else(|| {
                    format!(
                        "SortRequiresInfo field `{name}` has a non-term carrier; \
                         entry discovery requires a sort-reference term"
                    )
                }),
            }
        };
        let sort_ref_tid = field_term(sort_ref_field, "sort_ref")?;
        let spec_tid = field_term(spec_field, "spec")?;
        let (Some(sr), Some(sp)) = (sort_ref_tid, spec_tid) else {
            continue;
        };

        // `spec` comes in three shapes depending on how the refining sort
        // wrote its `requires` clause (see proposal 028 §Entry-point
        // discovery). Ours is the unparameterized `Term::Fn` form.
        let spec_sym = match kb.get_term(sp) {
            Term::Ref(s) => Some(*s),
            Term::Fn {
                functor, pos_args, ..
            } if *functor == view_sym && !pos_args.is_empty() => spec_sort_symbol(kb, pos_args[0]),
            Term::Fn { functor, .. } => Some(*functor),
            _ => None,
        };
        if spec_sym != Some(main_sym) {
            continue;
        }

        if let Some(provider) = spec_sort_symbol(kb, sr) {
            providers.push(provider);
        }
    }

    providers.sort_by(|a, b| kb.qualified_name_of(*a).cmp(kb.qualified_name_of(*b)));
    providers.dedup();
    Ok(providers)
}

/// Extract the head symbol of a Term that represents a sort reference
/// (either `Term::Ref(sym)` or `Term::Fn { functor: sym, .. }`).
fn spec_sort_symbol(kb: &KnowledgeBase, tid: TermId) -> Option<Symbol> {
    match kb.get_term(tid) {
        Term::Ref(s) => Some(*s),
        Term::Fn { functor, .. } => Some(*functor),
        _ => None,
    }
}

fn print_candidates(kb: &KnowledgeBase, providers: &[Symbol]) {
    eprintln!("candidates:");
    for p in providers {
        eprintln!("  {}", kb.qualified_name_of(*p));
    }
}

// ── Loading ─────────────────────────────────────────────────────────

/// Parse user files from `paths`. Returns (parsed files, errors).
fn parse_user_files(paths: &[PathBuf]) -> (Vec<ParsedFile>, Vec<String>) {
    let mut files = Vec::new();
    let mut errors = Vec::new();
    let collected = match crate::collect_anthill_files(paths) {
        Ok(f) => f,
        Err(errs) => return (files, errs),
    };
    for path in &collected {
        let source = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                errors.push(format!("{}: read error: {e}", path.display()));
                continue;
            }
        };
        match parse::parse(&source) {
            // WI-745: stamp the path so a load error renders `path:line:col`.
            Ok(p) => files.push(p.with_path(path.clone())),
            // WI-852: `path:line:col`, the rendering a load error already had —
            // see `main.rs::load_kb_with_stdlib`.
            Err(parse_errors) => {
                errors.extend(ParseError::all_located(&parse_errors, path, &source));
            }
        }
    }
    (files, errors)
}

fn build_kb(paths: &[PathBuf], options: load::LoadOptions) -> Result<KnowledgeBase, i32> {
    let (stdlib_parsed, stdlib_errors) = stdlib::parse_embedded();
    if !stdlib_errors.is_empty() {
        // Embedded stdlib failing to parse is a build-level regression, not a
        // user-facing recoverable warning.
        for e in &stdlib_errors {
            eprintln!("error: {e}");
        }
        return Err(runner::EXIT_COMPILE);
    }

    let (user_parsed, user_errors) = parse_user_files(paths);
    if !user_errors.is_empty() {
        for e in &user_errors {
            eprintln!("error: {e}");
        }
        return Err(runner::EXIT_COMPILE);
    }

    let mut kb = KnowledgeBase::new();
    let resolver = FileSourceResolver::new(base_dirs_for(paths));

    // WI-20261009-AN6CQ: the standard library first, on its own, and sealed; the
    // program is a later load (`load::load_program` says what that holds it to).
    let library: Vec<&ParsedFile> = stdlib_parsed.iter().collect();
    let program: Vec<&ParsedFile> = user_parsed.iter().collect();
    match load::load_program_with(&mut kb, &library, &program, &resolver, options) {
        Ok(loaded) => {
            // WI-346: surface advisory load warnings (e.g. requires-shadow).
            for w in loaded.warnings() {
                eprintln!("{w}");
            }
        }
        // WI-744: every `LoadError` blocks (see `LoadError`'s doc); an advisory
        // rides `result.warnings` on the Ok path above.
        // Batched so each file is indexed once — see `main.rs::load_kb_with_stdlib`.
        Err(errs) => {
            for e in load::LoadError::render_all(&errs) {
                eprintln!("error: {e}");
            }
            return Err(runner::EXIT_COMPILE);
        }
    }

    // WI-746: the project's conventional data files, after `load_all` so the
    // entity schemas the deserializer reads are in the KB. `anthill run` shipped
    // blind to these — it assembles its own KB rather than going through
    // `load_kb_with_stdlib` — so `anthill query <dir>` saw a project's declared
    // facts and `anthill run <dir>` did not, for the same directory. A running
    // program querying its own project's data is the ordinary case, and unlike a
    // bundled binary it re-reads on every invocation, so nothing is frozen.
    if let Err(errs) = crate::load_conventional_data(&mut kb, paths, false) {
        for e in &errs {
            eprintln!("error: {e}");
        }
        return Err(runner::EXIT_COMPILE);
    }

    Ok(kb)
}

fn base_dirs_for(paths: &[PathBuf]) -> Vec<PathBuf> {
    paths
        .iter()
        .filter_map(|p| {
            if p.is_dir() {
                p.parent().map(|pp| pp.to_path_buf())
            } else {
                p.parent()
                    .and_then(|pp| pp.parent())
                    .map(|pp| pp.to_path_buf())
            }
        })
        .collect::<std::collections::HashSet<_>>()
        .into_iter()
        .collect()
}

// ── Run command ─────────────────────────────────────────────────────

/// Returns the process exit code. Error variants are still encoded as exit
/// codes (EXIT_COMPILE / EXIT_RUNTIME / EXIT_OUT_OF_RANGE); the caller just
/// forwards the number.
pub fn run(args: &RunArgs) -> i32 {
    match run_inner(args) {
        Ok(code) => code,
        Err(code) => code,
    }
}

fn run_inner(args: &RunArgs) -> Result<i32, i32> {
    let mut kb = build_kb(&args.paths, args.load.options())?;

    let providers = find_main_providers(&mut kb).map_err(|e| {
        eprintln!("error: {e}");
        runner::EXIT_COMPILE
    })?;
    let chosen = select_entry(&kb, &providers, args.entry.as_deref())?;
    let main_qname = format!("{}.main", kb.qualified_name_of(chosen));

    let mut interp = Interpreter::new(kb);
    runner::register_runtime(&mut interp)?;

    let args_value = runner::build_args_value(&mut interp, &args.args).map_err(|e| {
        eprintln!("error: {e}");
        runner::EXIT_RUNTIME
    })?;

    let result = interp.call(&main_qname, &anthill_core::eval::HostValue::all(&[args_value])).map(|h| h.value);
    Ok(runner::exit_code_from_main(interp.kb(), result))
}

fn select_entry(
    kb: &KnowledgeBase,
    providers: &[Symbol],
    entry: Option<&str>,
) -> Result<Symbol, i32> {
    match providers.len() {
        0 => {
            eprintln!(
                "error: no program entry found (expected `sort … requires anthill.cli.Main`)"
            );
            Err(runner::EXIT_COMPILE)
        }
        1 => {
            let only = providers[0];
            if let Some(req) = entry {
                if kb.qualified_name_of(only) != req {
                    eprintln!(
                        "error: --entry {req} does not match the sole program entry {}",
                        kb.qualified_name_of(only)
                    );
                    return Err(runner::EXIT_COMPILE);
                }
            }
            Ok(only)
        }
        n => match entry {
            None => {
                eprintln!("error: ambiguous program entry — {n} sorts provide anthill.cli.Main");
                print_candidates(kb, providers);
                eprintln!("pass --entry <sort> to select one");
                Err(runner::EXIT_COMPILE)
            }
            Some(req) => providers
                .iter()
                .find(|p| kb.qualified_name_of(**p) == req)
                .copied()
                .ok_or_else(|| {
                    eprintln!("error: --entry {req} is not among the program entries");
                    print_candidates(kb, providers);
                    runner::EXIT_COMPILE
                }),
        },
    }
}
