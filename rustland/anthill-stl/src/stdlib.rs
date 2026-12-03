//! The canonical embedded standard-library source set, shared by every anthill
//! binary (the CLI `run`/`check`/`prove` commands and `anthill-todo`).
//!
//! This list used to be duplicated — one copy in anthill-cli, one in
//! anthill-todo — which DRIFTED apart (each missing files the other carried).
//! It is now the single source of truth both binaries call.
//!
//! ## Why the list is explicit and ORDERED (not an alphabetical dir walk)
//!
//! Load order is significant: operation/spec dispatch resolves against the
//! `provides` facts in load order, so a derived-algebra file (`prelude/algebra`,
//! `prelude/lattice`) loaded *before* the base type files it builds on can
//! hijack `+` / `compare` dispatch and send a primitive operation into infinite
//! recursion. An earlier alphabetical-walk version of this list put `algebra`
//! ahead of `int64`/`numeric`/`string` and overflowed the stack on the first
//! program that sorted or summed (e.g. `anthill-todo status`). The order below
//! is dependency-respecting: primitives → base types → eq/ordered/numeric →
//! collections → derived algebra → the rest. `tests/stdlib_drift_test` walks the
//! source trees and fails loudly if a `.anthill` file is added or removed
//! without being placed here, so completeness is enforced without ceding the
//! ordering to the filesystem.

use anthill_core::parse;
use anthill_core::parse::error::ParseError;
use anthill_core::parse::ir::ParsedFile;

/// `(label, source)` for every embedded `.anthill` file, in load order. The
/// label is a human-readable path used only in parse-error messages, and is
/// the key `tests/stdlib_drift_test` reconciles against the on-disk trees.
pub static SOURCES: &[(&str, &str)] = &[
    // ── prelude (dependency order: base types before derived algebra) ──
    (
        "anthill/prelude/primitives",
        include_str!("../../../stdlib/anthill/prelude/primitives.anthill"),
    ),
    (
        "anthill/prelude/bool",
        include_str!("../../../stdlib/anthill/prelude/bool.anthill"),
    ),
    (
        "anthill/prelude/int64",
        include_str!("../../../stdlib/anthill/prelude/int64.anthill"),
    ),
    (
        "anthill/prelude/bigint",
        include_str!("../../../stdlib/anthill/prelude/bigint.anthill"),
    ),
    (
        "anthill/prelude/float",
        include_str!("../../../stdlib/anthill/prelude/float.anthill"),
    ),
    (
        "anthill/prelude/string",
        include_str!("../../../stdlib/anthill/prelude/string.anthill"),
    ),
    (
        "anthill/prelude/eq",
        include_str!("../../../stdlib/anthill/prelude/eq.anthill"),
    ),
    (
        "anthill/prelude/named_tuple",
        include_str!("../../../stdlib/anthill/prelude/named_tuple.anthill"),
    ),
    (
        "anthill/prelude/ordered",
        include_str!("../../../stdlib/anthill/prelude/ordered.anthill"),
    ),
    (
        "anthill/prelude/totalfloat",
        include_str!("../../../stdlib/anthill/prelude/totalfloat.anthill"),
    ),
    // WI-20260825-1WBZT — `Additive` / `Multiplicative`, the `+` `-` and `*` syntax
    // categories. BEFORE `numeric`, which reaches all four operations through them
    // (`provides Additive[T = T]`) instead of declaring them itself; `prelude/algebra`'s
    // `Ring` does the same, further down.
    (
        "anthill/prelude/arithmetic",
        include_str!("../../../stdlib/anthill/prelude/arithmetic.anthill"),
    ),
    (
        "anthill/prelude/numeric",
        include_str!("../../../stdlib/anthill/prelude/numeric.anthill"),
    ),
    (
        "anthill/prelude/monad",
        include_str!("../../../stdlib/anthill/prelude/monad.anthill"),
    ),
    (
        "anthill/prelude/delay",
        include_str!("../../../stdlib/anthill/prelude/delay.anthill"),
    ),
    (
        "anthill/prelude/option",
        include_str!("../../../stdlib/anthill/prelude/option.anthill"),
    ),
    // Beside `option`, and after the `monad` both provide into. `Result` is the
    // DENOTATION of the `Error` effect (proposal 027.4) — its `reflect` calls
    // `Error.raise`, declared much further down in `effects`, which is fine:
    // `scan_definitions` pass 1 defines every name across every file before any
    // body is checked (WI-321). What DOES need to precede it is `monad`, which
    // this file's `provides` dispatches into.
    (
        "anthill/prelude/result",
        include_str!("../../../stdlib/anthill/prelude/result.anthill"),
    ),
    (
        "anthill/prelude/list",
        include_str!("../../../stdlib/anthill/prelude/list.anthill"),
    ),
    (
        "anthill/prelude/pair",
        include_str!("../../../stdlib/anthill/prelude/pair.anthill"),
    ),
    (
        "anthill/prelude/unit",
        include_str!("../../../stdlib/anthill/prelude/unit.anthill"),
    ),
    (
        "anthill/prelude/nothing",
        include_str!("../../../stdlib/anthill/prelude/nothing.anthill"),
    ),
    (
        "anthill/prelude/set",
        include_str!("../../../stdlib/anthill/prelude/set.anthill"),
    ),
    // Beside `set`, and after the `list` / `ordered` it is built out of — for readability
    // only. Nothing here dispatches into it (no `provides`), so unlike the derived-algebra
    // files above it has no ordering HAZARD; `scan_definitions` pass 1 defines every name
    // across every file first (WI-321), so the references resolve wherever it sits.
    (
        "anthill/prelude/sortedset",
        include_str!("../../../stdlib/anthill/prelude/sortedset.anthill"),
    ),
    // WI-20260926-QCJ0B — `Set`'s provider for an element type with `Hash`, kept as a
    // `Map`'s keys.
    (
        "anthill/prelude/hashset",
        include_str!("../../../stdlib/anthill/prelude/hashset.anthill"),
    ),
    // Library proposal 001-map, phases 1–2 (WI-20261015-H6323): the read-only map interface
    // `Map` provides.
    (
        "anthill/prelude/map_readable",
        include_str!("../../../stdlib/anthill/prelude/map_readable.anthill"),
    ),
    (
        "anthill/prelude/map",
        include_str!("../../../stdlib/anthill/prelude/map.anthill"),
    ),
    // WI-20260824-VT8CF — BEFORE `field`, which now reaches `div` through it
    // (`provides Divisible[T = T]`) instead of declaring a second one.
    (
        "anthill/prelude/division",
        include_str!("../../../stdlib/anthill/prelude/division.anthill"),
    ),
    (
        "anthill/prelude/field",
        include_str!("../../../stdlib/anthill/prelude/field.anthill"),
    ),
    (
        "anthill/prelude/sort",
        include_str!("../../../stdlib/anthill/prelude/sort.anthill"),
    ),
    (
        "anthill/prelude/meta",
        include_str!("../../../stdlib/anthill/prelude/meta.anthill"),
    ),
    (
        "anthill/prelude/function",
        include_str!("../../../stdlib/anthill/prelude/function.anthill"),
    ),
    (
        "anthill/prelude/collection",
        include_str!("../../../stdlib/anthill/prelude/collection.anthill"),
    ),
    (
        "anthill/prelude/iteration",
        include_str!("../../../stdlib/anthill/prelude/iteration.anthill"),
    ),
    (
        "anthill/prelude/iterable",
        include_str!("../../../stdlib/anthill/prelude/iterable.anthill"),
    ),
    (
        "anthill/prelude/finite_collection",
        include_str!("../../../stdlib/anthill/prelude/finite_collection.anthill"),
    ),
    (
        "anthill/prelude/mutable_collection",
        include_str!("../../../stdlib/anthill/prelude/mutable_collection.anthill"),
    ),
    (
        "anthill/prelude/indexed_seq",
        include_str!("../../../stdlib/anthill/prelude/indexed_seq.anthill"),
    ),
    (
        "anthill/prelude/stream",
        include_str!("../../../stdlib/anthill/prelude/stream.anthill"),
    ),
    (
        "anthill/prelude/combinators",
        include_str!("../../../stdlib/anthill/prelude/combinators.anthill"),
    ),
    (
        "anthill/prelude/finite_stream",
        include_str!("../../../stdlib/anthill/prelude/finite_stream.anthill"),
    ),
    (
        "anthill/prelude/finite_combinators",
        include_str!("../../../stdlib/anthill/prelude/finite_combinators.anthill"),
    ),
    (
        "anthill/prelude/logical_stream",
        include_str!("../../../stdlib/anthill/prelude/logical_stream.anthill"),
    ),
    (
        "anthill/prelude/relation",
        include_str!("../../../stdlib/anthill/prelude/relation.anthill"),
    ),
    (
        "anthill/prelude/lattice",
        include_str!("../../../stdlib/anthill/prelude/lattice.anthill"),
    ),
    (
        "anthill/prelude/effects",
        include_str!("../../../stdlib/anthill/prelude/effects.anthill"),
    ),
    (
        "anthill/prelude/effects-runtime",
        include_str!("../../../stdlib/anthill/prelude/effects-runtime.anthill"),
    ),
    (
        "anthill/prelude/external",
        include_str!("../../../stdlib/anthill/prelude/external.anthill"),
    ),
    (
        "anthill/prelude/permission",
        include_str!("../../../stdlib/anthill/prelude/permission.anthill"),
    ),
    (
        "anthill/prelude/cell",
        include_str!("../../../stdlib/anthill/prelude/cell.anthill"),
    ),
    (
        "anthill/prelude/mutable_stack",
        include_str!("../../../stdlib/anthill/prelude/mutable_stack.anthill"),
    ),
    (
        "anthill/prelude/console",
        include_str!("../../../stdlib/anthill/prelude/console.anthill"),
    ),
    (
        "anthill/prelude/time",
        include_str!("../../../stdlib/anthill/prelude/time.anthill"),
    ),
    (
        "anthill/prelude/algebra",
        include_str!("../../../stdlib/anthill/prelude/algebra.anthill"),
    ),
    // ── geometry ──
    (
        "anthill/geometry",
        include_str!("../../../stdlib/anthill/geometry.anthill"),
    ),
    // ── memory (relations `reflect`'s accessors declare in their `ensures`) ──
    (
        "anthill/memory/memory",
        include_str!("../../../stdlib/anthill/memory/memory.anthill"),
    ),
    // ── reflect ──
    (
        "anthill/reflect/reflect",
        include_str!("../../../stdlib/anthill/reflect/reflect.anthill"),
    ),
    (
        "anthill/reflect/typing",
        include_str!("../../../stdlib/anthill/reflect/typing.anthill"),
    ),
    (
        "anthill/reflect/feed",
        include_str!("../../../stdlib/anthill/reflect/feed.anthill"),
    ),
    // ── realization ──
    (
        "anthill/realization/realization",
        include_str!("../../../stdlib/anthill/realization/realization.anthill"),
    ),
    (
        "anthill/realization/runtime",
        include_str!("../../../stdlib/anthill/realization/runtime.anthill"),
    ),
    (
        "anthill/realization/platform",
        include_str!("../../../stdlib/anthill/realization/platform.anthill"),
    ),
    (
        "anthill/realization/rust_std",
        include_str!("../../../stdlib/anthill/realization/rust_std.anthill"),
    ),
    (
        "anthill/realization/cpp_std",
        include_str!("../../../stdlib/anthill/realization/cpp_std.anthill"),
    ),
    (
        "anthill/realization/witness",
        include_str!("../../../stdlib/anthill/realization/witness.anthill"),
    ),
    (
        "anthill/realization/policy",
        include_str!("../../../stdlib/anthill/realization/policy.anthill"),
    ),
    (
        "anthill/realization/rust_anthill",
        include_str!("../../../stdlib/anthill/realization/rust_anthill.anthill"),
    ),
    (
        "anthill/realization/scala_std",
        include_str!("../../../stdlib/anthill/realization/scala_std.anthill"),
    ),
    (
        "anthill/realization/scala_caps",
        include_str!("../../../stdlib/anthill/realization/scala_caps.anthill"),
    ),
    // ── persistence ──
    (
        "anthill/persistence/store",
        include_str!("../../../stdlib/anthill/persistence/store.anthill"),
    ),
    (
        "anthill/persistence/filesystem",
        include_str!("../../../stdlib/anthill/persistence/filesystem.anthill"),
    ),
    // No `anthill/persistence/sql`: it moved to `examples/sql-store/` (WI-934).
    // ── cli ──
    (
        "anthill/cli/main",
        include_str!("../../../stdlib/anthill/cli/main.anthill"),
    ),
    (
        "anthill/cli/spec",
        include_str!("../../../stdlib/anthill/cli/spec.anthill"),
    ),
    (
        "anthill/cli/parse",
        include_str!("../../../stdlib/anthill/cli/parse.anthill"),
    ),
    (
        "anthill/cli/help",
        include_str!("../../../stdlib/anthill/cli/help.anthill"),
    ),
    // ── kernel + logic (resolver primitives / proof-axiom schemas; consumed
    //    by `prove … by derivation`, inert for ordinary evaluation) ──
    (
        "anthill/kernel/kernel",
        include_str!("../../../stdlib/anthill/kernel/kernel.anthill"),
    ),
    (
        "anthill/logic/minimal",
        include_str!("../../../stdlib/anthill/logic/minimal.anthill"),
    ),
    (
        "anthill/logic/constructive",
        include_str!("../../../stdlib/anthill/logic/constructive.anthill"),
    ),
    (
        "anthill/logic/classical",
        include_str!("../../../stdlib/anthill/logic/classical.anthill"),
    ),
    // ── Rust-language spec-satisfaction bindings (this crate's own anthill/
    //    tree). These carry `fact Eq[T = String]`, `fact Numeric[T = Int64]`,
    //    etc. — the impls the typer's spec dispatch resolves against. Loaded
    //    last so they refine the base definitions above. ──
    (
        "rustland/anthill-stl/bool",
        include_str!("../anthill/bool.anthill"),
    ),
    (
        "rustland/anthill-stl/int64",
        include_str!("../anthill/int64.anthill"),
    ),
    (
        "rustland/anthill-stl/bigint",
        include_str!("../anthill/bigint.anthill"),
    ),
    (
        "rustland/anthill-stl/float",
        include_str!("../anthill/float.anthill"),
    ),
    (
        "rustland/anthill-stl/string",
        include_str!("../anthill/string.anthill"),
    ),
    (
        "rustland/anthill-stl/geometry",
        include_str!("../anthill/geometry.anthill"),
    ),
    // WI-880: the REFLECTION surface's `operation_map`. Same load-bearing shape the
    // persistence note below describes, and with a wider blast radius: a bundle without
    // this file has no `extract` / `term_field` / `as_term` / `make_fn` at all, because
    // those registrations moved off the hardcoded list in `eval/builtins.rs` and onto
    // this block. `anthill-todo` itself reflects over terms, so dropping it is not a
    // library-only loss.
    (
        "rustland/anthill-stl/reflect",
        include_str!("../anthill/reflect.anthill"),
    ),
    // WI-931: this one also carries `operation_map`, which is what registers the
    // six storage operations with the interpreter — a bundle without it has no
    // `persist` / `retract` at all.
    (
        "rustland/anthill-stl/persistence",
        include_str!("../anthill/persistence.anthill"),
    ),
    // WI-20260922-BRT4Y: the LAST hardcoded registrations' bindings — `anthill.kernel`'s
    // structural tests, `Map`, the relational algebra, the runtime-effect surface and the
    // dispatch-value readers. Load-bearing twice over: a bundle without them has none of
    // those operations, and since this ticket the stdlib declares them
    // `@[host_implemented]`, so it does not even LOAD without them.
    (
        "rustland/anthill-stl/kernel",
        include_str!("../anthill/kernel.anthill"),
    ),
    ("rustland/anthill-stl/map", include_str!("../anthill/map.anthill")),
    (
        "rustland/anthill-stl/named_tuple",
        include_str!("../anthill/named_tuple.anthill"),
    ),
    (
        "rustland/anthill-stl/relation",
        include_str!("../anthill/relation.anthill"),
    ),
    (
        "rustland/anthill-stl/effects",
        include_str!("../anthill/effects.anthill"),
    ),
    (
        "rustland/anthill-stl/runtime",
        include_str!("../anthill/runtime.anthill"),
    ),
    // WI-20261017-JRHZ0: `anthill.prelude.todo`, the hole. The stdlib declares it
    // `@[host_implemented]`, so it does not load without this block.
    (
        "rustland/anthill-stl/prelude",
        include_str!("../anthill/prelude.anthill"),
    ),
];

// Build-time tripwire: a fully-empty embedded set means the layout moved or the
// list was wrongly cleared. `include_str!` already fails the compile loudly if
// a listed file vanishes; this covers the emptied-list case (the deleted
// anthill-cli build.rs panicked the build on an empty stdlib root — restore a
// build-time guard rather than relying on `tests/stdlib_drift_test` alone).
const _: () = assert!(!SOURCES.is_empty());

/// Parse all embedded stdlib sources, in load order. Returns (parsed files,
/// parse errors). A non-empty errors vec means the embedded sources are
/// malformed at compile time — a build regression, not a user-facing condition.
pub fn parse_embedded() -> (Vec<ParsedFile>, Vec<String>) {
    parse_embedded_sources(SOURCES, "stdlib")
}

/// WI-886 — [`parse_embedded`] over an ARBITRARY embedded `(label, source)` set, so a
/// second one does not become a third copy of this loop. `origin` prefixes each error
/// ("stdlib", "bundle", "cpp binding"), which is the only thing the copies varied and
/// the thing the newest of them had dropped.
///
/// Callers today: this module's own `SOURCES`; the CLI's cpp binding set
/// (`anthill_cpp_gen::BINDING_SOURCES`); `anthill-todo`'s `BUNDLE_SOURCES`.
///
/// The label is a logical entry name, not a file on disk — but it names the source
/// exactly, which is what WI-852's located rendering (`line:col`, not a byte offset)
/// asks of it, and each parsed file carries it as its path (`<label>.anthill`), so a
/// diagnostic about the file's text names the file.
pub fn parse_embedded_sources(
    sources: &[(&str, &str)],
    origin: &str,
) -> (Vec<ParsedFile>, Vec<String>) {
    let mut files = Vec::new();
    let mut errors = Vec::new();

    for &(path, source) in sources {
        match parse::parse(source) {
            // WI-20261121-MVQP8 — the entry names itself, so a diagnostic that names a
            // clause of it (a law's generated label) says where the clause is written:
            // `anthill/prelude/eq.anthill:81:17`, where it used to say `81:17` of no file.
            Ok(parsed) => files.push(parsed.with_path(std::path::PathBuf::from(format!("{path}.anthill")))),
            Err(errs) => errors.extend(
                ParseError::all_located(&errs, std::path::Path::new(path), source)
                    .into_iter()
                    .map(|located| format!("{origin} {located}")),
            ),
        }
    }

    (files, errors)
}
