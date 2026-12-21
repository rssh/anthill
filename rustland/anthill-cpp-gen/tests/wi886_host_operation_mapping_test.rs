//! WI-886 — cpp-gen's per-carrier host surface is DATA, and an operation with no C++
//! realization is a codegen error rather than a call to a function that does not exist.
//!
//! THE PRE-FIX MEASUREMENT, driven through `anthill codegen cpp` on a program that
//! codegen'd "successfully" (exit 0, header written, nothing reported):
//!
//! ```text
//!     static bool nanny(double a)              { return isNaN(a); }
//!     static int64_t icmp(int64_t a, int64_t b){ return compare(a, b); }
//!     static int64_t imax(int64_t a, int64_t b){ return max(a, b); }
//!     static bool lo(int64_t a)                { return gt(a, minValue()); }
//! ```
//!
//! Four unresolvable C++ names. The cause was three hand-written Rust tables
//! (`render_as_math_call`, `render_as_math_constant`, and the per-carrier half of
//! `render_as_operator`) enumerating the same surface WI-876 had just given a
//! declarative channel — so they drifted from the rust runtime AND from each other:
//! `Float`'s IEEE predicates and every `Int64` operation WI-876/WI-884 declared were
//! absent, while the comparisons were still keyed on the SPEC op `PartialOrd.gt` that
//! WI-876 had moved to `Float.gt`. The fall-through that emitted them —
//! `Ok(format!("{fn_short}(...)"))` — reported nothing.
//!
//! The tables are gone; `HostOpTable` reads `kb.host_op_mappings()` filtered to
//! `lang == "cpp"`, fed by `rustland/anthill-cpp-gen/anthill/{float,int64}.anthill`.
//!
//! Reference: WI-876 (the channel and its `lang` column), WI-881 (which measured the
//! divergence), WI-879/WI-880 (the same argument for the SLD registry and the
//! remaining spec-op-keyed eval registrations).

use super::common;

use std::process::Command;

use anthill_cpp_gen::{
    emit_namespace_header, emit_runtime_header, emit_traits_struct, CodegenContext,
};
use common::{
    collect_anthill_files, cpp_bindings_dir, find_cxx, load_kb_with, load_kb_with_extras,
    rustland_root, scratch_dir,
};

/// Wrap `body` expressions in a namespace with one operation each and emit the traits
/// struct. Each entry is `(op_name, params, return_type, body)`.
fn emit_ops(ns: &str, ops: &[(&str, &str, &str, &str)]) -> Result<String, String> {
    let decls: String = ops
        .iter()
        .map(|(name, params, ret, body)| {
            format!("            operation {name}({params}) -> {ret} = {body}\n")
        })
        .collect();
    let source = format!(
        r#"
        namespace {ns}
          import anthill.prelude.{{Float, Int64, Bool, String}}
          -- WI-20260825-KD9SW: some `ops` bodies write `add` out; a minted `+` would need
          -- nothing, but a WRITTEN name is an ordinary name and comes in by import.
          import anthill.prelude.Additive.{{add}}
          sort Calc
{decls}          end
        end
    "#
    );
    let mut kb = load_kb_with(&source);
    emit_traits_struct(&mut kb, &format!("{ns}.Calc")).map_err(|e| e.message)
}

/// The cpp `host_fn` template of each named operation, from a stdlib+cpp-bindings KB.
/// Panics on a name with no cpp mapping — every caller is asserting about one it
/// expects to exist, and "absent" would otherwise read as "different".
fn cpp_templates(op_qns: &[&str]) -> std::collections::BTreeMap<String, String> {
    let kb = load_kb_with("\nnamespace test.wi886_map\n  sort S\n  end\nend\n");
    op_qns
        .iter()
        .map(|qn| {
            let m = kb
                .host_op_mappings()
                .iter()
                .find(|m| m.lang == "cpp" && m.member_qn == *qn)
                .unwrap_or_else(|| panic!("{qn} must have a cpp mapping"));
            (m.member_qn.clone(), m.host_fn.clone())
        })
        .collect()
}

// ── The gaps the ticket named ────────────────────────────────────────

/// `Float.isNaN` / `isInfinite` / `isFinite` were in NO cpp table — the whole reason
/// the sort declares them is that `eq` cannot detect NaN, and cpp-gen emitted
/// `isNaN(a)`. `<cmath>`'s `std::isnan` family is the realization.
#[test]
fn float_ieee_predicates_lower_from_the_binding() {
    let cpp = emit_ops(
        "test.wi886_pred",
        &[
            ("nan1", "a: Float", "Bool", "Float.isNaN(a)"),
            ("inf1", "a: Float", "Bool", "Float.isInfinite(a)"),
            ("fin1", "a: Float", "Bool", "Float.isFinite(a)"),
        ],
    )
    .expect("emit");
    assert!(cpp.contains("return std::isnan(a);"), "isNaN:\n{cpp}");
    assert!(cpp.contains("return std::isinf(a);"), "isInfinite:\n{cpp}");
    assert!(cpp.contains("return std::isfinite(a);"), "isFinite:\n{cpp}");
}

/// The `Int64` half: `max`/`min`/`compare` (WI-876) and `minValue`/`maxValue`
/// (WI-884) were declared on the carrier and unknown to every cpp table.
///
/// `compare` and `sign` need a non-capturing lambda rather than an expression, because
/// the C++ reads each argument twice and a template that repeated `$1` would EVALUATE
/// it twice — the arguments arrive as already-lowered expressions, which may be calls.
#[test]
fn int64_carrier_operations_lower_from_the_binding() {
    let cpp = emit_ops(
        "test.wi886_int",
        &[
            ("mx", "a: Int64, b: Int64", "Int64", "Int64.max(a, b)"),
            ("mn", "a: Int64, b: Int64", "Int64", "Int64.min(a, b)"),
            ("lo", "n: Int64", "Bool", "Int64.gt(n, Int64.minValue())"),
            ("hi", "n: Int64", "Bool", "Int64.lt(n, Int64.maxValue())"),
            ("cmp", "a: Int64, b: Int64", "Int64", "Int64.compare(a, b)"),
        ],
    )
    .expect("emit");
    assert!(cpp.contains("return std::max(a, b);"), "max:\n{cpp}");
    assert!(cpp.contains("return std::min(a, b);"), "min:\n{cpp}");
    assert!(
        cpp.contains("(n > std::numeric_limits<int64_t>::min())"),
        "minValue:\n{cpp}"
    );
    assert!(
        cpp.contains("(n < std::numeric_limits<int64_t>::max())"),
        "maxValue:\n{cpp}"
    );
    // Each argument appears ONCE at the call, in the lambda's argument list.
    assert!(
        cpp.contains("(l > r) - (l < r)); }(a, b);"),
        "compare must bind its operands rather than repeat them:\n{cpp}"
    );
}

/// A nullary mapping is its template verbatim, and it must reach BOTH call forms —
/// `pi` (a `var_ref`) and `pi()` (a zero-argument apply). WI-881 measured that
/// distinction the hard way on `tau`: a `@[simp]` head is an APPLICATION, so it
/// rewrote `tau()` and left the bare spelling dead. A backend that lowered only one
/// of them would have the same half-working shape.
#[test]
fn a_nullary_mapping_lowers_bare_and_applied() {
    // The bare form needs the member IMPORTED — a qualified `Float.pi` without
    // parentheses does not resolve ("expected resolved name, got unresolved"), which
    // is the loader's business and not this backend's.
    let source = r#"
        namespace test.wi886_const
          import anthill.prelude.{Float}
          import anthill.prelude.Float.{pi}
          sort Calc
            operation bare(n: Float) -> Float = pi
            operation applied(n: Float) -> Float = Float.tau()
          end
        end
    "#;
    let mut kb = load_kb_with(source);
    let cpp = emit_traits_struct(&mut kb, "test.wi886_const.Calc").expect("emit");
    assert!(cpp.contains("return 3.141592653589793;"), "bare pi:\n{cpp}");
    assert!(
        cpp.contains("return 6.283185307179586;"),
        "applied tau:\n{cpp}"
    );
}

/// `Float.floor` returns `Int64` in anthill and `double` in `<cmath>`, so the template
/// carries the cast. Without it the value still converted — a `return` statement
/// narrows implicitly — but only because the enclosing signature happened to say
/// `int64_t`.
#[test]
fn a_template_may_state_the_conversion_its_signature_needs() {
    let cpp = emit_ops(
        "test.wi886_floor",
        &[("fl", "a: Float", "Int64", "Float.floor(a)")],
    )
    .expect("emit");
    assert!(
        cpp.contains("return static_cast<int64_t>(std::floor(a));"),
        "floor:\n{cpp}"
    );
}

// ── The silent fall-through, now loud ────────────────────────────────

/// THE ACCEPTANCE's second clause. WI-890 filled `String`'s binding block, but LEFT
/// `toUpper`/`toLower` out on purpose: full Unicode case mapping has no C++17
/// standard-library realization and an ASCII-only one would silently diverge on
/// non-ASCII input (the WI-884 defect). So they have no body and no C++ realization —
/// and cpp-gen must say so, naming the operation and the block that would fix it,
/// instead of emitting `toUpper(s)`.
///
/// Asserted on `Err`, not on a degraded body: a broken host binding is a FAULT, not a
/// capability gap, so it stays FATAL by default (WI-891) and aborts the whole emit —
/// `synthesise_body_for` never sees the `capability_gap` flag for it. Degrading it
/// would be less loud than the defect it replaced: `toUpper(s)` at least failed the C++
/// build, while the old `return {};` compiled and answered zero.
#[test]
fn an_operation_with_no_body_and_no_cpp_realization_is_a_codegen_error() {
    let err = emit_ops(
        "test.wi886_gap",
        &[("up", "s: String", "String", "String.toUpper(s)")],
    )
    .expect_err("an unrealized operation must refuse the whole emit");
    assert!(
        err.contains("anthill.prelude.String.toUpper"),
        "the message must name the operation: {err}"
    );
    assert!(
        err.contains("provides anthill.prelude.String language cpp"),
        "...and the carrier whose binding block would fix it: {err}"
    );
    assert!(
        err.contains("operation_map"),
        "...and the clause to write: {err}"
    );
}

/// The refusal is scoped to BODY-LESS operations. A user's own bodied operation still
/// lowers to a plain call on the emitted sibling member — that fall-through is correct
/// and must not be caught by the check.
#[test]
fn a_bodied_operation_still_lowers_to_a_plain_call() {
    let cpp = emit_ops(
        "test.wi886_own",
        &[
            ("twice", "n: Int64", "Int64", "add(n, n)"),
            ("quad", "n: Int64", "Int64", "twice(twice(n))"),
        ],
    )
    .expect("a bodied sibling is emitted in the same struct and callable by name");
    assert!(
        cpp.contains("return twice(twice(n));"),
        "sibling call:\n{cpp}"
    );
}

/// `Int64.mod` was MAPPED TO `%` in the deleted operator table, and that was a silent
/// WRONG ANSWER, not merely a missing entry: anthill's `mod` is documented "always
/// non-negative" and C++ `%` follows the DIVIDEND's sign, so `-7 mod 3` answered `-1`
/// where the interpreter answers `2`. `%` realizes `rem`, which is now mapped to it.
///
/// Asserted on the MAPPING rather than on emitted C++ because `Int64.mod` carries an
/// `Error[DivisionByZero]` effect row, so a caller must declare it and the emitted
/// method returns `tl::expected` — machinery that says nothing about this correction.
/// The lambda shape it shares with `sign` and `compare` is compiled and RUN by the
/// end-to-end test below.
#[test]
fn int64_mod_is_the_non_negative_one_and_rem_is_the_c_operator() {
    let m = cpp_templates(&["anthill.prelude.Int64.mod", "anthill.prelude.Int64.rem"]);
    assert_eq!(m["anthill.prelude.Int64.rem"], "($1 % $2)");
    let md = &m["anthill.prelude.Int64.mod"];
    assert!(
        md.contains("((l % r) + r) % r"),
        "mod must correct the sign of C++ `%`, got {md:?}"
    );
}

// ── The table's own checks ───────────────────────────────────────────

/// Build a `CodegenContext` over a `provides Widget language cpp` block whose sole
/// mapping is `template`, and return the refusal. The two malformed-binding tests
/// differ only in the operation's parameter list, the template, and what the message
/// must say — the scaffold around them is the same twenty lines.
fn refuse_binding(ns: &str, params: &str, template: &str) -> String {
    let kb = load_kb_with(&format!(
        r#"
        namespace {ns}
          import anthill.prelude.{{Int64}}
          sort Widget
            entity w(v: Int64)
            operation squish({params}) -> Int64 @[host_implemented]
          end
          provides Widget language cpp
            operation_map {{ squish: "{template}" }}
          end
        end
    "#
    ));
    match CodegenContext::new(&kb) {
        Err(e) => e.message,
        Ok(_) => panic!("{ns}: the template {template:?} must be refused"),
    }
}

/// The cpp peer of the rust registry's arity column (WI-876). Checked when the table
/// is BUILT rather than at a call site, so a binding whose template drops or invents an
/// argument is caught even when nothing calls it.
#[test]
fn a_template_whose_slots_disagree_with_the_arity_is_refused() {
    let err = refuse_binding(
        "test.wi886_arity",
        "a: Widget, b: Widget",
        "host_squish($1)",
    );
    assert!(
        err.contains("test.wi886_arity.Widget.squish"),
        "must name the operation: {err}"
    );
    assert!(
        err.contains("takes 2 argument(s)") && err.contains("$1"),
        "must say what disagrees: {err}"
    );
}

/// EXACTLY ONCE, not merely "all present". A template that repeats a slot evaluates
/// that argument twice — the arguments arrive as already-lowered expressions, which may
/// be calls — and it is the rule the binding files' lambdas exist to obey, so the check
/// must actually enforce it rather than accept any set-equal spelling.
#[test]
fn a_template_that_repeats_a_slot_is_refused() {
    let err = refuse_binding("test.wi886_twice", "a: Widget", "($1 > 0 ? $1 : 0)");
    assert!(
        err.contains("EXACTLY ONCE"),
        "must say why repeating is refused: {err}"
    );
}

/// A `$` that introduces nothing is refused too — `"std::fabs($)"` would otherwise
/// reach the emitted C++ verbatim.
#[test]
fn a_malformed_placeholder_is_refused() {
    let err = refuse_binding("test.wi886_malformed", "a: Widget", "host_squish($)");
    assert!(
        err.contains("not followed by an argument index"),
        "unexpected message: {err}"
    );
}

// ── Includes ─────────────────────────────────────────────────────────

/// `<cmath>` used to be an unconditional `ctx.requested_includes` insert inside the
/// deleted math table; it now rides the `IncludeMapping` probes in
/// `stdlib/anthill/realization/cpp_std.anthill`, where cpp's other "host spelling ->
/// header" entries already live.
///
/// ONCE, though three probes matched. `Includes::render` deduped nothing before this
/// ticket, which was invisible while no two probes shared a directive.
#[test]
fn the_cmath_include_comes_from_the_probe_table_exactly_once() {
    let source = r#"
        namespace test.wi886_inc
          import anthill.prelude.{Float, Bool}
          sort Calc
            operation r(x: Float) -> Float = Float.sqrt(x)
            operation m(a: Float, b: Float) -> Float = Float.max(a, b)
            operation n(a: Float) -> Bool = Float.isNaN(a)
          end
        end
    "#;
    let mut kb = load_kb_with(source);
    let header = emit_namespace_header(&mut kb, "test.wi886_inc").expect("emit header");
    assert_eq!(
        header.matches("#include <cmath>").count(),
        1,
        "three cmath spellings, one include:\n{header}"
    );
}

// ── Anti-drift ───────────────────────────────────────────────────────

/// THE CHECK THAT KEEPS THIS FIXED. The ticket's defect was not a missing entry, it
/// was TWO ENUMERATIONS OF ONE SURFACE that nothing reconciled. Both are now
/// `operation_map` data, so the reconciliation is mechanical: every operation the RUST
/// binding realizes for a carrier that also has a cpp binding block must be realized
/// there too.
///
/// Not the converse, and WI-880 CLOSED the asymmetry this paragraph used to describe:
/// cpp mapped MORE (`Float.div`, `Int64.abs`, the IEEE predicates) only because those
/// were rust builtins registered by hardcoded qualified name rather than through a
/// binding block. They ride the rust binding now, as does the arithmetic family, so the
/// check below became stricter with no edit here — which is what "worded so that closing
/// it makes the check stricter without editing" was for. Two kinds of gap remain, and
/// the check treats them differently because they ARE different: `BigInt` has no cpp
/// binding block at all, so the carrier-level filter below excludes it wholesale; while
/// `String` HAS one and deliberately omits two operations, which needs a name —
/// `DELIBERATELY_UNREALIZED_IN_CPP`, and the reason is argued at the mapping site.
///
/// IT ALSO EMITS, which no other test here can: the rest of this file runs on the
/// harness's KB (stdlib directory + cpp bindings), while the CLI's cpp codegen builds
/// stdlib + RUST bindings + cpp bindings (`load_kb_for_cpp_codegen`). That is the only
/// assembly where both languages' binding blocks coexist — duplicate `provides` facts,
/// two `Implementation`s per carrier — and it is the one a user gets. Emitting here is
/// what makes the suite cover it at all.
#[test]
fn every_rust_realized_primitive_operation_is_realized_in_cpp() {
    // The rust-side bindings are NOT part of the cpp-gen harness's KB (it loads
    // `anthill-cpp-gen/anthill/` instead), so this test loads both — the only place in
    // the tree that sees the two enumerations at once, which is the point.
    let rust_bindings =
        collect_anthill_files(&rustland_root().join("rustland/anthill-stl/anthill"));
    assert!(!rust_bindings.is_empty(), "rust bindings must be readable");
    let mut kb = load_kb_with_extras(
        r#"
        namespace test.wi886_drift
          import anthill.prelude.{Float, Int64, Bool}
          sort Calc
            operation nan1(a: Float) -> Bool = Float.isNaN(a)
            operation mx(a: Int64, b: Int64) -> Int64 = Int64.max(a, b)
          end
        end
    "#,
        &rust_bindings,
    );
    let cpp = emit_traits_struct(&mut kb, "test.wi886_drift.Calc")
        .expect("the CLI's assembly — both languages' bindings loaded — must still emit");
    assert!(
        cpp.contains("std::isnan(a)") && cpp.contains("std::max(a, b)"),
        "the cpp mappings must win with the rust bindings also present:\n{cpp}"
    );

    let of_lang = |lang: &str| -> std::collections::BTreeSet<String> {
        kb.host_op_mappings()
            .iter()
            .filter(|m| m.lang == lang)
            .map(|m| m.member_qn.clone())
            .collect()
    };
    let rust = of_lang("rust");
    let cpp = of_lang("cpp");
    assert!(
        !rust.is_empty() && !cpp.is_empty(),
        "both binding sets must be loaded"
    );

    // Carriers with a cpp binding block at all — a carrier with none (`BigInt`) is a
    // known gap, not a drift, and its operations refuse loudly at codegen.
    let cpp_carriers: std::collections::BTreeSet<String> = cpp
        .iter()
        .filter_map(|qn| qn.rsplit_once('.').map(|(c, _)| c.to_string()))
        .collect();

    // A DELIBERATE ABSENCE inside a carrier that DOES have a block — the one shape the
    // carrier-level filter above cannot express, and it needs a name rather than a
    // silent pass. `string.anthill` in this directory argues both at length: full
    // Unicode case mapping (rust's locale-independent `to_uppercase`, with multi-scalar
    // expansions such as `ß` -> `SS`) has no C++17 standard-library realization, and an
    // ASCII-only `std::toupper` would be exactly the silent non-ASCII divergence WI-884
    // refused. They stay a LOUD codegen refusal naming themselves.
    //
    // WI-880 is what made this list necessary: `toUpper`/`toLower` were registered by
    // hardcoded qualified name in `eval/builtins.rs` until then, so the rust side had no
    // `operation_map` entry and this check never saw them. The migration did not create
    // the divergence — it made an existing one visible, which is what the check is for.
    //
    // EACH ENTRY IS VERIFIED TO EXIST below, so the list cannot rot into naming an
    // operation no host implements — which would silence a real drift.
    const DELIBERATELY_UNREALIZED_IN_CPP: &[&str] = &[
        "anthill.prelude.String.toUpper",
        "anthill.prelude.String.toLower",
    ];
    for qn in DELIBERATELY_UNREALIZED_IN_CPP {
        assert!(
            rust.contains(*qn),
            "{qn} is exempted from the cpp parity check but has no RUST mapping either \
             — the exemption names nothing and would hide a real drift"
        );
        assert!(
            !cpp.contains(*qn),
            "{qn} IS realized in cpp now — drop it from \
             DELIBERATELY_UNREALIZED_IN_CPP so the check covers it"
        );
    }

    let missing: Vec<&String> = rust
        .iter()
        .filter(|qn| {
            qn.rsplit_once('.')
                .is_some_and(|(carrier, _)| cpp_carriers.contains(carrier))
        })
        .filter(|qn| !cpp.contains(*qn))
        .filter(|qn| !DELIBERATELY_UNREALIZED_IN_CPP.contains(&qn.as_str()))
        .collect();
    assert!(
        missing.is_empty(),
        "these operations have a rust host implementation and no C++ one, on carriers \
         that DO have a cpp binding block — add each to \
         rustland/anthill-cpp-gen/anthill/, or the two hosts have parted company \
         again: {missing:?}"
    );
}

/// THE OTHER HALF OF THE SPLIT. `operation_map` says how an operation is spelled;
/// `cpp_std.anthill`'s `IncludeMapping` probes say which header a spelling needs. That
/// seam is right — one is per-carrier and one-to-one, the other carrier-independent and
/// many-to-one (23 spellings share `<cmath>`) — but nothing reconciled the two, and the
/// consequence is stated in `cpp_std.anthill` itself: "A mapping whose spelling is not
/// probed there emits a header that does not compile."
///
/// Reconciled here rather than by the end-to-end compile test, which `return`s silently
/// when no C++ compiler is installed — a guard that can be absent is not a guard.
///
/// Matching is by SUBSTRING because that is what `Includes::scan` does, so this test
/// agrees with the mechanism rather than with an idealization of it: `std::log` covers
/// `std::log10` and `std::log2`, and `std::isgreater` covers `std::isgreaterequal`. The
/// same reconciliation covers WI-890's `anthill::runtime::str_*` helpers, whose header
/// rides the single `anthill::runtime::` prefix probe — so deleting that fact fails HERE,
/// not only in the skippable compile test.
#[test]
fn every_host_spelling_a_cpp_mapping_emits_has_an_include_probe() {
    let mut kb = load_kb_with("\nnamespace test.wi886_probes\n  sort S\n  end\nend\n");

    let probes = include_mapping_host_types(&mut kb);
    assert!(
        !probes.is_empty(),
        "the cpp IncludeMapping table must be loaded"
    );

    let mut unprobed: Vec<String> = Vec::new();
    for m in kb.host_op_mappings().iter().filter(|m| m.lang == "cpp") {
        for spelling in probed_spellings(&m.host_fn) {
            if !probes.iter().any(|p| spelling.contains(p.as_str())) {
                unprobed.push(format!("{} -> {spelling}", m.member_qn));
            }
        }
    }
    unprobed.sort();
    unprobed.dedup();
    assert!(
        unprobed.is_empty(),
        "these `std::` / `anthill::runtime::` spellings appear in a cpp operation_map and \
         no `IncludeMapping` probe in stdlib/anthill/realization/cpp_std.anthill matches \
         them, so a header using them is emitted without its `#include`: {unprobed:?}"
    );
}

/// Every `host_type` of a cpp `IncludeMapping` fact, read the same way `Includes`
/// reads them — through the KB, so the test cannot drift from the file.
fn include_mapping_host_types(kb: &mut anthill_core::kb::KnowledgeBase) -> Vec<String> {
    let sym = kb
        .try_resolve_symbol("anthill.realization.IncludeMapping")
        .expect("the realization vocabulary is loaded");
    let lang = kb.intern("lang");
    let host_type = kb.intern("host_type");
    let string_arg = |rid, key| {
        kb.fact_head_named_args(rid).and_then(|named| {
            named
                .iter()
                .find(|(k, _)| *k == key)
                .and_then(|(_, v)| match kb.get_term(*v) {
                    anthill_core::kb::term::Term::Const(
                        anthill_core::kb::term::Literal::String(s),
                    ) => Some(s.clone()),
                    _ => None,
                })
        })
    };
    kb.rules_by_functor_iter(sym)
        .filter(|rid| kb.is_fact(*rid))
        .filter(|rid| string_arg(*rid, lang).as_deref() == Some("cpp"))
        .filter_map(|rid| string_arg(rid, host_type))
        .collect()
}

/// The header-bearing identifiers a C++ expression template names — what
/// `Includes::scan` will be looking for in the emitted text. Both prefixes a cpp
/// `operation_map` uses are scanned: `std::` (whose header is a `<…>` probe) and
/// `anthill::runtime::` (WI-890's `str_*` helpers, whose header is the runtime-header
/// probe), so the reconciliation below covers the runtime helpers as well as the std
/// spellings — the runtime family would otherwise be pinned only by the SKIPPABLE
/// compile test.
fn probed_spellings(template: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = template.as_bytes();
    for prefix in ["std::", "anthill::runtime::"] {
        let mut i = 0;
        while let Some(off) = template[i..].find(prefix) {
            let start = i + off;
            let mut end = start + prefix.len();
            while end < bytes.len()
                && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_' || bytes[end] == b':')
            {
                end += 1;
            }
            // Trim a trailing `::` so `std::numeric_limits<int64_t>::min` contributes the
            // spelling `std::numeric_limits`, which is what the probe table carries.
            let spelling = template[start..end].trim_end_matches(':');
            out.push(spelling.split('<').next().unwrap_or(spelling).to_string());
            i = end;
        }
    }
    out
}

/// `BINDING_SOURCES` (embedded, what a shipped binary loads) against the directory
/// (what this crate's tests walk). Two readers of one file set; the anthill-stl
/// `stdlib_drift_test` guards the same seam for the rust bindings.
#[test]
fn binding_sources_match_on_disk() {
    // Keyed on the path RELATIVE TO the binding root, not the bare file stem: the
    // directory is flat today, and a bare stem would let `anthill/sub/float.anthill`
    // compare equal to `anthill/float.anthill` on the day it is not.
    let root = cpp_bindings_dir().canonicalize().expect("binding dir");
    let on_disk: std::collections::BTreeSet<String> = collect_anthill_files(&root)
        .iter()
        .map(|p| {
            p.strip_prefix(&root)
                .expect("collected under the binding root")
                .with_extension("")
                .to_string_lossy()
                .replace('\\', "/")
        })
        .collect();
    let embedded: std::collections::BTreeSet<String> = anthill_cpp_gen::BINDING_SOURCES
        .iter()
        .map(|(label, _)| {
            label
                .strip_prefix("rustland/anthill-cpp-gen/")
                .unwrap_or(label)
                .to_string()
        })
        .collect();
    assert_eq!(
        on_disk, embedded,
        "anthill_cpp_gen::BINDING_SOURCES drifted from anthill-cpp-gen/anthill/ — a \
         binding reachable from only one of the two is loaded by only one of the CLI \
         and the tests"
    );
}

// ── End to end ───────────────────────────────────────────────────────

/// Compile `driver` at C++17 `-Wall -Wextra -Werror` and run it, panicking with the
/// `header` text on a compile failure or a nonzero exit (a wrong computed answer). The
/// caller writes the header(s) `driver` includes into `dir` first — the generated
/// namespace header always, and `anthill_runtime.hpp` when the ops lower to runtime
/// helpers — then removes `dir` on success. Shared by the two end-to-end tests, whose
/// only differences are the driver body and which headers they drop in.
fn compile_and_run(dir: &std::path::Path, cxx: &str, header: &str, driver: &str) {
    let driver_path = dir.join("driver.cpp");
    std::fs::write(&driver_path, driver).expect("write driver");
    let bin_path = dir.join("driver");
    let build = Command::new(cxx)
        .args(["-std=c++17", "-Wall", "-Wextra", "-Werror"])
        .arg(&driver_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke compiler");
    assert!(
        build.status.success(),
        "C++ compile failed (compiler: {cxx})\n\
         ── header ───────────────\n{header}\n\
         ── stderr ───────────────\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run driver");
    assert!(
        run.status.success(),
        "generated C++ compiled but computed the wrong answers:\n{}\n── header ──\n{header}",
        String::from_utf8_lossy(&run.stdout)
    );
}

/// THE ACCEPTANCE's third clause: a program using `Float.isNaN` and `Float.max`
/// generates C++ that COMPILES — and, since compiling proves only that the names
/// resolve, that computes the right answers.
#[test]
fn a_header_using_the_mapped_operations_compiles_and_runs() {
    let source = r#"
        namespace test.wi886_e2e
          import anthill.prelude.{Float, Int64, Bool}
          sort Calc
            operation nan1(a: Float) -> Bool = Float.isNaN(a)
            operation peak(a: Float, b: Float) -> Float = Float.max(a, b)
            operation cmp(a: Int64, b: Int64) -> Int64 = Int64.compare(a, b)
            operation sgn(a: Int64) -> Int64 = Int64.sign(a)
          end
        end
    "#;
    let mut kb = load_kb_with(source);
    let header = emit_namespace_header(&mut kb, "test.wi886_e2e").expect("emit header");

    let Some(cxx) = find_cxx() else {
        eprintln!("no C++ compiler available — skipping compile check");
        return;
    };
    let dir = scratch_dir("wi886_e2e");
    let header_path = dir.join("wi886_e2e.hpp");
    std::fs::write(&header_path, &header).expect("write header");

    let driver = format!(
        r#"#include "{}"
#include <cstdio>
int main() {{
    using C = test::wi886_e2e::Calc;
    int bad = 0;
    if (!C::nan1(0.0 / 0.0))            {{ printf("nan1(nan)\n");      bad = 1; }}
    if (C::nan1(1.0))                   {{ printf("nan1(1.0)\n");      bad = 1; }}
    if (C::peak(1.5, 2.25) != 2.25)     {{ printf("peak\n");           bad = 1; }}
    if (!C::nan1(C::peak(0.0 / 0.0, 0.0 / 0.0))) {{ printf("peak nan\n"); bad = 1; }}
    if (C::peak(0.0 / 0.0, 1.5) != 1.5) {{ printf("peak absorbs nan\n"); bad = 1; }}
    if (C::cmp(2, 9) != -1)             {{ printf("cmp lt\n");         bad = 1; }}
    if (C::cmp(9, 2) != 1)              {{ printf("cmp gt\n");         bad = 1; }}
    if (C::cmp(2, 2) != 0)              {{ printf("cmp eq\n");         bad = 1; }}
    if (C::sgn(-7) != -1)               {{ printf("sgn\n");            bad = 1; }}
    return bad;
}}
"#,
        header_path.display()
    );
    compile_and_run(&dir, cxx, &header, &driver);
    let _ = std::fs::remove_dir_all(&dir);
}

/// THE WI-890 ACCEPTANCE: `String`'s operations lower to C++ that COMPILES and computes
/// THE SAME ANSWERS AS THE RUST HOST on a non-ASCII input — driven by the WI-884 round
/// trip `substring(s, indexOf(s, sub), indexOf(s, sub) + length(sub)) = sub`, which pins
/// the scalar (not byte) index unit that a naive `std::string::find`/`substr` mapping
/// would get wrong on a multi-byte prefix. The rest of the surface rides along: the
/// build-and-run is the only place the scalar-indexed helpers, the `split` vector, and
/// the Ord comparators are exercised end to end.
///
/// `String.toUpper`/`toLower` are DELIBERATELY not exercised — they stay a loud codegen
/// refusal (no C++17 Unicode case mapping), covered by
/// `an_operation_with_no_body_and_no_cpp_realization_is_a_codegen_error`.
#[test]
fn string_operations_compile_and_run_on_non_ascii() {
    let source = r#"
        namespace test.wi890_string
          import anthill.prelude.{String, Int64, Bool, List}
          import anthill.prelude.Numeric.{add}
          sort S
            operation rt(s: String, sub: String) -> String =
              let i = String.indexOf(s, sub)
              String.substring(s, i, add(i, String.length(sub)))
            operation len(s: String) -> Int64 = String.length(s)
            operation cat(a: String, b: String) -> String = String.concat(a, b)
            operation has(s: String, sub: String) -> Bool = String.contains(s, sub)
            operation pre(s: String, p: String) -> Bool = String.startsWith(s, p)
            operation suf(s: String, p: String) -> Bool = String.endsWith(s, p)
            operation rep(s: String, o: String, n: String) -> String = String.replace(s, o, n)
            operation strip(s: String) -> String = String.trim(s)
            operation parts(s: String, sep: String) -> List[T = String] = String.split(s, sep)
            operation rpt(s: String, n: Int64) -> String = String.repeat(s, n)
            operation cmp(a: String, b: String) -> Int64 = String.compare(a, b)
            operation larger(a: String, b: String) -> String = String.max(a, b)
            operation smaller(a: String, b: String) -> String = String.min(a, b)
            operation empt(s: String) -> Bool = String.isEmpty(s)
          end
        end
    "#;
    let mut kb = load_kb_with(source);
    let header = emit_namespace_header(&mut kb, "test.wi890_string").expect("emit header");

    let Some(cxx) = find_cxx() else {
        eprintln!("no C++ compiler available — skipping compile check");
        return;
    };
    let dir = scratch_dir("wi890_string");
    std::fs::write(dir.join("anthill_runtime.hpp"), emit_runtime_header())
        .expect("write runtime header");
    let header_path = dir.join("wi890_string.hpp");
    std::fs::write(&header_path, &header).expect("write header");

    // `s` = "héllo wörld": é and ö are each two UTF-8 bytes, so a byte-indexed mapping
    // would answer wrong for every operation that counts or addresses positions.
    let driver = format!(
        r#"#include "{}"
#include <cstdio>
#include <string>
int main() {{
    using S = test::wi890_string::S;
    const std::string s = "h\xC3\xA9llo w\xC3\xB6rld";  // héllo wörld, 11 scalars
    int bad = 0;
    auto eq = [&](const std::string& got, const std::string& exp, const char* w) {{
        if (got != exp) {{ printf("%s: [%s] != [%s]\n", w, got.c_str(), exp.c_str()); bad = 1; }}
    }};
    auto true_ = [&](bool c, const char* w) {{ if (!c) {{ printf("%s\n", w); bad = 1; }} }};

    // WI-884 round trip on a non-ASCII subject and non-ASCII / boundary-spanning needles.
    eq(S::rt(s, "w\xC3\xB6r"), "w\xC3\xB6r", "round trip wör");
    eq(S::rt(s, "h\xC3\xA9"),  "h\xC3\xA9",  "round trip hé (leading multibyte)");
    eq(S::rt(s, "d"),          "d",          "round trip d (tail)");

    // length / substring / indexOf are the scalar unit, not bytes.
    true_(S::len(s) == 11, "len scalars");
    eq(S::rt(s, "\xC3\xB6r"), "\xC3\xB6r", "round trip ör");

    // The rest of the surface.
    eq(S::cat("a\xC3\xA9", "b"), "a\xC3\xA9""b", "concat");
    true_(S::has(s, "w\xC3\xB6r"), "contains present");
    true_(!S::has(s, "zzz"),       "contains absent");
    true_(S::has(s, ""),           "contains empty");
    true_(S::pre(s, "h\xC3\xA9"),  "startsWith");
    true_(!S::pre(s, "\xC3\xA9l"), "startsWith no");
    true_(S::suf(s, "rld"),        "endsWith");
    true_(!S::suf(s, "x"),         "endsWith no");
    eq(S::rep("banana", "a", "o"), "bonono", "replace all");
    eq(S::rep("abc", "", "-"),     "-a-b-c-", "replace empty old");
    eq(S::strip("  h\xC3\xA9  "),  "h\xC3\xA9", "trim ascii ws");
    eq(S::strip("\xC2\xA0hi\xC2\xA0"), "hi", "trim NBSP");
    {{
        auto v = S::parts("a,b,c", ",");
        true_(v.size() == 3 && v[0] == "a" && v[2] == "c", "split");
        auto e = S::parts(",a,", ",");
        true_(e.size() == 3 && e[0] == "" && e[1] == "a" && e[2] == "", "split empties");
    }}
    eq(S::rpt("a\xC3\xA9", 3), "a\xC3\xA9""a\xC3\xA9""a\xC3\xA9", "repeat");
    eq(S::rpt("x", 0), "", "repeat zero");
    true_(S::cmp("a", "b") == -1 && S::cmp("b", "a") == 1 && S::cmp("a", "a") == 0, "compare");
    eq(S::larger("a", "b"), "b", "max");
    eq(S::smaller("a", "b"), "a", "min");
    true_(S::empt("") && !S::empt("x"), "isEmpty");
    return bad;
}}
"#,
        header_path.display()
    );
    compile_and_run(&dir, cxx, &header, &driver);
    let _ = std::fs::remove_dir_all(&dir);
}
