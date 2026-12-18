//! WI-886 — a `language cpp` `operation_map` entry is a real implementation of an
//! operation, and it is NOT one this interpreter can run.
//!
//! WI-876 built ONE index over the `operation_map` facts and asked it two questions:
//! the LOAD CHECK's ("does an implementation exist anywhere?", `op_is_executable`) and
//! EVAL's ("can I call it?", `op_is_interpretable`, which decides whether a carrier's
//! own member SHADOWS the spec's default body). The two agreed while every binding
//! block in the tree said `language rust`. WI-886 adds `provides Float language cpp` /
//! `provides Int64 language cpp` blocks for the C++ backend, and there the merged index
//! answers "yes, the interpreter has this" for an operation whose implementation is
//! C++ source — `register_operation_mappings` registers `lang == "rust"` and skips the
//! rest, so nothing is in eval's builtin map for it.
//!
//! `set_host_op_mappings`' own doc already stated the invariant this would break:
//! "this predicate promises the INTERPRETER has an implementation, and the
//! interpreter's builtin map is a RAW `Symbol` lookup. Answering `true` for a spelling
//! that map does not hold would select a carrier override the evaluator then cannot
//! find, skipping a spec default that would have worked." The language is the second
//! axis of the same argument, and this file drives it.
//!
//! Reference: `kb/mod.rs` (`is_host_mapped_op` / `is_interpreter_mapped_op`),
//! `kb/typing.rs` (`op_is_executable` / `op_is_interpretable`),
//! `eval/builtins.rs` (`register_operation_mappings`).

use anthill_core::eval::Value;

/// A carrier that provides `Ord` through a hand-written `compare`, and whose own
/// `max` is realized ONLY in C++. The spec's default `max` (derived from `gte`, and
/// therefore from `compare`) is the one that must run here.
///
/// `language cpp` is not decoration: with the merged index,
/// `op_is_interpretable(Box.max)` answers true off the cpp mapping,
/// `carrier_override_op` selects `Box.max` as the carrier's own implementation, and
/// eval looks it up in a builtin map that has nothing.
///
/// WHY IT LOADS CLEAN was worth stating exactly, because the obvious answer USED TO BE
/// wrong and is now right. Until WI-880 it was NOT that `op_is_executable`'s
/// language-agnostic leg counted the cpp mapping as backing:
/// `check_provider_operations` (`kb/typing.rs`) skipped a HOST-realized carrier
/// WHOLESALE, and it builds that set from `Implementation` facts with NO language
/// filter — so the `provides Box language cpp` block alone exempted `Box`'s provisions
/// from the backing check, for the rust build too, and this program was the first thing
/// in the tree shaped to notice.
///
/// WI-880 RETIRED THAT EXEMPTION and asks the question per operation, so the reason is
/// now the language-agnostic mapping leg after all — `Box.max` is realized in C++, the
/// program says so, and a LOAD check asks whether an implementation is declared rather
/// than whether this process can call it. The absence of a language filter is therefore
/// still deliberate and now load-bearing rather than incidental: narrow it to rust and
/// this fixture stops loading, while `the_two_predicates_split_by_language` below is
/// what keeps EVAL reading the rust-only index.
const CPP_ONLY_MEMBER: &str = r#"
namespace wi886.cpponly
  import anthill.prelude.{Int64, Bool, Ord, WeakOrd, PartialOrd, PartialEq, Eq}

  sort Box
    import anthill.prelude.{Int64, Bool, Ord, WeakOrd, PartialOrd, PartialEq, Eq}
    entity box(v: Int64)

    provides PartialEq[Box]
    provides Eq[Box]
    provides PartialOrd[T = Box, partialCompare = WeakOrd.partialCompareByCompare]
    provides Ord[Box]

    operation eq(a: Box, b: Box) -> Bool =
      match a
        case box(av) ->
          match b
            case box(bv) -> PartialEq.eq(av, bv)

    operation compare(a: Box, b: Box) -> Int64 =
      match a
        case box(av) ->
          match b
            case box(bv) -> WeakOrd.compare(av, bv)

    -- Declared and body-less: its implementation is the C++ one named below.
    operation max(a: Box, b: Box) -> Box @[host_implemented]
  end

  provides Box language cpp
    operation_map { max: "box_max($1, $2)" }
  end

  sort Driver
    import anthill.prelude.{Int64, Ord, WeakOrd}
    import wi886.cpponly.Box.{box}
    operation maxV(n: Int64) -> Int64 =
      match WeakOrd.max(box(2), box(9))
        case box(v) -> v
  end
end
"#;

/// The two predicates DISAGREE for a cpp-only mapping, which is the whole point: the
/// program has an implementation of `Box.max` and this process does not.
///
/// The RUST half is asserted on the same KB — `Int64.compare` is WI-876's first
/// mapping and is present in every stdlib load — because "filter by language" could
/// just as easily have been written the wrong way round, and every existing carrier
/// would then lose its host implementation at once. Same KB, because a second
/// `load_kb_with` is a second full stdlib parse-and-load for two symbol lookups.
#[test]
fn the_two_predicates_split_by_language() {
    let kb = crate::common::load_kb_with(CPP_ONLY_MEMBER);
    let sym = |qn: &str| {
        kb.try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("{qn} resolves"))
    };

    let max = sym("wi886.cpponly.Box.max");
    assert!(
        kb.is_host_mapped_op(max),
        "a `language cpp` operation_map entry IS an implementation of the operation"
    );
    assert!(
        !kb.is_interpreter_mapped_op(max),
        "...and NOT one the rust interpreter registered — \
         `register_operation_mappings` keeps only `INTERPRETER_LANG`"
    );

    let compare = sym("anthill.prelude.Int64.compare");
    assert!(
        kb.is_host_mapped_op(compare),
        "a rust mapping is a host mapping"
    );
    assert!(
        kb.is_interpreter_mapped_op(compare),
        "...and is what the interpreter registers"
    );
}

/// …AND THE SPLIT MUST NOT REACH A CLOSED-WORLD VERDICT (WI-861, found by /code-review).
///
/// `declared_op_with_no_definition` asks "is there ANY definition", and the resolver turns
/// its answer into `PredicateProof::Undefined` (goal undecided) rather than a refutation.
/// It used to compose `is_builtin || op_is_interpretable`, and `op_is_interpretable` is
/// the RUST-ONLY reader above — so `Box.max` answered "declared and nowhere defined" here
/// while the identical program built for cpp has an implementation. One goal, two answers,
/// decided by which backend loaded it, which is exactly what `op_is_executable`'s own doc
/// forbids and what `PredicateProof::Undefined`'s doc ("no runnable body and no host
/// mapping") already legislated.
///
/// Asserted on the PREDICATE and not through a resolver goal, and the bound is worth
/// stating: `prove_rule_predicate` is `pub(crate)` and reaches this only on the refutation
/// edge of a search over an OPERATION symbol, which this fixture has no rule to make. What
/// is driven is the predicate this file's own subject decides; the one caller is named
/// above so a future widening has somewhere to look. Backed out (restore
/// `op_is_interpretable`), this fails and nothing else does.
#[test]
fn the_language_split_does_not_reach_the_closed_world_verdict() {
    let kb = crate::common::load_kb_with(CPP_ONLY_MEMBER);
    let max = kb
        .try_resolve_symbol("wi886.cpponly.Box.max")
        .expect("Box.max resolves");
    assert!(
        !anthill_core::kb::op_info::declared_op_with_no_definition(&kb, max),
        "a cpp `operation_map` entry IS a definition — the closed-world question must \
         not change answer with the host backend, even though THIS runtime cannot run it \
         (which is `op_is_interpretable`'s question, asserted above)"
    );
    // THE CONTROL: an operation declared with no body and NO mapping in any language is
    // still "declared and nowhere defined", so the predicate has not simply gone false.
    let src = r#"
namespace wi886.undefined
  import anthill.prelude.Int64
  sort Holder
    operation lonely(x: Int64) -> Int64
  end
end
"#;
    let kb2 = crate::common::load_kb_with(src);
    let lonely = kb2
        .try_resolve_symbol("wi886.undefined.Holder.lonely")
        .expect("Holder.lonely resolves");
    assert!(
        anthill_core::kb::op_info::declared_op_with_no_definition(&kb2, lonely),
        "no clauses, no builtin, no mapping in ANY language, and declared: the predicate \
         must still say so"
    );
}

/// The behavioural consequence, which is what makes the split worth having: eval falls
/// through to `Ord`'s DEFAULT `max` instead of selecting a member it cannot call.
/// Before the split this died `OperationBodyMissing { wi886.cpponly.Box.max }` on a
/// program that loads clean — the exact shape WI-876 removed one axis over.
#[test]
fn eval_runs_the_spec_default_when_the_only_implementation_is_cpp() {
    let mut interp = crate::common::interp_for(CPP_ONLY_MEMBER);
    match interp.call("wi886.cpponly.Driver.maxV", &anthill_core::eval::HostValue::all(&[Value::Int(0)])).map(|h| h.value) {
        Ok(Value::Int(9)) => {}
        other => panic!(
            "WeakOrd.max must fall back to the spec default body and pick the \
             greater box; got {other:?}"
        ),
    }
}
