//! WI-849 — the operation type-param table holds VARIABLES, and its type says so.
//!
//! `OpInfoRecord` / `OpSignature` / `OperationInfoFull`'s `type_params` used to be
//! `Vec<(Symbol, TermId)>` where every entry was, by construction, the `TermId` of a
//! `Term::Var(Global)`: the loader mints one `fresh_var` per declared parameter
//! (`kb/load.rs` `load_operation`) and `build_list`s them into a ground cons-list. The
//! term spelling bought nothing and cost a destructure at every reader — three of which
//! SILENTLY DROPPED whatever failed to match (`extract_type_params`' `filter_map`,
//! `rigidify_op_type_params`, `op_tp_pinning_params`).
//!
//! This file pins what the type change has to preserve, plus the one thing it newly
//! guarantees.

use crate::common::{load_kb_with, try_load_kb_with};

/// The invariant the new `Vec<(Symbol, Var)>` encodes: every declared op type parameter
/// arrives as a `Var::Global` named after the parameter, in DECLARATION order. Before
/// WI-849 a reader had to `kb.get_term(tid)` and hope; a param that failed that test was
/// dropped with no diagnostic anywhere.
#[test]
fn declared_type_params_decode_as_named_global_vars() {
    let kb = load_kb_with(
        r#"
namespace test.wi849.decode
  import anthill.prelude.{Int64}
  sort Driver
    operation pair[A, B](a: A, b: B) -> Int64 = 0
  end
end
"#,
    );
    let op = kb
        .try_resolve_symbol("test.wi849.decode.Driver.pair")
        .expect("the operation must be defined");
    let rec = anthill_core::kb::op_info::lookup_operation_info(&kb, op)
        .expect("a declared operation has an OperationInfo record");

    let names: Vec<String> = rec
        .type_params
        .iter()
        .map(|(n, _)| kb.local_name_of(*n).to_string())
        .collect();
    assert_eq!(
        names,
        vec!["A".to_string(), "B".to_string()],
        "declaration order, by name"
    );

    // Every entry is a flex variable — the property `rigidify_op_type_params` (WI-392)
    // and `seed_op_type_args` both rely on, and which the TermId spelling only implied.
    for (name, var) in rec.type_params.iter() {
        assert!(
            var.is_global(),
            "type param '{}' must be a flex Global var, got {var:?}",
            kb.local_name_of(*name),
        );
    }

    // The two params are DISTINCT variables — the WI-343 "distinct type params get
    // distinct vars" property, now readable without decoding a term.
    assert_ne!(
        format!("{:?}", rec.type_params[0].1),
        format!("{:?}", rec.type_params[1].1),
        "distinct declared params must not share one variable",
    );
}

/// A monomorphic operation has an EMPTY table — the case `seed_op_type_args` used to
/// short-circuit on (WI-839 deleted that guard) and the case
/// `first_unconstrained_type_param` returns early for.
#[test]
fn a_monomorphic_operation_has_no_type_params() {
    let kb = load_kb_with(
        r#"
namespace test.wi849.mono
  import anthill.prelude.{Int64}
  sort Driver
    operation plain(n: Int64) -> Int64 = n
  end
end
"#,
    );
    let op = kb
        .try_resolve_symbol("test.wi849.mono.Driver.plain")
        .expect("the operation must be defined");
    let rec = anthill_core::kb::op_info::lookup_operation_info(&kb, op)
        .expect("a declared operation has an OperationInfo record");
    assert!(rec.type_params.is_empty(), "got {:?}", rec.type_params);
}

/// A hand-written `OperationInfo` is refused at load as the loader's record
/// (WI-20261221-0H36M, user 2026-12-25; kernel-language §5.1), so the three shapes this file
/// wrote by hand — a `type_params` entry that is not a variable, a `type_params` field that is
/// not a list, and a record with only its declared fields — are refused for that, and the WI-849
/// report does not fire: the record is never stored, so nothing decodes it.
///
/// The report stands (`typing/sorts.rs`): the loader writes every entry as a variable, so it is
/// reached by a record a host asserts itself, which no row here builds. These rows replace three
/// that drove it from source — two asserting the report, and the control that a hand-written
/// record with only its declared fields loaded. Their premise, that a hand-written fact naming a
/// real operation is shadowed by the loader's, did not hold: `build_op_signatures` keeps the
/// FIRST fact per name, and one written before the declaration was read first (MEASURED
/// 2026-12-25: `fact OperationInfo(name: chk, return_type: String)` made `operation chk() ->
/// Int64 = "not a number"` load). `wi_0h36m_loader_record_written_by_a_program_test` has those.
///
/// FAILS WHEN BACKED OUT (`refuse_if_head_is_a_loader_record` without the record): the first two
/// programs are refused by the WI-849 report instead, and the third loads.
#[test]
fn a_hand_written_operation_info_is_refused_as_the_loaders_record() {
    for (case, type_params) in [
        (
            "entry",
            "\n                     type_params: cons(head: 42, tail: nil()),",
        ),
        ("notalist", "\n                     type_params: 42,"),
        ("declared_only", ""),
    ] {
        let errs = try_load_kb_with(&format!(
            r#"
namespace test.wi849.{case}
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{OperationInfo}}
  import anthill.prelude.List.{{cons, nil}}
  sort Driver
    operation victim(n: Int64) -> Int64 = n
  end
  fact OperationInfo(name: Driver, params: nil(), return_type: Int64,
                     effects: nil(), requires: nil(), ensures: nil(),{type_params}
                     meta: anthill.reflect.quoted(term: meta()))
end
"#
        ))
        .err()
        .unwrap_or_else(|| panic!("{case}: a hand-written `OperationInfo` must be refused"));
        assert!(
            errs.iter()
                .any(|e| e
                    .contains("a fact whose head is `anthill.reflect.OperationInfo` is refused")),
            "{case}: refused as the loader's record: {errs:?}"
        );
        assert!(
            !errs
                .iter()
                .any(|e| e.contains("type parameter that is not a variable")),
            "{case}: the record is never stored, so the WI-849 report does not fire: {errs:?}"
        );
    }
}
