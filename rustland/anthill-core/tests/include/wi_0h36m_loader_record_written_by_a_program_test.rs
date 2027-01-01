//! WI-20261221-0H36M, second part, last two sites — a program's own clause stored as a fact of
//! `anthill.reflect.OperationInfo` or `ProvisionMemberInfo`, the loader's records of an
//! operation's declaration and of its membership of a provision's `where` block, is refused at
//! load (`LoadError::ClauseOfLoaderRecord`, kernel-language §5.1), as `SortProvidesInfo`'s,
//! `SortRequiresInfo`'s and `SortGoalInfo`'s are (user, 2026-12-25, "yes"). Until entity
//! conditions say the form a record must have (proposal 072, WI-20261225-273QN), a program
//! writes none of them.
//!
//! MEASURED before (2026-12-25, the debug CLI): the typer reads the FIRST `OperationInfo` fact of
//! an operation (`op_info::build_op_signatures`), and a program's written before the declaration
//! is that one. Beside `fact OperationInfo(name: chk, return_type: String)`, `operation chk() ->
//! Int64 = "not a number"` loaded and `go() -> String = chk()` answered `"not a number"`; a fact
//! naming only `chk` left `chk`'s `requires totally_bogus(1)` unchecked. `fact
//! ProvisionMemberInfo(operation: 42, provided: 7)` stopped a debug build in
//! `provision_member_of` (`kb/typing/requires.rs`), and a release build skipped the row, as it
//! skipped one written by position. Both readers' leftover cases are panics in every build now:
//! only the loader writes the records.
//!
//! BACK-OUT (MEASURED 2026-12-25, `load.rs` restored by hash): `load.rs` as at 9cdc8064f, the
//! five refusal rows fail — the two `OperationInfo` programs load clean, the `ProvisionMemberInfo`
//! one stops at the debug assertion, its positional spelling loads, the `:- true` rule loads. The
//! three CONTROLS pass either way by design: the loader's own records are read (a `where`-block
//! member answers, and a member of another provision's block is refused for the provision that
//! lacks it; a bogus `requires` name is refused), a program still READS the records, and a
//! guarded rule of one — which the typer reads none of — is left alone.
//!
//! The run-time door is held to the same list (`KnowledgeBase::check_fact_mutation_target`,
//! `load::loader_record_written_with`): a row a program asserts while it runs, through `KB.assert`,
//! was the second way to write a record (/code-review, 2026-12-25).

use crate::common::{assert_refused_naming, interp_for, query_unary, try_load_kb_with};
use anthill_core::eval::{HostValue, Value};
use anthill_core::persistence::print::TermPrinter;

fn refusals_of(source: &str) -> Vec<String> {
    try_load_kb_with(source)
        .err()
        .unwrap_or_else(|| panic!("the load must be refused:\n{source}"))
}

fn go_of(source: &str) -> Value {
    let mut interp = interp_for(source);
    let ns = source
        .lines()
        .find_map(|l| l.trim().strip_prefix("namespace "))
        .expect("a namespace")
        .to_string();
    interp
        .call(&format!("{ns}.go"), &HostValue::all(&[]))
        .map(|h| h.value)
        .unwrap_or_else(|e| panic!("`go` runs: {e:?}"))
}

/// The refusal of `record` as a loader record, and nothing that says the record was read.
fn assert_record_refused(errs: &[String], record: &str, kind: &str) {
    assert_refused_naming(
        errs,
        &[&format!(
            "a {kind} whose head is `anthill.reflect.{record}` is refused"
        )],
        &format!("a program's `{record}`"),
    );
}

/// An `OperationInfo` fact written before the operation's declaration is refused, and the
/// declaration is the signature the typer reads: `chk`'s body is held to `-> Int64`.
#[test]
fn an_operation_record_before_the_declaration_is_refused_and_the_declaration_holds() {
    let errs = refusals_of(
        r#"
namespace hand.forged
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{OperationInfo}
  fact OperationInfo(name: chk, return_type: String)
  operation chk() -> Int64 = "not a number"
  operation go() -> String = chk()
end
"#,
    );
    assert_record_refused(&errs, "OperationInfo", "fact");
    assert_refused_naming(
        &errs,
        &[
            "an `operation` declaration",
            "type mismatch in chk.return (op-return): expected Int64, got String",
        ],
        "the declared result is the one checked",
    );
}

/// One naming only the operation, before it: refused, and the operation's own `requires` is
/// name-checked as its declaration wrote it.
#[test]
fn an_operation_record_before_the_declaration_leaves_its_contract_checked() {
    let errs = refusals_of(
        r#"
namespace hand.contract
  import anthill.prelude.{Int64}
  import anthill.reflect.{OperationInfo}
  fact OperationInfo(name: chk)
  operation chk() -> Int64 requires totally_bogus(1) = 1
end
"#,
    );
    assert_record_refused(&errs, "OperationInfo", "fact");
    assert_refused_naming(
        &errs,
        &["the `requires` clause of operation `hand.contract.chk` names `totally_bogus`"],
        "the contract is the declaration's",
    );
}

/// A program whose provision the typer checks — which reads every `ProvisionMemberInfo` row
/// (`coherence.rs`, proposal 066 §7.3) — and `record`, a row of its own.
fn member_program(record: &str) -> String {
    format!(
        r#"
namespace hand.member
  import anthill.prelude.{{Int64}}
  import anthill.reflect.{{ProvisionMemberInfo}}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Leaf
    entity leaf
    provides Desc[T = Self]
    operation describe(x: Leaf) -> Int64 = 7
  end
  operation go() -> Int64 = Desc.describe(Leaf.leaf)
  {record}
end
"#
    )
}

/// A `ProvisionMemberInfo` row its reader cannot read — refused once, naming the record, where it
/// stopped a debug build.
#[test]
fn a_provision_member_record_is_refused() {
    let errs = refusals_of(&member_program(
        "fact ProvisionMemberInfo(operation: 42, provided: 7)",
    ));
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert_record_refused(&errs, "ProvisionMemberInfo", "fact");
}

/// The same record written by position — skipped silently before, by the reader that asks by
/// name.
#[test]
fn a_provision_member_record_by_position_is_refused() {
    let errs = refusals_of(&member_program(
        "fact ProvisionMemberInfo(Leaf.describe, Desc)",
    ));
    assert_eq!(errs.len(), 1, "{errs:#?}");
    assert_record_refused(&errs, "ProvisionMemberInfo", "fact");
}

/// A rule the loader stores as a fact — `:- true` — is the fact.
#[test]
fn a_record_rule_with_no_body_is_refused() {
    let errs = refusals_of(
        r#"
namespace hand.ruletrue
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{OperationInfo}
  rule OperationInfo(name: chk, return_type: String) :- true
  operation chk() -> Int64 = "not a number"
  operation go() -> String = chk()
end
"#,
    );
    assert_record_refused(&errs, "OperationInfo", "rule");
    assert_refused_naming(
        &errs,
        &["type mismatch in chk.return (op-return): expected Int64, got String"],
        "the declared result is the one checked",
    );
}

/// THE CONTROL: the loader's own records are read. A `where`-block member answers; a provision
/// whose member is written in ANOTHER provision's block is refused for lacking it (proposal 066
/// §7, read off `ProvisionMemberInfo`); a bogus `requires` name is refused (read off
/// `OperationInfo`). Passes either way.
#[test]
fn the_loaders_own_records_are_read() {
    let block = r#"
namespace hand.block
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Other
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Leaf
    entity leaf
    provides Desc[T = Self] where
      operation describe(x: Leaf) -> Int64 = 7
    end
OTHER
  end
  operation go() -> Int64 = Desc.describe(Leaf.leaf)
end
"#;
    assert!(matches!(go_of(&block.replace("OTHER", "")), Value::Int(7)));
    let errs = refusals_of(&block.replace("OTHER", "    provides Other[T = Self]"));
    assert_refused_naming(
        &errs,
        &["`hand.block.Leaf.describe` is written in the `where` block of `provides hand.block.Desc[…]`"],
        "a member backs only its own provision",
    );
    let errs = refusals_of(
        r#"
namespace hand.bogus
  import anthill.prelude.{Int64}
  operation chk() -> Int64 requires totally_bogus(1) = 1
end
"#,
    );
    assert_refused_naming(
        &errs,
        &["names `totally_bogus`"],
        "the loader's `OperationInfo` is read",
    );
}

/// THE CONTROL: a program still READS the records — the refusal is of writing one.
#[test]
fn a_program_reads_the_operation_records() {
    let mut interp = interp_for(
        r#"
namespace hand.reads
  import anthill.prelude.{Int64}
  import anthill.reflect.{OperationInfo}
  operation chk() -> Int64 = 1
  rule declared(?n: anthill.reflect.Symbol) :- OperationInfo(name: ?n)
end
"#,
    );
    let kb = interp.kb_mut();
    let names: Vec<String> = query_unary(kb, "hand.reads.declared")
        .iter()
        .map(|(v, _)| TermPrinter::new(kb).print_value(v))
        .collect();
    assert!(
        names.iter().any(|n| n.ends_with("chk")),
        "`chk`'s record is read: {names:?}"
    );
}

/// THE CONTROL: a guarded rule of a record is left alone — the typer reads no rule, so `chk`'s
/// declared type holds and `go()` answers 1. Passes either way.
#[test]
fn a_guarded_record_rule_is_left_alone() {
    let v = go_of(
        r#"
namespace hand.guarded
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{OperationInfo}
  rule never(?x: Int64) :- ?x = 2
  rule OperationInfo(name: chk, return_type: String) :- never(1)
  operation chk() -> Int64 = 1
  operation go() -> Int64 = chk()
end
"#,
    );
    assert!(matches!(v, Value::Int(1)), "{v:?}");
}

/// The run-time door, `KB.assert`'s (`assert_checked_persistent`): a row of a loader record is a
/// fact a program writes while it runs, refused there as at load (/code-review, 2026-12-25: the
/// `ProvisionMemberInfo` row below was stored, and the typer's reader of it panics now).
/// `SortProvidesInfo`, refused at load since e51bdb83d, took this door too. THE CONTROL: a row of
/// the program's own entity is stored.
///
/// FAILS WHEN BACKED OUT (`check_fact_mutation_target` without the loader records): the three
/// record rows are stored.
#[test]
fn a_loader_record_asserted_while_the_program_runs_is_refused() {
    use anthill_core::kb::term::{Literal, Term};
    use smallvec::SmallVec;
    let mut kb = crate::common::load_kb_with(
        r#"
namespace hand.runtime
  import anthill.prelude.{Int64}
  entity Reading(value: Int64)
end
"#,
    );
    let int =
        |kb: &mut anthill_core::kb::KnowledgeBase, n: i64| kb.alloc(Term::Const(Literal::Int(n)));
    for (record, fields) in [
        (
            "anthill.reflect.ProvisionMemberInfo",
            ["operation", "provided"].as_slice(),
        ),
        ("anthill.reflect.OperationInfo", ["name"].as_slice()),
        (
            "anthill.reflect.SortProvidesInfo",
            ["sort_ref", "spec"].as_slice(),
        ),
    ] {
        let functor = kb.resolve_symbol(record);
        let named: SmallVec<_> = fields
            .iter()
            .enumerate()
            .map(|(i, f)| {
                let v = int(&mut kb, 42 + i as i64);
                (kb.intern(f), v)
            })
            .collect();
        let row = Value::term(kb.make_entity_term(functor, SmallVec::new(), named));
        let refused = kb
            .assert_checked_persistent(row, None)
            .err()
            .unwrap_or_else(|| panic!("a run-time `{record}` row must be refused"));
        let shown = format!("{refused:?}");
        assert!(
            shown.contains("fact mutation refused")
                && shown.contains(&format!("a fact whose head is `{record}` is refused")),
            "{record}: {shown}"
        );
    }
    let reading = kb.resolve_symbol("hand.runtime.Reading");
    let value = kb.intern("value");
    let seven = int(&mut kb, 7);
    let row = Value::term(kb.make_entity_term(
        reading,
        SmallVec::new(),
        SmallVec::from_slice(&[(value, seven)]),
    ));
    kb.assert_checked_persistent(row, None)
        .unwrap_or_else(|e| panic!("the program's own row is stored: {e:?}"));
}
