//! Explicit carrier types and dictionary obligations (8DXVK).
//! Back-out against ef6a3b09: shared carrier identity, automatic dictionary
//! dispatch, rigid selected caller and equation RHS execution fail. The
//! independent-member control passes either way. WI-582's representation
//! assertion also fails; all remaining 69 focused tests pass before the change.
use crate::common;

#[test]
fn shared_introducer_requires_one_carrier_type() {
    let mut kb = common::load_kb_with(
        r#"
namespace test.dxvkShared
 import anthill.prelude.{Int64, Bool}
 sort Marker
  sort T = ?
  operation tag(x: T) -> Int64
 end
 fact src(1, true, 42)
 fact src(1, 2, 43)
 fact src(true, false, 44)
 rule keep[A](?x: A, ?y: A, ?r) :- src(?x, ?y, ?r), Marker[A], anthill.reflect.SortDomain[A]
end
namespace anthill.prelude.Int64
 import test.dxvkShared.Marker
 provides Marker[T = Int64]
 operation tag(x: Int64) -> Int64 = 1
end
namespace anthill.prelude.Bool
 import test.dxvkShared.Marker
 provides Marker[T = Bool]
 operation tag(x: Bool) -> Int64 = 2
end
"#,
    );
    // Each query fixes `A` where it is read (073 §6.2): one carrier at both columns answers,
    // and `1, true` puts the shared `A` at `Int64`, where `true` is no value of it. The query is
    // typed as a rule body is (077 S3.5c item 6), and that one is refused where it is read, as
    // `rule r(?r) :- keep(1, true, ?r)` is at load. Before item 6 it answered nothing.
    assert_eq!(common::pattern_last_ints(&mut kb, "test.dxvkShared.keep(1, 2, ?r)"), [43]);
    assert_eq!(common::pattern_last_ints(&mut kb, "test.dxvkShared.keep(true, false, ?r)"), [44]);
    common::assert_refused_naming(
        &common::query_pattern_refusals(&mut kb, "test.dxvkShared.keep(1, true, ?r)"),
        &["keep._2 (rule-column): expected Int64, got Bool"],
        "different carriers cannot instantiate one shared A",
    );
}

/// A static operation is each provider's to supply (it has no body in the spec: a static
/// operation with a body is the spec's own, and no provider overrides it), and the call names
/// the requirement it reads, an unnamed guard not saying which instance a call naming none means.
/// The citation fixes `A` by its argument: the guarded `A` is rigid in `keep`'s body since 077
/// S3.4 (kernel-language §5.3), and the row's `src(?x)` there, which chose `Red`, is refused.
#[test]
fn a_named_requirement_threads_its_dictionary_to_a_static_call() {
    let mut kb = common::load_kb_with(
        r#"
namespace test.dxvkAutomatic
 import anthill.prelude.{Int64}
 sort Tagger
  sort C = ?
  sort Out = ?
  operation tag(x: C) -> Out
  operation code() -> Int64
 end
 sort Red
  entity red
  provides Tagger[C = Red, Out = Int64]
  operation tag(x: Red) -> Int64 = 7
  operation code() -> Int64 = 7
 end
 rule keep[A](?x: A, ?r: Int64) :- require t: Tagger[C = A, Out = Int64], t.code(?r)
 rule answer(?r: Int64) :- keep(red(), ?r)
end
"#,
    );
    assert_eq!(
        common::one_definite_int(&mut kb, "test.dxvkAutomatic.answer"),
        Some(7)
    );
}

/// `generic` holds `A`'s `SortDomain` beside its `Tagger`: `keep`'s column is typed at `A`, and
/// the citation passes the column's domain (077 S3.5d refuses it at load without one).
#[test]
fn rigid_caller_threads_selected_dictionary_to_introduced_requirement() {
    let src = r#"
namespace test.dxvkRigid
 import anthill.prelude.{Int64, Bool, Error, EmptyStream}
 import anthill.reflect.SortDomain
 sort Tagger
  sort C = ?
  sort Out = ?
  operation tag(x: C) -> Out
  operation code() -> Int64
 end
 sort Red
  entity red
  provides Tagger[C = Red, Out = Int64]
  operation tag(x: Red) -> Int64 = 7
  operation code() -> Int64 = 7
 end
 sort Other
  provides Tagger[C = Red, Out = Int64]
  operation tag(x: Red) -> Int64 = 17
  operation code() -> Int64 = 17
 end
 rule keep[A](?x: A, ?r: Int64) :- require t: Tagger[C = A, Out = Int64], t.code(?r)
 sort Driver
  operation generic[A](x: A) -> Int64 effects {Error, Error[EmptyStream]}
    requires Tagger[C = A, Out = Int64], SortDomain[T = A] = keep(x).head.r
  operation selected() -> Int64 effects {Error, Error[EmptyStream]} = generic[A = Red, Tagger = Other](red())
 end
end
"#;
    for variant in 0..3 {
        let src = if variant != 0 {
            src.replace(
                "rule keep[A](?x: A, ?r: Int64) :- require t: Tagger[C = A, Out = Int64]",
                "rule keep[A](?x: A, ?r: Int64) :- require t: Tagger[A]",
            )
        } else {
            src.into()
        };
        let src = if variant == 2 {
            src.replace(
                "provides Tagger[C = Red, Out = Int64]\n  operation tag(x: Red) -> Int64 = 17",
                "provides Tagger[C = Red, Out = Bool]\n  operation tag(x: Red) -> Bool = true",
            )
            .replace(
                "requires Tagger[C = A, Out = Int64]",
                "requires Tagger[C = A, Out = Bool]",
            )
        } else {
            src
        };
        let mut interp = common::interp_for(&src);
        let result = interp.call("test.dxvkRigid.Driver.selected", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value);
        assert!(
            matches!(result, Ok(anthill_core::eval::Value::Int(17))),
            "{result:?}"
        );
    }
}

/// The resolver's rewriter builds the equation's right side with the guard's dictionary, on an
/// occurrence the typer typed, and it runs through `Red`'s provider. The rewriter is driven alone:
/// `kb.simplify` types its term first (077 S3.5c, question 2 (a)), and the typer splices the right
/// side as written, where `Tagger.code()` has nothing to select a provider by. So
/// `kb.simplify(pick(red))` is refused, as a file's `Lib.pick(Red.red)` outside `Lib` is (MEASURED
/// 2026-12-06; recorded in 077's design doc, "S3.5c item 5 — built").
///
/// 077 S3.5e (question 2 (a); taken by default 22): the rewriter binds `T` at the type the typer
/// stamped on `red`, never at one read off the value. So the occurrence fires once `red` carries
/// the stamp a typing gives it, and the raw term, and the occurrence no typing reached, are not
/// rewritten. Before S3.5e this row asserted that both fired, reading `T` off `red`, and that the
/// term's right side ran to 7 too. FAILS with the rewriter binding off an unstamped value again
/// (R4): the raw term is rewritten (MEASURED 2026-12-09). The stamped occurrence fires either way, by design.
#[test]
fn equation_rhs_uses_the_carriers_separate_dictionary() {
    let mut interp = common::interp_for(
        r#"
namespace test.dxvkEquation
 import anthill.prelude.{Int64}
 sort Tagger
  sort C = ?
  sort Out = ?
  operation tag(x: C) -> Out
  operation code() -> Int64
 end
 sort Red
  entity red
  provides Tagger[C = Red, Out = Int64]
  operation tag(x: Red) -> Int64 = 7
  operation code() -> Int64 = 7
 end
 sort Lib
  sort A = ?
  operation pick(x: A) -> Int64 = 1
  rule pick_id: pick[T](?x: T) <=> Tagger.code() :- Tagger[C = T, Out = Int64] @[simp]
  operation answer() -> Int64 = pick[A = Red](red())
 end
end
"#,
    );
    let kb = interp.kb_mut();
    let answer = kb
        .try_resolve_symbol("test.dxvkEquation.Lib.answer")
        .unwrap();
    let pick = kb.try_resolve_symbol("test.dxvkEquation.Lib.pick").unwrap();
    let red = kb.try_resolve_symbol("test.dxvkEquation.Red.red").unwrap();
    let value = kb.alloc(anthill_core::kb::term::Term::Ref(red));
    let term = kb.alloc(anthill_core::kb::term::Term::Fn {
        functor: pick,
        pos_args: smallvec::smallvec![value],
        named_args: smallvec::SmallVec::new(),
    });
    let (rewritten_term, term_changes) = kb.apply_eq_rules(
        &anthill_core::eval::Value::term(term),
        100,
        &anthill_core::kb::subst::Substitution::new(),
    );
    assert!(
        term_changes.is_empty() && rewritten_term.expect_term() == term,
        "a raw term binds no type: the equation is not applied to it"
    );
    let redex = anthill_core::kb::node_occurrence::materialize_from_handle(kb, term);
    let (_, unstamped_changes) = kb.apply_eq_rules(
        &anthill_core::eval::Value::Node(redex.clone()),
        100,
        &anthill_core::kb::subst::Substitution::new(),
    );
    assert!(
        unstamped_changes.is_empty(),
        "an occurrence no typing reached binds no type: the equation is not applied to it"
    );
    let anthill_core::kb::node_occurrence::Expr::Apply { pos_args, .. } =
        redex.as_expr().expect("`pick(red)` is a call")
    else {
        panic!("`pick(red)` is an application: {:?}", redex.as_expr())
    };
    let red_sort = kb.try_resolve_symbol("test.dxvkEquation.Red").unwrap();
    let red_type = kb.alloc(anthill_core::kb::term::Term::Ref(red_sort));
    pos_args[0].set_inferred_type(anthill_core::eval::Value::term(red_type));
    let (rewritten, changes) = kb.apply_eq_rules(
        &anthill_core::eval::Value::Node(redex),
        100,
        &anthill_core::kb::subst::Substitution::new(),
    );
    assert!(!changes.is_empty(), "the typed equation must fire where `red` is typed `Red`");
    let anthill_core::eval::Value::Node(rhs) = rewritten else {
        panic!("the RHS must retain its dictionary call")
    };
    kb.set_op_body_node(answer, rhs);
    let result = interp.call("test.dxvkEquation.Lib.answer", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value);
    assert!(
        matches!(result, Ok(anthill_core::eval::Value::Int(7))),
        "{result:?}"
    );
}

/// Control: anonymous member annotations introduce independent carrier slots.
/// This passes before the representation change too; sharing A is what changes.
#[test]
fn member_annotations_keep_independent_carriers_and_dictionaries() {
    let src = r#"
namespace test.dxvkShared
 import anthill.prelude.{Int64, Bool}
 sort Marker
  sort T = ?
  operation tag(x: T) -> Int64
 end
 fact src(1, true, 42)
 fact src(1, 2, 43)
 fact src(true, false, 44)
 rule keep[A](?x: A, ?y: A, ?r) :- src(?x, ?y, ?r), Marker[A], anthill.reflect.SortDomain[A]
 rule answer(?r) :- keep(?x, ?y, ?r)
end
namespace anthill.prelude.Int64
 import test.dxvkShared.Marker
 provides Marker[T = Int64]
 operation tag(x: Int64) -> Int64 = 1
end
namespace anthill.prelude.Bool
 import test.dxvkShared.Marker
 provides Marker[T = Bool]
 operation tag(x: Bool) -> Int64 = 2
end
"#
        .replace("rule keep[A](?x: A, ?y: A, ?r) :- src(?x, ?y, ?r), Marker[A], anthill.reflect.SortDomain[A]",
            "rule keep(?x: Marker.T, ?y: Marker.T, ?r) :- ?r <=> 42")
        .replace("rule answer(?r) :- keep(?x, ?y, ?r)",
            "rule answer(?r) :- keep(?x, ?y, ?r)\n rule tags(?x: Marker.T, ?y: Marker.T, ?a: anthill.prelude.Int64, ?b: anthill.prelude.Int64) :- Marker.tag(?x, ?a), Marker.tag(?y, ?b)\n rule first(?a: anthill.prelude.Int64) :- tags(1, true, ?a, ?)\n rule second(?b: anthill.prelude.Int64) :- tags(1, true, ?, ?b)");
    // `answer(?r) :- keep(?x, ?y, ?r)` puts each column at a type no caller fixes: refused at
    // load (073 §6.2). Each query at values answers, the two columns' carriers apart. The body reads
    // no `src`: a column typed by `Marker.T` names no type parameter, so the rule can write no
    // `SortDomain` to test a value of `src` there (077.1 stage 3).
    common::assert_refused_naming(
        &common::load_errors_of(&src),
        &["answer.body", "`Marker`"],
        "`answer` over carriers no caller fixes",
    );
    let src = src.replace("rule answer(?r) :- keep(?x, ?y, ?r)\n", "");
    let mut kb = common::load_kb_with(&src);
    assert_eq!(common::pattern_last_ints(&mut kb, "test.dxvkShared.keep(1, true, ?r)"), [42]);
    assert_eq!(common::pattern_last_ints(&mut kb, "test.dxvkShared.keep(1, 2, ?r)"), [42]);
    assert_eq!(common::pattern_last_ints(&mut kb, "test.dxvkShared.keep(true, false, ?r)"), [42]);
    assert_eq!(
        common::one_definite_int(&mut kb, "test.dxvkShared.first"),
        Some(1)
    );
    assert_eq!(
        common::one_definite_int(&mut kb, "test.dxvkShared.second"),
        Some(2)
    );
}
