//! A TUPLE PROVIDES `TypeValue` WHERE EACH OF ITS COMPONENTS DOES (WI-20261116-411A7; proposal
//! 004, "Extension (2026-11-16): a tuple is a `NamedTuple`", stage 2). The instance is
//! `NamedTuple`'s, `Dictionary(d1 … dn, impl: NamedTuple, labels: (l1, …, ln))`: one
//! sub-dictionary per component in the type's own order, and the labels beside them, so
//! `type_value` reads the type back off its evidence. Before, a tuple had no instance:
//! `type_value[T = (a: Int64, b: String)]()` and `tyOf((1, "s"))` were refused at load as "a
//! STRUCTURAL FORMER". An arrow had none either (WI-20261021-VF8GT) until 077 S3b step 6b: it is
//! the `Function` application it is, whose instance holds where each of its parts has one
//! ([`a_tuple_holding_an_arrow_answers_its_type`]). A type pattern at a tuple, refused at this
//! stage, admits by label since WI-20261116-HWD8A, whose rows hold it.
//!
//! The ticket's `PartialEq.eq(type_value[T = (a: Int64, b: String)](), (a: Int64, b: String))`
//! is not written here: a tuple written as a value is a tuple of `Type` values, `(a: Type, b:
//! Type)`, refused as `eq`'s second argument. The equality is asked between two answers.
//!
//! ## What fails with the change backed out
//!
//! Measured with temporary switches in one build, then removed. The control is every switch
//! unset: every row passes, on both carriers (`ANTHILL_TEST_NODE_CARRIER=1`).
//!
//! * No `TypeValue` branch in `typing::synth`'s `tuple_instance`: every row fails, a tuple's
//!   `TypeValue` refused at load (and `raise((1, 2))` with it).
//! * The labels not read in `type_of_type_value_dictionary`: [`a_tuples_type_value_answers_its_type`],
//!   [`two_answers_at_one_tuple_type_compare`], [`a_generic_reader_is_handed_a_tuples_dictionary`]
//!   and [`a_tuple_over_a_callers_parameter_needs_its_evidence`] fail, the answer read as a sort's.
//! * `resolve_at_goal`'s exit on no provision row kept for a tuple (`typing::carrier`): the
//!   first three of those fail, and [`a_component_without_an_instance_is_named`] at its
//!   bracket, a call of `type_value` at a tuple refused at its dispatch.
//! * A tuple not read through in the caller-evidence refusal (`caller_writeable_application`):
//!   [`a_tuple_over_a_callers_parameter_needs_its_evidence`] fails, `tyOf((x, 1))` over an `E`
//!   with no evidence loading (it then panics when run).
//! * A tuple at `TypeValue` or `PartialEq` read as the former itself in `former_carrier`:
//!   [`a_component_without_an_instance_is_named`] fails, the refusal saying nothing provides the
//!   spec at the tuple, and [`a_tuple_over_a_callers_parameter_needs_its_evidence`], told of a
//!   former where it lacks a clause.
//! * The labels dropped on one carrier of the dictionary — the term (`dep_projection`'s
//!   `labelled_dictionary_term`), the occurrence (`node_occurrence`'s `Expr::Dictionary`) or
//!   the value (`Dictionary::build_labelled`): each fails
//!   [`the_dictionary_carries_the_tuples_labels`] and the four rows that read an answer.
//!
//! The last case of [`a_component_without_an_instance_is_named`], an arrow alone, holds under
//! every switch, by design: an arrow over a type with no instance was refused before.
//!
//! 077 S3b step 6b, each change backed out alone with its temporary switch (MEASURED 2026-12-11):
//!
//! * The arrow not read as the `Function` it is (`a`): [`a_tuple_holding_an_arrow_answers_its_type`],
//!   the tuple refused at its arrow; [`a_component_without_an_instance_is_named`], the bracket's
//!   dispatch naming the arrow and not `Term`; and
//!   [`an_arrow_over_a_callers_parameter_needs_its_evidence`], whose program with the clause
//!   declared loads and dies when run — the refusal reads an arrow's parts, which only this
//!   change gives an instance.
//! * An effect row given no `TypeValue` of its own (`r`): the first and the third, `E` answered
//!   `Nothing` and not `{}`.
//! * The part finder reading only a former (`p`): [`a_component_without_an_instance_is_named`],
//!   every case over `Term` loading and dying when run, `tyOf((1, t))` too.
//! * The caller-evidence refusal not reading an arrow's parts (`c`):
//!   [`an_arrow_over_a_callers_parameter_needs_its_evidence`], its three programs loading.

use anthill_core::eval::{Interpreter, Value};
use anthill_core::kb::KnowledgeBase;

use crate::common::{assert_refused_naming, interp_for, load_errors_of, print_type};

fn src(ns: &str, body: &str) -> String {
    format!(
        r#"
namespace {ns}
  import anthill.prelude.{{Int64, Bool, String, Type, List, Cell, PartialEq, Error, Result, Function, Option}}
  import anthill.reflect.{{TypeValue, Term}}
  import anthill.realization.runtime.{{Dictionary}}
  sort Box
    sort V = ?
    entity box(v: V)
  end
  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = TypeValue.type_value[T = B]()
  operation pairOf[E](x: E) -> Type requires TypeValue[T = E] = TypeValue.type_value[T = (E, Int64)]()
  operation same[A](x: A, y: A) -> Bool requires PartialEq[T = A] = PartialEq.eq(x, y)
{body}
end
"#
    )
}

/// The `Type` `entry` answers, printed, on a fresh interpreter.
fn type_of(interp: &mut Interpreter, entry: &str) -> String {
    let v = interp
        .call(entry, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
    print_type(interp.kb(), &v)
}

fn bool_of(interp: &mut Interpreter, entry: &str) -> bool {
    match interp.call(entry, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Bool(b)) => b,
        other => panic!("{entry}: expected a Bool, got {other:?}"),
    }
}

/// T4: a bracket at a tuple answers the tuple type, named and positional, its labels in the
/// written order, nested, the unit, and inside a sort's application.
#[test]
fn a_tuples_type_value_answers_its_type() {
    let ns = "test.r411a7.t1";
    let program = src(
        ns,
        "  operation named() -> Type = TypeValue.type_value[T = (a: Int64, b: String)]()\n  \
         operation positional() -> Type = TypeValue.type_value[T = (Int64, String)]()\n  \
         operation order() -> Type = TypeValue.type_value[T = (b: Int64, a: String)]()\n  \
         operation nested() -> Type = TypeValue.type_value[T = (Int64, (a: Bool, b: String))]()\n  \
         operation unit() -> Type = TypeValue.type_value[T = ()]()\n  \
         operation inBox() -> Type = TypeValue.type_value[T = Box[V = (Int64, String)]]()",
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [
        ("named", "(a: Int64, b: String)"),
        ("positional", "(Int64, String)"),
        ("order", "(b: Int64, a: String)"),
        ("nested", "(Int64, (a: Bool, b: String))"),
        ("unit", "Unit"),
        ("inBox", "Box[V = (Int64, String)]"),
    ] {
        assert_eq!(type_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
}

/// Two answers at one tuple type are equal; at a tuple with other labels, or the same labels
/// in another order, they are not.
#[test]
fn two_answers_at_one_tuple_type_compare() {
    let ns = "test.r411a7.t2";
    let program = src(
        ns,
        "  operation ab() -> Type = TypeValue.type_value[T = (a: Int64, b: String)]()\n  \
         operation same1() -> Bool = PartialEq.eq(ab(), tyOf((a: 1, b: \"x\")))\n  \
         operation positional() -> Bool = PartialEq.eq(ab(), tyOf((1, \"x\")))\n  \
         operation reordered() -> Bool = PartialEq.eq(ab(), TypeValue.type_value[T = (b: String, a: Int64)]())",
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [("same1", true), ("positional", false), ("reordered", false)] {
        assert_eq!(bool_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
}

/// A generic reader is handed a tuple's dictionary: `tyOf((1, "s"))`, a named tuple, a list of
/// tuples, a type expression reading the parameter (`Cell[V = B]`); a component at a type
/// parameter takes the caller's dictionary (`pairOf(true)`), two generic levels down too.
#[test]
fn a_generic_reader_is_handed_a_tuples_dictionary() {
    let ns = "test.r411a7.t3";
    let program = src(
        ns,
        "  operation outer[E](x: E) -> Type requires TypeValue[T = E] = pairOf(x)\n  \
         operation cellOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]\n  \
         operation cell() -> Bool = PartialEq.eq(cellOf((1, 2)), Cell[V = (Int64, Int64)])\n  \
         operation cellApart() -> Bool = PartialEq.eq(cellOf((1, 2)), Cell[V = (Int64, String)])\n  \
         operation pair() -> Type = tyOf((1, \"s\"))\n  \
         operation named() -> Type = tyOf((a: 1, b: \"s\"))\n  \
         operation list() -> Type = tyOf([(a: 1, b: true)])\n  \
         operation param() -> Type = pairOf(true)\n  \
         operation twoLevels() -> Type = outer(\"s\")",
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [
        ("pair", "(Int64, String)"),
        ("named", "(a: Int64, b: String)"),
        ("list", "List[T = (a: Int64, b: Bool)]"),
        ("param", "(Bool, Int64)"),
        ("twoLevels", "(String, Int64)"),
    ] {
        assert_eq!(type_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
    for (entry, want) in [("cell", true), ("cellApart", false)] {
        assert_eq!(bool_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
}

/// A tuple with a component that has no instance has none, and the refusal names the
/// component: `s.V`, the slot `Src`'s type leaves unwritten in a parameter's type, which has no
/// `TypeValue` — met inside an arrow, nested in a tuple, inside a list, at a bracket, and as a
/// component itself — and an arrow at `PartialEq`, which no arrow provides. An arrow alone is
/// refused at its part that has none: its instance is its parts' (077 S3b step 6b), as a tuple's
/// is its components'. Inside a list, a sort holding it, the component is the caller's slot to
/// cover with a `requires`.
///
/// The component was `Term` until 077 S3b gave every sort a `TypeValue`, an opaque one included;
/// [`a_component_of_an_opaque_sort_has_an_instance`] drives those programs now.
#[test]
fn a_component_without_an_instance_is_named() {
    let ns = "test.r411a7.t4";
    let src_sort = "  sort Src\n    sort V = ?\n    entity src(v: V)\n  end\n";
    let part = "nothing provides it at its component `s.V`";
    for (body, tokens) in [
        (
            "  operation g(s: Src) -> Type = tyOf((1, lambda (x: s.V) -> 1))",
            vec!["its carrier `(_1: Int64, _2: s.V -> Int64)` is a tuple", part],
        ),
        (
            "  operation g(s: Src) -> Type = tyOf((1, (true, lambda (x: s.V) -> 1)))",
            vec![part],
        ),
        // A component with no instance that is no former: it loaded, and died when run, its slot
        // never bound (MEASURED before 077 S3b step 6b, over `Term`).
        (
            "  operation g(s: Src, t: s.V) -> Type = tyOf((1, t))",
            vec!["its carrier `(_1: Int64, _2: s.V)` is a tuple", part],
        ),
        (
            "  operation g(f: (Int64) -> Int64) -> Bool = same((1, f), (1, f))",
            vec![
                "which provides `anthill.prelude.PartialEq` where each of its components does",
                "nothing provides it at its component `Int64 -> Int64`: an arrow carries no provision itself",
            ],
        ),
        (
            "  operation g(s: Src) -> Type = TypeValue.type_value[T = (Int64, (s.V) -> Int64)]()",
            vec![
                "unresolved: anthill.reflect.TypeValue[T = s.V]",
                "a tuple's or an arrow's is made where each type argument, component or part has one",
            ],
        ),
        (
            "  operation g(s: Src) -> Type = tyOf([(1, lambda (x: s.V) -> 1)])",
            vec![
                "`anthill.reflect.TypeValue[T = anthill.prelude.List[T = (anthill.prelude.Int64, s.V -> anthill.prelude.Int64)]]`",
                "holds `s.V`, a slot the signature of the CALLING operation `test.r411a7.t4.g` leaves unwritten",
            ],
        ),
        (
            "  operation g(s: Src) -> Type = tyOf(lambda (x: s.V) -> 1)",
            vec![
                "its carrier `s.V -> Int64` is an arrow, which provides `anthill.reflect.TypeValue` where each of its parts does",
                "nothing provides it at its part `s.V`",
            ],
        ),
    ] {
        let errs = load_errors_of(&src(ns, &format!("{src_sort}{body}")));
        assert_eq!(errs.len(), 1, "{body}: {errs:#?}");
        assert_refused_naming(&errs, &tokens, body);
    }
}

/// 077 S3b — A COMPONENT OF AN OPAQUE SORT HAS AN INSTANCE: `Term` (`sort Term = ?`) has a
/// `TypeValue`, made from its type, as every sort has, so each program the row above wrote over
/// `Term` until 077 S3b answers its type — compared by value with the type written out, and, the
/// control, with one whose part differs. Each was refused there, naming `anthill.reflect.Term`
/// (this file at e3415920c).
///
/// FAILS with no `SortInfo` written for an opaque sort (`load_abstract_sort`): each is refused
/// again (not measured; the back-out is measured on
/// `wi_5cdn5_raise_carries_its_type_test::a_raised_term_is_caught_at_its_type`).
#[test]
fn a_component_of_an_opaque_sort_has_an_instance() {
    let ns = "test.r411a7.t4t";
    let program = src(
        ns,
        "  operation tuple() -> Bool = PartialEq.eq(tyOf((1, lambda (x: Term) -> 1)), TypeValue.type_value[T = (Int64, (Term) -> Int64)]())\n  \
         operation nested() -> Bool = PartialEq.eq(tyOf((1, (true, lambda (x: Term) -> 1))), TypeValue.type_value[T = (Int64, (Bool, (Term) -> Int64))]())\n  \
         operation component(t: Term) -> Bool = PartialEq.eq(tyOf((1, t)), TypeValue.type_value[T = (Int64, Term)]())\n  \
         operation bracket() -> Bool = PartialEq.eq(TypeValue.type_value[T = (Int64, (Term) -> Int64)](), TypeValue.type_value[T = (Int64, (Term) -> Int64)]())\n  \
         operation list() -> Bool = PartialEq.eq(tyOf([(1, lambda (x: Term) -> 1)]), TypeValue.type_value[T = List[T = (Int64, (Term) -> Int64)]]())\n  \
         operation arrow() -> Bool = PartialEq.eq(tyOf(lambda (x: Term) -> 1), TypeValue.type_value[T = (Term) -> Int64]())\n  \
         operation other() -> Bool = PartialEq.eq(tyOf(lambda (x: Term) -> 1), TypeValue.type_value[T = (String) -> Int64]())\n  \
         operation viaComponent() -> Bool = component(anthill.reflect.as_term(1))",
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [
        ("tuple", true),
        ("nested", true),
        ("bracket", true),
        ("list", true),
        ("arrow", true),
        ("other", false),
        ("viaComponent", true),
    ] {
        assert_eq!(bool_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
}

/// 077 S3b step 6b — A TUPLE HOLDING AN ARROW ANSWERS ITS TYPE, and so does an arrow alone: an
/// arrow is the `Function` application it is (kernel-language §4.4), whose `TypeValue` is derived
/// where each of its parts has one, and the answer is that application, its row `{}` for a pure
/// function — equal to `Function[A = Int64, B = Int64, E = {}]` written out, and to
/// `Function[A = Int64, B = Int64]`, whose `E` defaults to `{}`. The same through a value and
/// through a bracket. The controls: an arrow from `String` is another type, and so is one that
/// raises `Error[String]`.
///
/// (Compared by value, not printed: the term holds a type application's arguments in the order
/// the term store canonicalizes a schema-less functor's to, interning order, which puts `E`
/// first; the CLI prints them in declared order.)
///
/// Fails under back-outs `a` (refused at load) and `r` (`E` answered `Nothing`).
#[test]
fn a_tuple_holding_an_arrow_answers_its_type() {
    let ns = "test.r411a7.t6";
    let fun = "Function[A = Int64, B = Int64, E = {}]";
    let program = src(
        ns,
        &format!(
            "  operation viaValue() -> Bool = PartialEq.eq(tyOf((1, lambda (x: Int64) -> x)), TypeValue.type_value[T = (Int64, {fun})]())\n  \
             operation viaBracket() -> Bool = PartialEq.eq(TypeValue.type_value[T = (Int64, (Int64) -> Int64)](), TypeValue.type_value[T = (Int64, {fun})]())\n  \
             operation alone() -> Bool = PartialEq.eq(tyOf(lambda (x: Int64) -> x), {fun})\n  \
             operation aloneDefault() -> Bool = PartialEq.eq(tyOf(lambda (x: Int64) -> x), Function[A = Int64, B = Int64])\n  \
             operation otherParam() -> Bool = PartialEq.eq(tyOf(lambda (x: String) -> 1), {fun})\n  \
             operation otherRow() -> Bool = PartialEq.eq(TypeValue.type_value[T = (Int64) -> Int64 @ {{Error[String]}}](), {fun})"
        ),
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [
        ("viaValue", true),
        ("viaBracket", true),
        ("alone", true),
        ("aloneDefault", true),
        ("otherParam", false),
        ("otherRow", false),
    ] {
        assert_eq!(bool_of(&mut interp, &format!("{ns}.{entry}")), want, "`{entry}`");
    }
}

/// A tuple over a caller's type parameter needs the caller's evidence for the parameter, and
/// the refusal says which: `TypeValue[T = E]`, not the tuple's. With it, the call runs.
#[test]
fn a_tuple_over_a_callers_parameter_needs_its_evidence() {
    let ns = "test.r411a7.t5";
    for body in [
        "  operation g[E](x: E) -> Type = tyOf((x, 1))",
        "  operation g[E](x: E) -> Type = tyOf((a: x, b: (x, 2)))",
        "  operation g[E](x: E) -> Type = tyOf((1, [x]))",
    ] {
        let errs = load_errors_of(&src(ns, body));
        assert_eq!(errs.len(), 1, "{body}: {errs:#?}");
        assert_refused_naming(
            &errs,
            &["holds `E`, a type parameter of the CALLING operation", "Declare `requires anthill.reflect.TypeValue[T = E]`"],
            body,
        );
    }
    let program = src(
        ns,
        "  operation g[E](x: E) -> Type requires TypeValue[T = E] = tyOf((a: x, b: [(x, 1)]))\n  \
         operation whole[E](x: E) -> Type requires TypeValue[T = (E, Int64)] = tyOf((x, 1))\n  \
         operation h() -> Type = g(true)\n  \
         operation w() -> Type = whole(\"s\")",
    );
    let mut interp = interp_for(&program);
    assert_eq!(type_of(&mut interp, &format!("{ns}.h")), "(a: Bool, b: List[T = (Bool, Int64)])");
    assert_eq!(type_of(&mut interp, &format!("{ns}.w")), "(String, Int64)");
}

/// 077 S3b step 6b — AN ARROW OVER A CALLER'S TYPE PARAMETER NEEDS ITS EVIDENCE, as a tuple
/// over one does: the arrow's instance is its parts', so the refusal names `TypeValue[T = E]`,
/// at the arrow alone, inside `Option`, and beside a part with an instance. With the clause
/// declared, the call runs, and answers the `Function` application at the caller's type.
///
/// Fails with the caller-evidence refusal not reading an arrow's parts (the temporary back-out
/// `c`): the three programs load clean, and the first, run, dies "requirement param
/// `__req_typevalue` not bound in caller frame" (MEASURED). Fails under `a` too, the program with
/// the clause declared dying so when run, and under `r`, `E` answered `Nothing`.
#[test]
fn an_arrow_over_a_callers_parameter_needs_its_evidence() {
    let ns = "test.r411a7.t7";
    for body in [
        "  operation g[E](f: (E) -> Int64) -> Type = tyOf(f)",
        "  operation g[E](f: (Int64) -> E) -> Type = tyOf(Option.some(f))",
        "  operation g[E](f: (E, Int64) -> Bool) -> Type = tyOf(f)",
    ] {
        let errs = load_errors_of(&src(ns, body));
        assert_eq!(errs.len(), 1, "{body}: {errs:#?}");
        assert_refused_naming(
            &errs,
            &["holds `E`, a type parameter of the CALLING operation", "Declare `requires anthill.reflect.TypeValue[T = E]`"],
            body,
        );
    }
    let program = src(
        ns,
        "  operation g[E](f: (E) -> Int64) -> Type requires TypeValue[T = E] = tyOf(f)\n  \
         operation h() -> Bool = PartialEq.eq(g(lambda (x: String) -> 1), Function[A = String, B = Int64, E = {}])\n  \
         operation other() -> Bool = PartialEq.eq(g(lambda (x: String) -> 1), Function[A = Int64, B = Int64, E = {}])",
    );
    let mut interp = interp_for(&program);
    assert!(bool_of(&mut interp, &format!("{ns}.h")), "the arrow at the caller's `String`");
    assert!(!bool_of(&mut interp, &format!("{ns}.other")), "the control: another parameter type");
}

/// The local names of `Dictionary.labels(d)`'s answer: `None` for `none()`, the list's symbols
/// for `some(…)`.
fn labels_of(interp: &mut Interpreter, d: Value) -> Option<Vec<String>> {
    let answer = interp
        .call("anthill.realization.runtime.Dictionary.labels", &anthill_core::eval::HostValue::all(&[d])).map(|h| h.value)
        .expect("Dictionary.labels");
    let kb: &KnowledgeBase = interp.kb();
    let child = |v: &Value, name: &str| match v {
        Value::Entity { named, .. } => named
            .iter()
            .find(|(s, _)| kb.local_name_of(*s) == name)
            .map(|(_, c)| c.clone())
            .unwrap_or_else(|| panic!("no `{name}` child on {v:?}")),
        other => panic!("expected an entity, got {other:?}"),
    };
    let functor = |v: &Value| match v {
        Value::Entity { functor, .. } => kb.local_name_of(*functor).to_owned(),
        other => panic!("expected an entity, got {other:?}"),
    };
    match functor(&answer).as_str() {
        "none" => None,
        "some" => {
            let mut node = child(&answer, "value");
            let mut read = Vec::new();
            while functor(&node) == "cons" {
                match child(&node, "head") {
                    Value::SymbolRef(s) => read.push(kb.local_name_of(s).to_owned()),
                    other => panic!("a label is not a Symbol: {other:?}"),
                }
                node = child(&node, "tail");
            }
            assert_eq!(functor(&node), "nil");
            Some(read)
        }
        other => panic!("expected an Option, got `{other}`"),
    }
}

/// A tuple's `TypeValue` dictionary carries the tuple's labels, in its type's order, the
/// positional ones as `_1`, `_2`; a tuple's `PartialEq` dictionary carries them in its
/// components' order, by which its member reads each value's component (width, `wi_jwcnn_tuple_equality_test`); a sort's dictionary carries none.
#[test]
fn the_dictionary_carries_the_tuples_labels() {
    let ns = "test.r411a7.t7";
    let program = src(
        ns,
        "  operation named() -> TypeValue[T = (b: Int64, a: String)] = Dictionary.instance[TypeValue[T = (b: Int64, a: String)]]()\n  \
         operation positional() -> TypeValue[T = (Int64, String)] = Dictionary.instance[TypeValue[T = (Int64, String)]]()\n  \
         operation atSort() -> TypeValue[T = Box[V = Int64]] = Dictionary.instance[TypeValue[T = Box[V = Int64]]]()\n  \
         operation equality() -> PartialEq[T = (a: Int64, b: String)] = Dictionary.instance[PartialEq[T = (a: Int64, b: String)]]()",
    );
    let mut interp = interp_for(&program);
    for (entry, want) in [
        ("named", Some(vec!["b", "a"])),
        ("positional", Some(vec!["_1", "_2"])),
        ("atSort", None),
        ("equality", Some(vec!["a", "b"])),
    ] {
        let d = interp
            .call(&format!("{ns}.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
            .unwrap_or_else(|e| panic!("{entry}: {e:?}"));
        let want = want.map(|w| w.into_iter().map(str::to_owned).collect::<Vec<_>>());
        assert_eq!(labels_of(&mut interp, d), want, "`{entry}`");
    }
}
