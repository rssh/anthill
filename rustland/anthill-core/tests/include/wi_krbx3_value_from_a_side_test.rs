//! WI-20261221-KRBX3 stage S4 (proposal 060 §3) — A VALUE THAT A SIDE OF `a | b`, OR A GOAL OF A
//! CONSTRAINT, GIVES A VARIABLE, AND ITS TYPE. The typing keeps the sides of a `|` apart, and a called
//! rule tests nothing. So the load holds each side together with the goals around its `|`, and a
//! constraint's typed variable is tested after the goal that gives it a value.
//!
//! BACKED OUT, each part alone: [sides] the sides are not held together with what stands around
//! them; [test] a constraint's typed variable is not tested; [open] a type with an argument left
//! out counts as a proof of the whole type.

use crate::common::{load_errors_of, load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;

fn program(body: &str) -> String {
    format!(
        "namespace krbx3s\n  import anthill.prelude.{{List, Int64, String}}\n  \
         import anthill.prelude.List.{{cons, nil}}\n  \
         rule same(?y: List[Int64], ?z: List[Int64]) :- ?z <=> ?y\n  \
         rule str(?s: String) :- ?s <=> \"x\"\n  rule ints(?l: List[Int64]) :- ?l <=> [1]\n  \
         rule isInt(?n: Int64) :- true\n  rule isInts(?l: List[Int64]) :- true\n  {body}\nend\n"
    )
}

/// The answers of `krbx3s.p(?n)`.
#[track_caller]
fn answers(body: &str) -> Vec<String> {
    let mut kb = load_kb_with(&program(body));
    let goal = run_time_goal(&mut kb, "krbx3s.p(?n)");
    let n = goal.pos_arg(&kb, 0).expect("the query has an argument").to_value();
    let (answers, stats) = kb.resolve_with_stats(&[goal], &ResolveConfig::default()).expect("the query is typed");
    assert!(stats.errors.is_empty(), "{body}: {:?}", stats.errors);
    answers
        .iter()
        .map(|a| {
            assert!(a.is_definite(), "{body}: a conditional answer");
            let v = kb.reify_value(&n, &a.subst);
            show_value(&kb, &v)
        })
        .collect()
}

/// The load refuses the program, and one of its errors has the words `words`.
#[track_caller]
fn refused(body: &str, words: &[&str]) {
    let errors = load_errors_of(&program(body));
    assert!(errors.iter().any(|e| words.iter().all(|w| e.contains(w))), "{body}: {errors:?}");
}

/// A side that gives `?m` a `String`, where a goal takes it at `List[Int64]`. With [sides] the four
/// programs load, and `p(?n)` answers `"x"`.
#[test]
fn a_side_that_gives_a_value_of_another_type_is_refused() {
    let list = ["List[T = Int64]", "String"];
    refused("rule p(?n: List[Int64]) :- (([2] <=> cons(?, ?m)) | (?m <=> \"x\")), same(?m, ?n)", &list);
    refused("rule p(?n: List[Int64]) :- (ints(?m) | ?m <=> [4] | ?m <=> \"x\"), same(?m, ?n)", &list);
    refused("rule p(?n: List[Int64]) :- (ints(?m) | str(?m)), (same(?m, ?n) | ints(?n))", &list);
    refused("rule p(?n: List[Int64]) :- (ints(?m) | ?m <=> [4]), (not(str(?m)) | ints(?n)), same(?m, ?n)", &list);
}

/// CONTROL: sides that give values of one type; and a goal in a side whose column takes another type
/// than the goals around the `|` give, which no rule answers. Passes with each part backed out, by
/// design.
#[test]
fn sides_of_one_type_answer() {
    assert_eq!(
        answers("rule p(?n: List[Int64]) :- (ints(?m) | ?m <=> [4]), (same(?m, ?n) | ints(?n))"),
        ["[1]", "[4]"],
    );
    assert_eq!(answers("rule p(?n: List[Int64]) :- (ints(?m) | str(?m)), same(?m, ?n)"), ["[1]"]);
    assert_eq!(answers("rule p(?n: List[Int64]) :- ints(?m), not(str(?m)), same(?m, ?n)"), ["[1]"]);
}

const UNTYPED: &str = "fact pl(\"s\")\n  fact pl(true)\n  ";

/// The facts of `pl` say nothing of a type, and none is an `Int64`: the constraint holds. With [test]
/// it is violated. CONTROL: with `fact pl(3)` beside them it is violated.
#[test]
fn a_constraints_typed_variable_is_tested() {
    let constraint = "constraint broken: no ?x: pl(?x: Int64), isInt(?x) -: true";
    assert_eq!(load_errors_of(&program(&format!("{UNTYPED}{constraint}"))), Vec::<String>::new());
    refused(&format!("{UNTYPED}fact pl(3)\n  {constraint}"), &["integrity constraint", "broken"]);
}

/// `?x: List` says that the value is a list, and not of what: no proof at `List[Int64]`. With [open]
/// the value goes there untested. CONTROL: the type written in full.
#[test]
fn a_type_with_an_argument_left_out_proves_no_more_than_it_says() {
    let of = |ty: &str| format!("fact pl([1])\n  fact pl([\"s\"])\n  constraint broken: no ?x: pl(?x: {ty}), isInts(?x) -: true");
    refused(&of("List"), &["isInts", "leaves a type argument out; write it"]);
    refused(&of("List[Int64]"), &["integrity constraint", "broken"]);
}
