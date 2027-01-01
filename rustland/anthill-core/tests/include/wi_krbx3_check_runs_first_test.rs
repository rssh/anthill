//! WI-20261221-KRBX3 stage S3 (proposal 060 §3) — A VALUE THAT A PART GETS LATER IS TESTED WHEN
//! IT IS THERE. `SortDomain[T].check(?x, [], ?)` waits on a part of `?x` with no value. An untyped rule
//! may hold a second name of that part, and give it a value of another type: the test refuses the
//! value, and it runs before any other goal that waits on the part, and to its end
//! (`resolve::SearchStream::wake_bound_goal`). So no operation runs with a value that the test
//! refuses: the search has no fault, and no answer is left out as not decided.
//!
//! BACKED OUT, in two parts:
//!
//! * [end] nothing keeps the goals that wait behind a `check` that has begun: the tests whose name
//!   says `to_its_end` fail, the operation or the rule running between the woken test and its
//!   cases, and so does `a_comparison_that_waited_before_the_check`;
//! * [first] the goal that waited first wakes first: that test alone fails.
//!
//! With either part out the ANSWERS are the same, for the test refuses the value in the end: only
//! the fault and the cut search tell. The other tests pass either way, by design: they are the
//! controls that a value of the type is taken, that a part with no value leaves the answer
//! conditional, and that a `!`, a `not` and a value given before the goal are as they were.

use crate::common::{load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;

/// `src(?r, ?h)` gives `?r` a list whose second part has no value, and `?h` as a second name of
/// that part, by a rule whose types the load does not find. `vals` lists values of three types.
const SECOND_NAME: &str = "
  rule same(?a, ?a) :- true
  rule same(?a, ?b) :- ?a <=> \"no\", ?b <=> true
  rule src([true, ?e], ?h) :- same(?e, ?h)
  rule vals(?v) :- ?v <=> 5
  rule vals(?v) :- ?v <=> \"s\"
  rule vals(?v) :- ?v <=> false
  operation code(b: Bool) -> Int64 = if b then 1 else 2
  operation flip(b: Bool) -> Bool = if b then false else true
";

/// A sort that writes its own `check`: a number under 10.
const DIGIT: &str = "
  sort Digit
    entity digit(n: Int64)
    provides SortDomainFill[Digit] where
      rule fill(digit(?n)) :- ?n <=> 1
    end
    provides SortDomain[Digit] where
      rule check(digit(?n), ?rest, ?rest) :- SortDomain[Int64].check(?n, [], ?), under(?n)
    end
  end
  rule under(?n: Int64) :- gt(10, ?n)
  rule digits(?d) :- ?d <=> digit(50)
  rule digits(?d) :- ?d <=> digit(1)
  -- its search for `digit(50)` does not end
  rule turn(digit(1)) :- true
  rule turn(digit(50)) :- turn(digit(50))
  rule waits(?d) :- nonvar(?d), turn(?d)
  operation half(d: Digit) -> Int64 = match d
    case digit(5) -> 0
    case digit(1) -> 1
";

/// What a query gives: its answers, each with whether it is unconditional, sorted; the messages of
/// the faults; and whether the search was cut.
#[derive(Debug, PartialEq)]
struct Found {
    answers: Vec<(String, bool)>,
    faults: Vec<String>,
    cut: bool,
}

/// The query `krbx3.q(?x)` over `body`.
fn found(body: &str) -> Found {
    let mut kb = load_kb_with(&format!(
        "namespace krbx3\n  import anthill.prelude.{{List, Bool, Int64, String}}\n  \
         import anthill.prelude.PartialOrd.{{gt}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill, nonvar}}\n{SECOND_NAME}{DIGIT}\n{body}\nend\n"
    ));
    let goal = run_time_goal(&mut kb, "krbx3.q(?x)");
    let x = goal.pos_arg(&kb, 0).expect("the query has an argument").to_value();
    let (answers, stats) = kb
        .resolve_with_stats(&[goal], &ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("the query is refused: {refused}"));
    let mut answers: Vec<(String, bool)> = answers
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(&kb, &v), a.is_definite())
        })
        .collect();
    answers.sort();
    Found { answers, faults: stats.errors.iter().map(|e| e.message.clone()).collect(), cut: stats.truncated }
}

/// The query over `body` gives the unconditional answers `answers`, and the search is whole: no
/// operation faulted, and nothing was cut.
#[track_caller]
fn whole(body: &str, answers: &[&str]) {
    let expected = Found {
        answers: answers.iter().map(|a| (a.to_string(), true)).collect(),
        faults: Vec::new(),
        cut: false,
    };
    assert_eq!(found(body), expected, "{body}");
}

/// An operation that waits on the part that the `check` waits on: the part gets `5` and `"s"`
/// through its second name, and the operation runs with `false` alone.
#[test]
fn a_check_runs_to_its_end_before_an_operation() {
    whole(
        "rule q(?z) :- src(?r, ?h), SortDomain[List[Bool]].narrow(?r, ?s, ?), ?s <=> [?, ?b], ?z <=> code(?b), vals(?h)",
        &["2"],
    );
    whole("rule q(?z: Int64) :- SortDomain[Bool].narrow(?b, ?c, ?), code(?c, ?z), vals(?b)", &["2"]);
    // A second name that is given after the operation waits.
    whole("rule q(?z: Int64) :- SortDomain[Bool].narrow(?b, ?c, ?), code(?c, ?z), ?b <=> ?w, vals(?w)", &["2"]);
    // The operation reads the result of one that waits.
    whole("rule q(?z: Int64) :- SortDomain[Bool].narrow(?b, ?b1, ?), flip(?b1, ?c), code(?c, ?z), vals(?b)", &["1"]);
}

/// The operation is called by another rule, or waits before the `check` does.
#[test]
fn a_check_runs_to_its_end_wherever_the_operation_is_written() {
    whole(
        "rule inner(?r: List[Bool], ?z) :- ?r <=> [?, ?b], ?z <=> code(?b)\n  \
         rule q(?z) :- src(?r, ?h), SortDomain[List[Bool]].narrow(?r, ?s, ?), inner(?s, ?z), vals(?h)",
        &["2"],
    );
    whole("rule of(?b: Bool, ?z: Int64) :- code(?b, ?z), vals(?b)\n  rule q(?z: Int64) :- of(?b, ?z)", &["2"]);
}

/// A rule that waits on the value: its search for `digit(50)` does not end, and is not begun.
#[test]
fn a_check_runs_to_its_end_before_a_rule_that_waits() {
    whole("rule q(?d) :- SortDomain[Digit].check(?d, [], ?), waits(?d), digits(?d)", &["digit(n: 1)"]);
}

/// A `check` that a program writes, whose rule has goals of its own: each runs before the
/// operation, which has no answer for `digit(50)`.
#[test]
fn a_written_check_runs_to_its_end() {
    whole("rule q(?z) :- SortDomain[Digit].narrow(?d, ?e, ?), ?z <=> half(?e), digits(?d)", &["1"]);
    whole("rule of(?d: Digit, ?z) :- ?z <=> half(?d), digits(?d)\n  rule q(?z) :- of(?d, ?z)", &["1"]);
}

/// `gt` waits before the `check` does, and both wait on `?n`: the `check` runs first.
#[test]
fn a_comparison_that_waited_before_the_check() {
    whole(
        "rule nums(?v) :- ?v <=> \"s\"\n  rule nums(?v) :- ?v <=> 1\n  \
         rule small(?n: Int64) :- gt(10, ?n), nums(?n)\n  rule q(?z: Int64) :- small(?n), ?z <=> ?n",
        &["1"],
    );
}

/// Controls: the value itself is tested, by whatever name it comes; a part that gets none leaves
/// the answer conditional.
#[test]
fn a_value_of_another_type_is_refused_and_no_value_is_conditional() {
    whole(
        "rule q(?l) :- src(?r, ?h), SortDomain[List[Bool]].check(?r, [], ?), ?l <=> ?r, vals(?h)",
        &["[true, false]"],
    );
    let open = found("rule q(?h) :- src(?r, ?h), SortDomain[List[Bool]].check(?r, [], ?), ?h <=> ?x");
    assert_eq!(open.answers.len(), 1, "{open:?}");
    assert!(!open.answers[0].1, "the answer is conditional: {open:?}");
}

/// Controls: a `!` and a `not` behind the value see one that the test took, and an operation
/// written after the value runs as it did.
#[test]
fn a_cut_and_a_negation_see_a_tested_value() {
    let waits = "src(?r, ?h), SortDomain[List[Bool]].check(?r, [], ?)";
    whole(&format!("rule q(?h) :- {waits}, vals(?h), !"), &["false"]);
    whole(&format!("rule no(?h) :- ?h <=> true\n  rule q(?h) :- {waits}, not(no(?h)), vals(?h)"), &["false"]);
    whole("rule q(?z) :- src(?r, ?h), SortDomain[List[Bool]].narrow(?r, ?s, ?), ?s <=> [?, ?b], vals(?h), ?z <=> code(?b)", &["2"]);
}
