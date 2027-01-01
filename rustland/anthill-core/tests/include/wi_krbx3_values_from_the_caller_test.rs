//! WI-20261221-KRBX3 stage S4 (proposal 060, "The rule", items 1, 2 and 6, and §3) — THE CALLER GIVES THE
//! VALUES, AND TESTS WHAT IT PASSES. A rule that is called tests nothing at its typed columns and
//! gives no values. A variable that a body, a side of `a | b`, or a query writes gets the values of
//! its type at the end of that body, side or query. A typed variable of a rule's head that an
//! untyped column gives a value gets it after a test.
//!
//! BACKED OUT, each part alone (the results are at the tests):
//!
//! * [fill] no `fill` goal stands in the caller;
//! * [narrow] no `narrow` goal stands after an untyped column;
//! * [pattern] a typed variable in a pattern of the head is not tested;
//! * [constant] the variable of a quantifier gets values at the constant that it stands at;
//! * [untyped] a variable gets the values of the type that the typing finds for an untyped column;
//! * [test] the called rule tests its typed columns, as before the stage;
//! * [query] the type that a query writes for a variable adds no test (`with_query_tests`);
//! * [each way] a `fill` goal that the program writes counts for the whole body wherever it stands
//!   (`filled_on_each_way`);
//! * [each run] the variables that a test adds are one for all the runs of a quantifier's body
//!   (`vars_added_with_a_test`);
//! * [cut] the open parts of a tested value are filled at the end of the body, behind a cut.
//!
//! `a_side_gives_the_values_of_its_own_variable` and `a_value_that_is_there_goes_to_the_untyped_goal`
//! pass with each of these out, by design: a `fill` goal in the wrong place, or a value that is not
//! passed on, would give them a search with no end.

use crate::common::{
    assert_refused_naming, interp_for, load_errors_of, load_kb_with, run_time_goal, show_value, shown_pattern_rows,
};
use anthill_core::eval::Value;
use anthill_core::kb::resolve::{ResolveConfig, ResolveStats};
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

const SORTS: &str = "
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Box[T]
    entity box(v: T)
  end
  sort Nat
    entity z
    entity s(n: Nat)
  end
  rule colour(?c: Colour) :- true
  rule isRed(?c: Colour) :- ?c <=> red
  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule src(?l) :- ?l <=> [1, 2]
  rule src(?l) :- ?l <=> \"junk\"
  rule isInts(?l: List[Int64]) :- true
  rule anyBool(?b: Bool) :- true
  rule anyList(?l: List[Bool]) :- true
  rule isOne(?l: List[Bool]) :- ?l <=> [true]
  operation code(c: Colour) -> Int64 = match c
    case red() -> 1
    case green() -> 2
    case blue() -> 3
";

fn program(body: &str) -> String {
    format!(
        "namespace krbx3c\n  import anthill.prelude.{{List, Bool, Int64, String, Error, Option}}\n  import anthill.prelude.List.{{cons}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill, nonvar}}\n{SORTS}\n{body}\nend\n"
    )
}

/// The answers of the query `krbx3c.{goal}`: its first argument, and whether the answer is
/// unconditional.
fn run(kb: &mut KnowledgeBase, goal: &str) -> (Vec<(String, bool)>, ResolveStats) {
    let typed = run_time_goal(kb, &format!("krbx3c.{goal}"));
    let x = typed.pos_arg(kb, 0).expect("the query has an argument").to_value();
    let (answers, stats) = kb
        .resolve_with_stats(&[typed], &ResolveConfig { max_solutions: 20, max_steps: 20_000, ..ResolveConfig::default() })
        .unwrap_or_else(|refused| panic!("`{goal}` is refused: {refused}"));
    assert!(stats.errors.is_empty(), "`{goal}` faults: {:?}", stats.errors);
    assert!(!stats.truncated, "the search of `{goal}` does not end");
    let shown = answers
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(kb, &v), a.is_definite())
        })
        .collect();
    (shown, stats)
}

/// Over the rules `body`, each query has the unconditional answers beside it, in their order, and
/// its search ends.
#[track_caller]
fn all_answer(body: &str, queries: &[(&str, &[&str])]) {
    let mut kb = load_kb_with(&program(body));
    let wrong: Vec<String> = queries
        .iter()
        .filter_map(|(goal, expected)| {
            let expected: Vec<(String, bool)> = expected.iter().map(|a| (a.to_string(), true)).collect();
            let (got, _) = run(&mut kb, goal);
            (got != expected).then(|| format!("{goal}\n  expected {expected:?}\n  got {got:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The tables of "The rule" and of section 1: the variable of a query, a variable that a body
/// writes, one inside a value, a typed column passed on by a rule. Fails with [fill].
#[test]
fn the_body_that_writes_a_variable_gives_its_values() {
    all_answer(
        "  rule hasRed(1) :- colour(?c), isRed(?c)
  rule outer(?x: Colour) :- colour(?x)
  rule twoColours(?l: List[Colour]) :- true
  rule codes(?n) :- colour(?c), ?n <=> code(?c)",
        &[
            ("colour(?c)", &["red", "green", "blue"]),
            ("hasRed(?n)", &["1"]),
            ("outer(?x)", &["red", "green", "blue"]),
            ("twoColours([krbx3c.Colour.red, ?c])", &["[red, red]", "[red, green]", "[red, blue]"]),
            ("codes(?n)", &["1", "2", "3"]),
        ],
    );
}

/// A variable that one side of `|` alone writes gets its values at the end of that side: at the
/// end of the body the other side would leave it with no value, and the search would not end.
#[test]
fn a_side_gives_the_values_of_its_own_variable() {
    all_answer("  rule orTrue(1) :- (anyList(?m) & isOne(?m) | true)", &[("orTrue(?n)", &["1"])]);
}

/// Section 3's `own` and `ownLate`, and `ownOpen`, whose value has a part with no value. Fails with
/// [fill] and with [narrow].
#[test]
fn a_typed_variable_gets_a_tested_value() {
    all_answer(
        "  rule own(?l: List[Int64]) :- src(?l), isInts(?l)
  rule ownLate(?l: List[Int64]) :- isInts(?l), src(?l)
  rule ownOpen(?l: List[Bool]) :- srcOpen(?l)",
        &[
            ("own(?l)", &["[1, 2]"]),
            ("ownLate(?l)", &["[1, 2]"]),
            ("ownOpen(?l)", &["[true, true]", "[true, false]"]),
        ],
    );
}

/// A value that the caller gives goes to the untyped goal as it is, so a relation with no end is
/// asked for that value alone.
#[test]
fn a_value_that_is_there_goes_to_the_untyped_goal() {
    all_answer(
        "  rule grows(?l) :- ?l <=> []
  rule grows(?l) :- ?l <=> cons(true, ?t), grows(?t)
  rule own(?l: List[Bool]) :- grows(?l)",
        &[("own([true, true])", &["[true, true]"]), ("own([true, false])", &[])],
    );
}

/// Section 3, a cut: the first answer of the goals before it has a value. Fails with [fill].
#[test]
fn a_cut_keeps_an_answer_with_a_value() {
    all_answer("  rule firstBool(?b: Bool) :- anyBool(?b), !", &[("firstBool(?b)", &["true"])]);
}

/// A typed variable in a pattern of the head, whose column has no written type. Fails with [fill],
/// [narrow] and [pattern].
#[test]
fn a_typed_variable_in_a_head_pattern_is_tested() {
    all_answer(
        "  rule held(box(?v: Colour)) :- true
  fact kept(box(red))
  fact kept(box(7))
  rule both(?b) :- kept(?b), held(?b)",
        &[("held(?b)", &["box(v: red)", "box(v: green)", "box(v: blue)"]), ("both(?b)", &["box(v: red)"])],
    );
}

/// An operation that reads a rule makes a query of it, which gives the values. Fails with [fill].
#[test]
fn an_operation_that_reads_a_rule_gets_its_values() {
    let src = program(
        "  operation all() -> Int64 effects {Error} = colour.takeN(5).length()
  operation two() -> Int64 effects {Error} = colour.takeN(2).length()",
    );
    for (operation, expected) in [("all", 3), ("two", 2)] {
        let value = interp_for(&src).call(&format!("krbx3c.{operation}"), &[]).expect("the operation runs").value;
        assert!(matches!(value, Value::Int(n) if n == expected), "{operation}: {value:?}");
    }
}

/// "A column with no written type has no type, and nothing runs there": the typing finds that the
/// facts of `ans` hold a `Colour`, and no rule writes it. So `inner`, which waits for a value, gets
/// none, and the answer is conditional. With [untyped] the query gives it `red`.
///
/// FAILS with a goal that reads the types worked out from the rules (`ColumnsOf::Row` in
/// `collect_rule_var_types`), as 57 more tests do, measured 2027-01-01.
#[test]
fn a_variable_at_an_untyped_column_gets_no_value() {
    let mut kb = load_kb_with(&program(
        "  fact ans(krbx3c.Colour.red)
  rule inner(?x) :- nonvar(?x), ans(?x)
  rule typed(?x: Colour) :- nonvar(?x), ans(?x)",
    ));
    let (answers, _) = run(&mut kb, "inner(?x)");
    assert!(matches!(&answers[..], [(open, false)] if open.starts_with('?')), "{answers:?}");
    assert_eq!(run(&mut kb, "typed(?x)").0, [("red".to_owned(), true)]);
}

/// A variable of `forall` is a constant when the goal runs, and a `fill` goal does nothing there.
/// With [constant] the first rule has no answer and the second has one; with [test] so too.
#[test]
fn a_constant_of_a_quantifier_gets_no_values() {
    all_answer(
        "  rule nat(?n: Nat) :- ?n <=> z
  rule nat(?n: Nat) :- ?n <=> s(?p), nat(?p)
  rule closed(1) :- (forall(?x), nat(?x) -: nat(s(?x)))
  rule notClosed(1) :- !(forall(?x), nat(?x) -: nat(s(?x)))",
        &[("closed(?n)", &["1"]), ("notClosed(?n)", &[])],
    );
}

/// "A call runs no test and no `fill` goal in the rule that it calls": a list passed on ten times
/// costs the same number of steps whatever its length. With [test] each call walks it.
#[test]
fn a_call_does_not_walk_the_value_it_passes() {
    let chain: String = (1..10).map(|i| format!("  rule r{i}(?l: List[Int64]) :- r{}(?l)\n", i + 1)).collect();
    let mut kb = load_kb_with(&program(&format!("{chain}  rule r10(?l: List[Int64]) :- true")));
    let steps = [5, 50].map(|n| {
        let list = vec!["1"; n].join(", ");
        run(&mut kb, &format!("r1([{list}])")).1.steps
    });
    assert_eq!(steps[0], steps[1], "a list of 5 elements, and one of 50");
}

/// A QUERY THAT WRITES A VARIABLE'S TYPE gets values of that type alone: `seed` is a relation of facts
/// with no types, so a value from it is tested. Fails with [query]: the answer `7` comes too. CONTROL:
/// the query with no type gives both.
#[test]
fn a_type_written_in_a_query_tests_an_untyped_value() {
    let mut kb = load_kb_with(&program("  fact seed(red)\n  fact seed(7)"));
    let red = ("red".to_string(), true);
    assert_eq!(shown_pattern_rows(&mut kb, "krbx3c.seed(?x: krbx3c.Colour)"), [red.clone()]);
    assert_eq!(shown_pattern_rows(&mut kb, "krbx3c.seed(?x)"), [red, ("7".to_string(), true)]);
}

/// A RULE TAKES THE `SortDomainFill` OF EACH TYPE VARIABLE OF ITS HEAD, with no line written (060 §7):
/// `?y` of `boxes` gets the values of the `E` that its caller fixes. It passes with
/// `take_fills_of_head_type_variables` out, for the goal `any(?y)` asks for the same; the refusals of
/// `wi_c0gk0_requirement_on_a_sort_test` fail then. CONTROL: a goal that fixes no `E` is refused.
#[test]
fn a_body_variable_at_a_type_parameter_gets_the_callers_values() {
    let rules = "  rule any[E](?y: E) :- true
  rule boxes[E](?x: Box[E]) :- any(?y), ?x <=> box(v: ?y)
  rule colours(?x: Box[Colour]) :- boxes(?x)";
    all_answer(rules, &[("colours(?x)", &["box(v: red)", "box(v: green)", "box(v: blue)"])]);
    let errors = load_errors_of(&program(&format!("{rules}\n  rule none(1) :- boxes(?x)")));
    assert_refused_naming(&errors, &["nothing fixes `boxes`'s type parameter `E`"], "no `E`");
}

/// A `fill` GOAL THAT THE PROGRAM WRITES is for the way that it stands on: in one side of `|`, or
/// under `not`, it leaves the other ways to the added one. Fails with [each way]: the first two rules
/// give an answer with a variable in it. CONTROL: one in both sides, or beside them, is enough.
#[test]
fn a_written_fill_goal_counts_where_it_runs() {
    let fill = "SortDomainFill[Colour].fill(?c)";
    all_answer(
        &format!(
            "  fact raw(1)
  rule inOne(?l: List[Colour]) :- ?l <=> [?c], ({fill} & isRed(?c) | colour(?c))
  rule underNot(?l: List[Colour]) :- ?l <=> [?c], not({fill} & isRed(?c) & raw(9)), colour(?c)
  rule inBoth(?l: List[Colour]) :- ?l <=> [?c], ({fill} & isRed(?c) | {fill} & colour(?c))
  rule beside(?l: List[Colour]) :- ?l <=> [?c], {fill}, (isRed(?c) | colour(?c))"
        ),
        &[
            ("inOne(?l)", &["[red]", "[green]", "[blue]"]),
            ("underNot(?l)", &["[red]", "[green]", "[blue]"]),
            ("inBoth(?l)", &["[red]", "[green]", "[blue]"]),
            ("beside(?l)", &["[red]", "[green]", "[blue]"]),
        ],
    );
}

/// AN UNTYPED GOAL UNDER `forall` is tested in each run of the quantifier's body, with new variables
/// each time. Fails with [each run]: the second run stops the program. A part with no value gets
/// its values in the first run, and the later ones read them.
#[test]
fn an_untyped_goal_under_a_quantifier_is_tested_in_each_run() {
    all_answer(
        "  fact likes(red, 1)
  fact likes(red, 2)
  fact likes(green, 1)
  fact likes(7, 1)
  fact likes(7, 2)
  fact pairs([?, ?])
  rule likesAll(?c: Colour) :- (forall ?n in [1, 2]: likes(?c, ?n))
  rule twice(?l: List[Bool]) :- (forall ?n in [1, 2]: pairs(?l))
  rule nested(?c: Colour) :- (forall ?n in [1, 2]: (forall ?m in [1, 2]: likes(?c, ?m)))",
        &[
            ("likesAll(?c)", &["red"]),
            ("likesAll(krbx3c.Colour.red)", &["red"]),
            ("likesAll(krbx3c.Colour.green)", &[]),
            ("twice(?l)", &["[true, true]", "[true, false]", "[false, true]", "[false, false]"]),
            ("nested(?c)", &["red"]),
        ],
    );
}

/// "A CUT KEEPS THE FIRST ANSWER of the goals written before it" (proposal 060 §3), with its values:
/// a part that an untyped goal leaves without a value gets it in front of the cut, also where the
/// cut stands in a side of `|`. Fails with [cut]: each rule gives `[true]` and `[false]`. CONTROL:
/// with no cut both come.
#[test]
fn a_cut_keeps_one_value_of_an_open_part() {
    all_answer(
        "  fact one([?])
  rule first(?l: List[Bool]) :- one(?l), !
  rule inSide(?l: List[Bool]) :- one(?l), (anyBool(true) & anthill.kernel.cut() | isOne(?l))
  rule all(?l: List[Bool]) :- one(?l)",
        &[("first(?l)", &["[true]"]), ("inSide(?l)", &["[true]"]), ("all(?l)", &["[true]", "[false]"])],
    );
}

/// A READ OF THE STORED ROWS IS NO QUERY: `read_facts_resolved` gives one row for a fact that leaves
/// a field out, with a variable in the field, which the reader judges. Fails where the read keeps
/// the `fill` goals of a query (`TypedQuery::as_asked`): the fact with no `String` is no row, and the
/// one with no `Bool` is two. CONTROL: the query of a program gives the values.
#[test]
fn a_read_of_the_rows_keeps_a_field_with_no_value() {
    let body = "  entity setting(name: String, on: Bool)\n  fact setting(name: \"a\")\n  fact setting(on: true)\n  \
                rule values(?on: Bool) :- setting(name: \"a\", on: ?on)";
    let mut kb = load_kb_with(&program(body));
    let setting = kb.try_resolve_symbol("krbx3c.setting").expect("the entity");
    let rows = kb.read_facts_resolved(setting, &[]).expect("the rows");
    let mut shown: Vec<String> = rows.iter().map(|row| show_value(&kb, row)).collect();
    shown.sort();
    assert_eq!(shown.len(), 2, "{shown:?}");
    assert!(shown.iter().all(|row| row.contains('?')), "{shown:?}");
    let listed = run(&mut kb, "values(?on)").0;
    assert_eq!(listed.len(), 2, "{listed:?}");
}
