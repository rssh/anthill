//! WI-20261221-KRBX3 stage S3 (proposal 077.1, `docs/design/077.1-check-and-open.md`) — `check` HAS
//! THREE PARAMETERS: `SortDomain[T].check(?x, ?rest, ?open)` tests `?x`, and gives in `?open` the
//! list `?rest` with each part of `?x` that has no value in front of it, in the order of the
//! fields, as a task that holds the part and the `SortDomain` of its type.
//! `SortDomain[T].check(?x, [], ?)` only tests.
//!
//! BACKED OUT, each part alone (the results are at the tests):
//!
//! * [order] the lists pass through the goals in the order they run, not in that of the fields;
//! * [unread] a `check` whose `?open` nothing reads builds its list all the same;
//! * [pattern] the two constructors of a task take no positional pattern, as the forms of the
//!   reflected syntax do;
//! * [arity] a goal with another number of arguments than the declaration has is not refused;
//! * [columns] the types that the declaration writes at its columns are not read at a goal.

use crate::common::{load_errors_of, load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

const SORTS: &str = "
  -- a second name of a variable, whose type the load does not find
  rule same(?a, ?a) :- true
  rule same(?a, ?b) :- ?a <=> \"no\", ?b <=> true
  fact vals(1, \"a\")
  fact vals(2, [1, 2])
  sort Colour
    entity red
    entity green
  end
  sort Three[A]
    entity three(a: A, c: Colour, n: Int64)
  end
  sort Tree
    entity leaf(c: Colour)
    entity node(l: Tree, r: Tree)
  end
  -- its `check` is written by hand, with a goal at itself
  sort Nat
    entity z
    entity s(n: Nat)
    provides SortDomainFill[Nat] where
      rule fill(z) :- true
      rule fill(s(?n)) :- fill(?n)
    end
    provides SortDomain[Nat] where
      rule check(z, ?rest, ?rest) :- true
      rule check(s(?n), ?rest, ?open) :- check(?n, ?rest, ?open)
    end
  end
  -- the same at a type parameter that its `check` asks nothing of
  sort Tagged[T]
    entity last
    entity more(n: Tagged[T])
    provides SortDomainFill[Tagged[T]] where
      rule fill(last) :- true
      rule fill(more(?n)) :- fill(?n)
    end
    provides SortDomain[Tagged[T]] where
      rule check(last, ?rest, ?rest) :- true
      rule check(more(?n), ?rest, ?open) :- check(?n, ?rest, ?open)
    end
  end
  -- its `fill` is written by hand with two ways, and the load makes its `check` from it
  sort Two
    entity two(x: Colour, y: Colour)
    provides SortDomainFill[Two] where
      rule fill(two(?x, ?y)) :- SortDomainFill[Colour].fill(?x) | ?x <=> red, SortDomainFill[Colour].fill(?y)
    end
  end
";

fn program(body: &str) -> String {
    format!(
        "namespace krbx3o\n  import anthill.prelude.{{List, Bool, Int64, String}}\n  \
         import anthill.prelude.List.{{cons, nil}}\n  \
         import anthill.reflect.SortDomainTask.{{sortDomainTask}}\n  \
         import anthill.reflect.SortDomainTaskValue.{{sortDomainTaskValue}}\n  \
         import anthill.reflect.{{SortDomain, SortDomainFill, SortDomainTask}}\n{SORTS}\n{body}\nend\n"
    )
}

/// The answers of `krbx3o.{relation}(?x)`, sorted, each with whether it is unconditional.
fn answers(kb: &mut KnowledgeBase, relation: &str) -> Vec<(String, bool)> {
    let goal = run_time_goal(kb, &format!("krbx3o.{relation}(?x)"));
    let x = goal.pos_arg(kb, 0).expect("the query has an argument").to_value();
    let (answers, stats) = kb
        .resolve_with_stats(&[goal], &ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("`{relation}` is refused: {refused}"));
    assert!(stats.errors.is_empty(), "`{relation}` faults: {:?}", stats.errors);
    assert!(!stats.truncated, "the search of `{relation}` is cut");
    let mut answers: Vec<(String, bool)> = answers
        .iter()
        .map(|a| {
            let v = kb.reify_value(&x, &a.subst);
            (show_value(kb, &v), a.is_definite())
        })
        .collect();
    answers.sort();
    answers
}

/// Each rule of `rules`, a relation with its body, has the unconditional answers beside it.
#[track_caller]
fn all_answer(rules: &[(&str, &str, &[&str])]) {
    all_answer_at("?x", rules);
}

/// [`all_answer`], the column of each rule written as `column`.
#[track_caller]
fn all_answer_at(column: &str, rules: &[(&str, &str, &[&str])]) {
    let body: String = rules.iter().map(|(name, body, _)| format!("  rule {name}({column}) :- {body}\n")).collect();
    let mut kb = load_kb_with(&program(&body));
    let wrong: Vec<String> = rules
        .iter()
        .filter_map(|(name, body, expected)| {
            let expected: Vec<(String, bool)> = expected.iter().map(|a| (a.to_string(), true)).collect();
            let got = answers(&mut kb, name);
            (got != expected).then(|| format!("{name}(?x) :- {body}\n  expected {expected:?}\n  got {got:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A value whose every part has a value leaves the list as it was; one that the type does not
/// admit has no answer. Passes with each of the parts backed out, by design: the control that the
/// test itself is the one it was.
#[test]
fn a_whole_value_adds_nothing() {
    all_answer(&[
        ("prim", "SortDomain[Bool].check(true, [], ?o), ?o <=> [], ?x <=> 1", &["1"]),
        ("list", "SortDomain[List[Bool]].check([true, false], [], ?o), ?o <=> [], ?x <=> 1", &["1"]),
        ("by_hand", "SortDomain[Nat].check(s(s(z)), [], ?o), ?o <=> [], ?x <=> 1", &["1"]),
        ("rest", "SortDomain[Nat].check(?a, [], ?r), SortDomain[Bool].check(true, ?r, ?o), ?o <=> [?], ?a <=> z, ?x <=> 1", &["1"]),
        ("other", "vals(1, ?v), SortDomain[Int64].check(?v, [], ?), ?x <=> 1", &[]),
        ("inside", "vals(2, ?v), SortDomain[List[Colour]].check(?v, [], ?), ?x <=> 1", &[]),
    ]);
}

/// Each part with no value is one task, whatever the type: a list, a sort with a type parameter, a
/// recursive sort, a `check` written by hand, one made from a `fill` with two ways, a tuple. The
/// parts get their values behind the goal, and the test that waited on each then holds.
/// Passes with each of the parts backed out, by design: it counts the tasks, and reads none.
#[test]
fn each_part_with_no_value_is_one_task() {
    all_answer(&[
        ("itself", "SortDomain[Colour].check(?a, [], ?o), ?o <=> [?], ?a <=> red, ?x <=> 1", &["1"]),
        ("list", "SortDomain[List[Colour]].check([?a, red, ?b], [], ?o), ?o <=> [?, ?], ?a <=> red, ?b <=> green, ?x <=> 2", &["2"]),
        ("three_fields", "SortDomain[Three[Bool]].check(three(?a, ?b, ?c), [], ?o), ?o <=> [?, ?, ?], ?a <=> true, ?b <=> green, ?c <=> 5, ?x <=> 3", &["3"]),
        ("tree", "SortDomain[Tree].check(node(?a, node(leaf(red), ?b)), [], ?o), ?o <=> [?, ?], ?a <=> leaf(red), ?b <=> leaf(green), ?x <=> 2", &["2"]),
        ("by_hand", "SortDomain[Nat].check(s(s(?a)), [], ?o), ?o <=> [?], ?a <=> z, ?x <=> 1", &["1"]),
        ("by_hand_at_a_parameter", "SortDomain[Tagged[Int64]].check(more(more(?a)), [], ?o), ?o <=> [?], ?a <=> last, ?x <=> 1", &["1"]),
        ("two_ways", "SortDomain[Two].check(two(?a, ?b), [], ?o), ?o <=> [?, ?], ?a <=> green, ?b <=> green, ?x <=> 2", &["2"]),
        ("tuple", "SortDomain[(a: Colour, b: Bool)].check((a: ?a, b: ?b), [], ?o), ?o <=> [?, ?], ?a <=> red, ?b <=> true, ?x <=> 2", &["2"]),
        // … and a value of another type refuses the answer.
        ("refused_later", "SortDomain[List[Colour]].check([?a, red], [], ?o), same(?a, ?b), ?b <=> 5, ?x <=> 1", &[]),
    ]);
}

/// The parts are listed in the order of the fields, in front of `?rest`. [order] fails it: the test
/// of a list asks the tail first. [pattern] fails it too, each task being read by a pattern.
#[test]
fn the_parts_are_in_the_order_of_the_fields() {
    let first = "?o <=> cons(sortDomainTask(sortDomainTaskValue(?, ?x)), ?)";
    let second = "?o <=> cons(?, cons(sortDomainTask(sortDomainTaskValue(?, ?x)), ?))";
    let list = "SortDomain[List[Colour]].check([?a, red, ?b], [], ?o)";
    let given = "?a <=> red, ?b <=> green";
    let tree = "SortDomain[Tree].check(node(leaf(?a), leaf(?b)), [], ?o)";
    let rest = "SortDomain[Colour].check(?b, [], ?r), SortDomain[Colour].check(?a, ?r, ?o)";
    all_answer_at("?x: Colour", &[
        ("list_first", &format!("{list}, {first}, {given}"), &["red"]),
        ("list_second", &format!("{list}, {second}, {given}"), &["green"]),
        ("tree_first", &format!("{tree}, {first}, {given}"), &["red"]),
        ("tree_second", &format!("{tree}, {second}, {given}"), &["green"]),
        ("rest_first", &format!("{rest}, {first}, {given}"), &["red"]),
        ("rest_second", &format!("{rest}, {second}, {given}"), &["green"]),
    ]);
}

/// A `check` whose list nothing reads is a test that a `not` can decide. [unread] fails it: the
/// `not` waits on the list's variable. In a rule with a type parameter too.
#[test]
fn a_test_alone_is_decided_under_a_not() {
    all_answer(&[
        ("not_of_it", "?x <=> 1, not(SortDomain[Colour].check(?x, [], ?))", &["1"]),
        ("not_of_one", "?x <=> red, not(SortDomain[Colour].check(?x, [], ?))", &[]),
        ("not_in_a_list", "?x <=> 1, not(SortDomain[List[Colour]].check([red, ?x], [], ?))", &["1"]),
    ]);
}

/// What the load refuses: a goal with one argument, as `check` had it, or with two; a list of
/// other values at `?rest` and at `?open`; a rule of a block with one column. [arity] fails the
/// first two, [columns] the next two. The last passes with each part backed out, by design.
#[test]
fn the_load_refuses_another_form() {
    for (body, expected) in [
        ("  rule q(?v) :- SortDomain[Bool].check(?v)", ["expected 3 arguments", "SortDomain[…].check(?x, [], ?)"]),
        ("  rule q(?v) :- SortDomain[Bool].check(?v, ?)", ["expected 3 arguments", "got 2"]),
        ("  rule q(?v) :- SortDomain[Bool].check(?v, [1], ?)", ["expected SortDomainTask", "got Int64"]),
        (
            "  rule q(?v) :- SortDomain[Bool].check(?v, [], ?o), ?o <=> [1]",
            ["expected List[T = SortDomainTask]", "got List[T = Int64]"],
        ),
        (
            "  sort Lo\n    entity lo\n    provides SortDomainFill[Lo] where\n      rule fill(lo) :- true\n    end\n    \
             provides SortDomain[Lo] where\n      rule check(lo) :- true\n    end\n  end",
            ["check", "3"],
        ),
    ] {
        let errors = load_errors_of(&program(body));
        assert!(
            errors.iter().any(|e| expected.iter().all(|part| e.contains(part))),
            "{body}\nexpected an error with {expected:?}, got {errors:#?}"
        );
    }
}

/// A rule that a SORT declares may write the types of its columns, and a goal is held to them:
/// [columns] fails this one. Such a declaration with a rule of the same name beside it is refused,
/// and so are a type inside a pattern and a second declaration with other types, which loaded
/// before each had its refusal.
#[test]
fn a_sort_declares_the_types_of_a_rule() {
    const NAMED: &str = "  sort Named[T]
    rule named(?v: T, ?n: String)
  end
  sort Letter
    entity a
    provides Named[Letter] where
      rule named(a, \"r\") :- true
    end
  end
";
    let good = format!("{NAMED}  rule q(?x: String) :- Named[Letter].named(a, ?x)\n");
    let mut kb = load_kb_with(&program(&good));
    assert_eq!(answers(&mut kb, "q"), [("\"r\"".to_string(), true)]);

    let errors = load_errors_of(&program(&format!("{NAMED}  rule q(?x) :- Named[Letter].named(?x, 5)\n")));
    assert!(
        errors.iter().any(|e| e.contains("expected String, got Int64")),
        "a number at the column that the declaration types `String`: {errors:#?}"
    );

    let beside = "  sort Own[T]
    rule named(?v: T, ?n: String)
    rule named(?v, ?n) :- ?n <=> \"a\"
  end
";
    let errors = load_errors_of(&program(beside));
    assert!(
        errors.iter().any(|e| e.contains("writes the type of a column")),
        "a typed declaration with a rule beside it: {errors:#?}"
    );

    for (rules, expected) in [
        ("rule named(?v: T, cons(?n: String, ?))", "written inside a pattern"),
        ("rule named(?v: T, ?n: String)\n    rule named(?v: T, ?n: Int64)", "writes other types"),
    ] {
        let errors = load_errors_of(&program(&format!("  sort Own[T]\n    {rules}\n  end\n")));
        assert!(errors.iter().any(|e| e.contains(expected)), "{rules}: {errors:#?}");
    }
    let twice = "  sort Own[T]\n    rule named(?v: T, ?n: String)\n    rule named(?v: T, ?n: String)\n  end\n";
    load_kb_with(&program(twice));
}
