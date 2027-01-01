//! WI-20261221-KRBX3 — A GOAL THAT PASSES ONE VARIABLE TWICE. Over `rule two(?x, ?y) :- true` the
//! goal `two(?a, ?a)`, where `?a` has no value, makes the rule's `?x` and `?y` one variable, and
//! has the one answer that `two(?a, ?b)` has. Before, the match of a goal with a rule's head bound
//! the goal's variables alone: the rule's `?x` and `?y` were two things that differ, the rule was
//! left out, and the goal had no answer and no error.
//!
//! BACKED OUT, each part alone (the results are at the tests):
//!
//! * [bind] a variable of the head is bound to nothing;
//! * [open] what a variable of the head was bound to is not read through the other ones;
//! * [left] the same, for a fact that leaves a field out;
//! * [cycle] a variable met again inside its own binding is followed.

use crate::common::{load_kb_with, run_time_goal, show_value};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term_view::{TermView, ViewHead};

const PROGRAM: &str = "namespace krbx3t
  import anthill.prelude.{Int64}
  sort N
    entity z
    entity s(p: N)
  end
  sort B
    entity bx(l: Int64, m: Int64)
  end

  rule two(?x, ?y) :- true
  rule valueFirst(?x) :- ?x <=> 5, two(?x, ?x)
  rule valueLater(?x) :- two(?x, ?x), ?x <=> 5
  rule parts(?x: N) :- two(s(?x), s(?x)), ?x <=> z

  rule same(?x, ?y) :- ?x <=> 5, ?y <=> 5
  rule sameV(?x) :- same(?x, ?x)
  rule differ(?x, ?y) :- ?x <=> 5, ?y <=> 6
  rule differV(?x) :- differ(?x, ?x)
  rule third(?x, ?y, ?z) :- ?z <=> 7
  rule thirdV(?x) :- third(?x, ?x, ?x)

  rule typed(?x: N, ?y: N) :- true
  rule typedV(?x: N) :- typed(?x, ?x), ?x <=> z

  rule valueR(?x, 42) :- true
  rule valueRV(?x) :- valueR(?x, ?x)
  rule valueL(42, ?x) :- true
  rule valueLV(?x) :- valueL(?x, ?x)

  rule mid(?a, ?b, ?b, ?c) :- ?c <=> 3
  rule midV(?x, ?y) :- mid(?x, ?y, ?x, ?y)
  rule ends(?u, ?v, ?v) :- true
  rule endsV(?x) :- ends(?x, ?x, 5)
  rule endsB(?x, ?y: Int64) :- ends(?x, ?x, bx(?y, 2)), ?y <=> 1
  rule boxed(bx(?u, ?v), ?v, ?u) :- true
  rule boxedV(?x, ?y) :- boxed(?x, ?y, ?y), ?y <=> 3
  rule deep(s(?x), ?y) :- true
  rule deepV(?x) :- deep(?x, ?x), ?x <=> s(z)
  rule four(?a, ?b, ?c, ?d) :- ?d <=> 1
  rule fourV(?x, ?y) :- four(?x, ?y, ?y, ?x), ?y <=> 2

  rule within(?x, s(?x)) :- true
  rule withinV(?x) :- within(?x, ?x)
  rule within3(?v, ?v, ?w) :- true
  rule within3V(?q: N) :- within3(s(?q), ?q, ?q)
  rule within6(?v, ?v, ?w, ?w, ?x, ?x) :- true
  rule within6V(?q: N, ?r: N) :- within6(s(?q), ?q, s(?r), ?r, s(?q), s(?r))

  entity Two(a: B, b: B)
  fact Two(b: bx(l: 1))
  rule leftOut(?x: B, ?y: B) :-
    Two(a: ?x, b: ?x), Two(a: ?y, b: ?y), ?x <=> bx(1, 5), ?y <=> bx(1, 6)
end
";

/// Each query with its answers, the values of its arguments: `…` where one has none.
#[track_caller]
fn check(rows: &[(&str, &[&str])]) {
    let mut kb = load_kb_with(PROGRAM);
    let mut wrong = Vec::new();
    for (query, expected) in rows {
        let goal = run_time_goal(&mut kb, &format!("krbx3t.{query}"));
        let ViewHead::Functor { pos_arity, .. } = goal.head(&kb) else {
            panic!("`{query}` is no goal of a relation")
        };
        let columns: Vec<_> =
            (0..pos_arity).map(|i| goal.pos_arg(&kb, i).expect("an argument").to_value()).collect();
        let config = ResolveConfig { max_solutions: 5, ..ResolveConfig::default() };
        let (found, stats) = kb.resolve_with_stats(&[goal], &config).expect("the query is typed");
        assert!(stats.errors.is_empty(), "`{query}`, faults: {:?}", stats.errors);
        assert!(found.iter().all(|a| a.is_definite()), "`{query}`: an answer is conditional");
        let got: Vec<String> = found
            .iter()
            .map(|a| {
                let shown: Vec<String> = columns
                    .iter()
                    .map(|c| {
                        let v = kb.reify_value(c, &a.subst);
                        if v.index_var(&kb).is_some() { "…".into() } else { show_value(&kb, &v) }
                    })
                    .collect();
                shown.join(", ")
            })
            .collect();
        if got != *expected {
            wrong.push(format!("`{query}`: {got:?}, expected {expected:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Control: passes with [bind], [open] and [left] switched off. A variable that has a value, or that stands in
/// one part of the goal alone, needs none of them, and two values that differ are no answer.
#[test]
fn a_variable_with_a_value_and_two_variables_answer_as_before() {
    check(&[
        ("two(?a, ?b)", &["…, …"]),
        ("valueFirst(?a)", &["5"]),
        ("parts(?a)", &["z"]),
        ("differ(?a, ?b)", &["5, 6"]),
        ("differV(?a)", &[]),
        ("withinV(?a)", &[]),
        ("within3V(?a)", &[]),
    ]);
}

/// Fails with [bind]; the line `thirdV` with [open] too.
#[test]
fn two_variables_of_a_rule_are_one() {
    check(&[
        ("two(?a, ?a)", &["…, …"]),
        ("valueLater(?a)", &["5"]),
        ("sameV(?a)", &["5"]),
        ("thirdV(?a)", &["7"]),
        ("typedV(?a)", &["z"]),
    ]);
}

/// Fails with [bind]; the lines `endsV`, `endsB` and `midV` with [open] too.
#[test]
fn a_variable_of_a_rule_takes_the_other_parts_value() {
    check(&[
        ("valueRV(?a)", &["42"]),
        ("valueLV(?a)", &["42"]),
        ("deepV(?a)", &["s(p: z)"]),
        ("endsV(?a)", &["5"]),
        ("endsB(?a, ?b)", &["bx(l: 1, m: 2), 1"]),
        ("boxedV(?a, ?b)", &["bx(l: 3, m: 3), 3"]),
        ("midV(?a, ?b)", &["3, 3"]),
        ("fourV(?a, ?b)", &["1, 2"]),
    ]);
}

/// `Two(b: bx(l: 1))` leaves `a` and the `m` of `b` out. Each goal has its own `m`: `?x` and `?y`
/// take 5 and 6 there. Fails with [bind] and with [left].
#[test]
fn a_fact_that_leaves_a_field_out_gives_each_goal_its_own() {
    check(&[("leftOut(?a, ?b)", &["bx(l: 1, m: 5), bx(l: 1, m: 6)"])]);
}

/// `?q` would be `s(?q)`, and `?r` `s(?r)`: no value is that. The search ends with no answer; with
/// [cycle] it overflows the stack.
#[test]
fn a_variable_inside_its_own_value_has_no_answer() {
    check(&[("within6V(?a, ?b)", &[])]);
}
