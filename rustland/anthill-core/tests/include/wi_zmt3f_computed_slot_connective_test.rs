//! WI-20261127-ZMT3F — a goal connective in a rule body's COMPUTED slot is the `Bool` op.
//!
//! `docs/kernel-language.md` §6.6, *A COMPUTED slot is a value expression* (decided with the
//! user 2026-11-28). A rule body and a query evaluate the operands of a comparison (`=`, `!=`,
//! `<=>`, `===`, `<` …) and an equation's replacement; inside either, an argument of an
//! operation's call (a method call's included) is computed too, and a construction's field
//! takes the reading of the slot it stands in. There `not` / `!`, `or` / `|` and `and` /
//! `&` are `Bool.not` / `Bool.or` / `Bool.and`, as in an operation body. A predicate's argument
//! is data, and keeps the reified goal; so does a field declared `Term`.
//!
//! ## MEASURED before the change (the CLI on d16c5ce60)
//!
//! | rule | before | after |
//! |---|---|---|
//! | `not(true) = false` | conditional, residual `eq(not(true), false)` | true |
//! | `?r <=> not(true)` | `?r` unbound, residual `unify(?_, not(true))` | `false` |
//! | `not(true) === false` | conditional, residual `struct_eq(not(true), false)` | true |
//! | `or(not(?p), not(?r)) = true` over `b(v: ?p), b(v: ?r)` | four conditional rows | the models |
//! | `!true = false`, `not(true) != true` | conditional | true |
//! | `(true \| false) = true`, `(true & false) = false` | refused, "`or` is a member of sort Bool" | true |
//! | `?r <=> id(not(true))`, `?r <=> true.and(not(true))` | conditional | `false` |
//! | `?r <=> some(not(true))` | `some(value: not(true))`, the goal as data | `some(value: false)` |
//! | `myneg(true) = false` over `myneg(?x) <=> not(?x) @[simp]` | conditional | true |
//! | `term_to_string(not(true))` | `?r` unbound, residual | `"false"` |
//! | query `not(true) = false` | conditional | definite |
//!
//! NOT MOVED, by the rule's own terms: an operation's GOAL keeps its arguments as data
//! (`KnowledgeBase::computes_its_arguments`), since at load it may be a relation its facts
//! define. `known(not(true))` beside `operation known(g: Term) -> Bool` and `fact
//! known(not(true))` answered NOTHING when every operation's goal arguments were computed —
//! the `clause_defined` control below. So `:- id(not(false))` over a bodied `id` is still the
//! residual `eq(id(not(false)), true)`; written `id(not(false)) = true` it answers.
//!
//! ## What fails when the change is backed out — MEASURED
//!
//! Backed out = `Loader::computed_slot_boolean` and the query walk's redirect each made to
//! return the symbol it was given (the flag still threads; nothing reads it).
//!
//! FAIL with both out: `the_tickets_rows_answer_definitely`, `the_operator_spellings_answer`,
//! `every_computed_slot_reads_the_value_op` (each first row conditional),
//! `a_term_parameter_is_an_argument_like_any_other`, and `a_query_reads_the_value_op`
//! (`(0, 1)`). With the query's redirect alone out, only the last. With every operation's
//! goal arguments computed (the first cut), `a_data_slot_and_a_quoted_field_keep_the_reified_goal`
//! fails at `clause_defined`.
//! `|` and `&` are in a fixture of their own ([`OPERATOR_SRC`]) because they were refused at
//! load: in the shared one, a back-out failed every test, the controls included.
//! PASS EITHER WAY BY DESIGN — the controls: `a_goal_position_keeps_negation_as_failure`,
//! `a_data_slot_and_a_quoted_field_keep_the_reified_goal` (the P9Y67 row: redirecting a
//! predicate's argument made `holds(not(true))` stop matching its fact),
//! `the_value_spellings_that_always_worked_are_unchanged`.

use crate::common::{load_kb_with, pattern_answer_counts, shown_rows};
use anthill_core::kb::KnowledgeBase;

const SRC: &str = r#"
namespace zmt3f
  import anthill.prelude.Bool.{or, and}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{Term, term_to_string, quoted}
  sort W
    entity Witness(goal: Term)
  end
  fact b(v: true)
  fact b(v: false)
  fact holds(g: not(true))
  fact p(n: 1)
  operation id(x: Bool) -> Bool = x
  operation o1() -> Bool = not(true)
  operation known(g: Term) -> Bool
  fact known(not(true))
  rule myneg(?x) <=> not(?x) @[simp]

  rule row1(?k) :- not(true) = false, ?k <=> 1
  rule row2(?r) :- ?r <=> not(true)
  rule row3(?k) :- not(true) === false, ?k <=> 1
  rule bv(?v: Bool) :- b(v: ?v)
  rule row4(?m: (Bool, Bool)) :- bv(?p), bv(?r), or(not(?p), not(?r)) = true, or(?p, ?r) = true,
                   ?m <=> (?p, ?r)

  rule bang(?k) :- !true = false, ?k <=> 1
  rule neq(?k) :- not(true) != true, ?k <=> 1

  rule call_arg(?r) :- ?r <=> id(not(true))
  rule method(?r) :- ?r <=> true.and(not(true))
  rule tuple(?r) :- ?r <=> (not(true), 1)
  rule field(?r) :- ?r <=> some(not(true))
  rule replacement(?k) :- myneg(true) = false, ?k <=> 1
  rule term_param(?r) :- ?r <=> term_to_string(not(true))

  rule naf(?k) :- not(p(n: 2)), ?k <=> 1
  rule naf_fails(?k) :- not(p(n: 1)), ?k <=> 1
  rule disj(?k) :- p(n: 2) | p(n: 1), ?k <=> 1
  rule data(?k) :- holds(g: not(true)), ?k <=> 1
  rule data_read(?g) :- holds(g: ?g)
  rule held_quote(?r) :- ?r <=> Witness(goal: quoted(term: not(true)))
  rule term_field(?r) :- ?r <=> Witness(goal: not(true))
  rule clause_defined(?k) :- known(not(true)), ?k <=> 1

  rule qualified(?k) :- anthill.prelude.Bool.not(true) = false, ?k <=> 1
  rule op_body(?r) :- ?r <=> o1()
  rule bool_or(?k) :- or(true, false) = true, ?k <=> 1
  rule bool_and(?k) :- and(true, false) = false, ?k <=> 1
end
"#;

/// `|` and `&` in a computed slot were REFUSED at load ("`or` is a member of sort Bool, not in
/// scope as a bare name here"), so they have a fixture of their own: in [`SRC`] they would
/// fail every control with the change backed out, and the controls would measure nothing.
const OPERATOR_SRC: &str = r#"
namespace zmt3f.ops
  rule bar(?k) :- (true | false) = true, ?k <=> 1
  rule amp(?k) :- (true & false) = false, ?k <=> 1
end
"#;

fn kb() -> KnowledgeBase {
    load_kb_with(SRC)
}

/// Every answer of `zmt3f.<rule>`, rendered, each asserted DEFINITE — the defect answered
/// one row that was conditional, so a count alone would have called it a success.
fn definite(kb: &mut KnowledgeBase, rule: &str) -> Vec<String> {
    let rows = shown_rows(kb, &format!("zmt3f.{rule}"));
    for (row, is_definite) in &rows {
        assert!(*is_definite, "`{rule}` answered `{row}` CONDITIONALLY: {rows:?}");
    }
    rows.into_iter().map(|(row, _)| row).collect()
}

#[test]
fn the_tickets_rows_answer_definitely() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "row1"), ["1"], "`not(true) = false`");
    assert_eq!(definite(&mut kb, "row2"), ["false"], "`?r <=> not(true)`");
    assert_eq!(definite(&mut kb, "row3"), ["1"], "`not(true) === false`");
    let mut models = definite(&mut kb, "row4");
    models.sort();
    assert_eq!(
        models,
        ["(false, true)", "(true, false)"],
        "tiny-sat over `Bool` written with `not`: its two models, each definite"
    );
}

#[test]
fn the_operator_spellings_answer() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "bang"), ["1"], "`!true = false`");
    assert_eq!(definite(&mut kb, "neq"), ["1"], "`not(true) != true`");
    let mut ops = load_kb_with(OPERATOR_SRC);
    assert_eq!(definite(&mut ops, "ops.bar"), ["1"], "`(true | false) = true` — refused before");
    assert_eq!(definite(&mut ops, "ops.amp"), ["1"], "`(true & false) = false` — refused before");
}

#[test]
fn every_computed_slot_reads_the_value_op() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "call_arg"), ["false"], "`?r <=> id(not(true))`");
    assert_eq!(definite(&mut kb, "method"), ["false"], "a method call's argument");
    assert_eq!(definite(&mut kb, "tuple"), ["(false, 1)"], "a tuple's component");
    assert_eq!(
        definite(&mut kb, "field"),
        ["some(value: false)"],
        "a construction's field takes the slot it stands in"
    );
    assert_eq!(
        definite(&mut kb, "replacement"),
        ["1"],
        "an equation's replacement is computed: `myneg(true)` fires to `Bool.not(true)`"
    );
}

/// An argument at a `Term`-typed parameter is evaluated in a rule body today, quote or not
/// (`term_to_string(id(true))` is `"true"`), so the connective there is the value op too.
/// INTERIM: proposal 068 §1.3 makes such a parameter a quote, and when it is built this row
/// answers `"not(true)"` and is to be rewritten with it, not read as a regression.
#[test]
fn a_term_parameter_is_an_argument_like_any_other() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "term_param"), ["\"false\""]);
}

#[test]
fn a_query_reads_the_value_op() {
    let mut kb = kb();
    assert_eq!(pattern_answer_counts(&mut kb, "not(true) = false"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "!true != true"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "?x <=> (not(true), 1)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "zmt3f.id(not(true)) = false"), (1, 1));
}

/// CONTROL, passes either way: a goal position keeps the primitives.
#[test]
fn a_goal_position_keeps_negation_as_failure() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "naf"), ["1"], "`not(p(n: 2))` succeeds: no such fact");
    assert!(definite(&mut kb, "naf_fails").is_empty(), "`not(p(n: 1))` fails: the fact holds");
    assert_eq!(definite(&mut kb, "disj"), ["1"], "`p(n: 2) | p(n: 1)` is disjunction");
    assert_eq!(pattern_answer_counts(&mut kb, "not(zmt3f.p(n: 2))"), (1, 1));
}

/// CONTROL, passes either way: a predicate's argument is data, and so is a quoted field.
#[test]
fn a_data_slot_and_a_quoted_field_keep_the_reified_goal() {
    let mut kb = kb();
    assert_eq!(
        definite(&mut kb, "data"),
        ["1"],
        "`holds(g: not(true))` matches the fact holding the same term (WI-20260825-P9Y67)"
    );
    assert_eq!(definite(&mut kb, "data_read"), ["not(true)"], "the fact holds the reified goal");
    assert_eq!(
        definite(&mut kb, "held_quote"),
        ["Witness(goal: quoted(term: not(true)))"],
        "a quote holds the reified goal as written"
    );
    // A field declared `Term` is no quote of its own since WI-20261128-XFD17 (proposal 068
    // §1.3): in a computed slot its `not` is `Bool.not`, as any field's. Backed out (the field
    // quoting again), this row is `Witness(goal: not(true))`.
    assert_eq!(definite(&mut kb, "term_field"), ["Witness(goal: false)"]);
    assert_eq!(
        definite(&mut kb, "clause_defined"),
        ["1"],
        "an operation's GOAL may be a relation its facts define: its argument is data"
    );
}

/// CONTROL, passes either way: the spellings the ticket's controls named.
#[test]
fn the_value_spellings_that_always_worked_are_unchanged() {
    let mut kb = kb();
    assert_eq!(definite(&mut kb, "qualified"), ["1"], "`anthill.prelude.Bool.not(true) = false`");
    assert_eq!(definite(&mut kb, "op_body"), ["false"], "an operation body's `not(true)`");
    assert_eq!(definite(&mut kb, "bool_or"), ["1"], "an imported `or` in a rule body");
    assert_eq!(definite(&mut kb, "bool_and"), ["1"], "an imported `and` in a rule body");
}
