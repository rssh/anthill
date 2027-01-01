//! WI-20261202-KDHQQ — a quantified constraint does not read a branch NO ANSWER SETTLED as
//! holding.
//!
//! The guards (`eval_count_guard`, `eval_forall_guard`, `eval_negation_guard`) resolve with
//! `Residuals::DropAndRecord`: a branch that ends with goals left undischarged is not a definite
//! answer, so the search DROPS it — and a guard then read the short result as a verdict.
//! A `no` constraint counted zero witnesses and held over a witness that was never refuted,
//! only undecided. Three shapes load clean before this change, each from a different
//! producer of the undecided goal: a carrier `eq` declared and defined by nothing
//! (`PredicateProof::Undefined`, a plain delay), a call no implementation runs
//! (`UnknownCause::Unreduced`), and a goal waiting on a variable nothing binds (a flounder).
//! The search now keeps the first branch it dropped (`ResolveStats::dropped_residual`), and a
//! guard reads it as it reads truncation: the constraint is UNDECIDABLE, and the load blocks
//! naming the goals the branch left (kernel-language §8.4; user decision 2026-12-02 — the
//! guard reads the residual, rather than each producer turning its delay into a fault).
//!
//! ## Back-out
//!
//! MEASURED with the guards reading `stats.truncated` alone again (`guard_search_incomplete`;
//! the dropped residual still recorded, never read): every `*_is_undecidable` row fails — each
//! fixture loads clean — and so does
//! `wi_9wvt7_review6_test::a_caught_account_is_read_and_raised_again_is_the_runtimes`, whose
//! constraint over a goal with no answer loaded. The two `a_definite_witness_*` rows and
//! `a_decided_constraint_*` pass either way, by design: they pin that a dropped branch does not
//! unmake a verdict a definite answer, or a complete search with nothing dropped, already
//! decided.
//!
//! MEASURED, the review fix alone backed out — an undecided `not(P)` with goals after it
//! dropped and recorded at once, as `Residuals::Drop` drops it: only
//! `a_branch_a_later_goal_refutes_is_not_left_undecided` fails.
//!
//! MEASURED, `forall` evaluated as one search again (`no ?x: condition, not(body)`): the three
//! `a_forall_over_a_field_*` / `a_forall_whose_condition_*` rows fail — the owner constraints
//! are undecidable, the open-variable one undecidable for the wrong reason. With the
//! open-variable check alone off (every body variable read as existential): only
//! `a_forall_whose_condition_leaves_a_shared_variable_open_is_undecidable` fails. With an
//! empty condition's body variables read as existential (the bare binder): only
//! `a_forall_with_no_condition_is_undecidable_over_a_variable` fails.

fn undecidable(src: &str) -> String {
    let errs = crate::common::load_errors_of(src);
    let joined = errs.join("\n");
    assert!(
        joined.contains("is not decided") && joined.contains("undecidable"),
        "the constraint must be reported UNDECIDABLE, not read as holding; got:\n{joined}"
    );
    joined
}

/// The ticket's fixture: a carrier `eq` provided and declared, defined by nothing.
fn undefined_eq(constraint: &str, rules: &str) -> String {
    format!(
        r#"
namespace kdhqq.ueq
  import anthill.prelude.{{Bool, PartialEq}}
  import anthill.kernel.{{not}}

  sort Color
    entity red
    entity blue
  end

  sort ColorEq
    provides PartialEq[T = Color]
    operation eq(a: Color, b: Color) -> Bool
{rules}
  end

  fact col(red)

  {constraint}
end
"#
    )
}

#[test]
fn a_no_constraint_over_an_undefined_eq_is_undecidable() {
    let msg = undecidable(&undefined_eq(
        "constraint d: no ?x: col(?x: Color) -: PartialEq.eq(?x, ?x)",
        "",
    ));
    assert!(
        msg.contains("'d'") && msg.contains("eq(red, red)"),
        "the report names the constraint and the goal its search left undecided — the goal \
         under the branch's bindings, not `?x`; got:\n{msg}"
    );
}

#[test]
fn a_forall_constraint_over_an_undefined_eq_is_undecidable() {
    // The body `eq(red, red)` is asked for one answer for the binding `red`, and its search drops
    // the branch the undefined `eq` leaves undecided.
    undecidable(&undefined_eq(
        "constraint f: forall ?x: col(?x: Color) -: PartialEq.eq(?x, ?x)",
        "",
    ));
}

/// Fails under 077 S3.5c's [Q] (a constraint's guard runs its goals untyped, lowered as before);
/// the design doc's "S3.5c — built" has the table.
#[test]
fn a_branch_a_later_goal_refutes_is_not_left_undecided() {
    // `not(eq(red, red))` is undecided, and `isBlue(red)` after it is FALSE: the branch is
    // refuted, there is no witness, and the constraint holds. A search that dropped the branch
    // at the undecided `not` — the later goal unrun — recorded it as undecided and refused the
    // load (found by `/code-review`, measured); the goal now waits behind the tail, and the
    // tail's failure refutes the branch. Both orders, written in the constraint and through a
    // rule, so the verdict does not follow the order of the goals.
    for body in [
        "not(PartialEq.eq(?x, ?x)), isBlue(?x)",
        "isBlue(?x), not(PartialEq.eq(?x, ?x))",
        "odd(?x)",
    ] {
        crate::common::load_kb_with(&undefined_eq(
            &format!(
                "fact isBlue(blue)\n  rule odd(?x: Color) :- col(?x), not(PartialEq.eq(?x, ?x)), isBlue(?x)\n  \
                 constraint t: no ?x: col(?x: Color) -: {body}"
            ),
            "",
        ));
    }
}

/// Fails under 077 S3.5c's [Q] (a constraint's guard runs its goals untyped, lowered as before);
/// the design doc's "S3.5c — built" has the table.
#[test]
fn a_decided_constraint_over_a_defined_eq_is_reported_as_before() {
    // CONTROL (the ticket's): the same program with the `eq` defined. Violated, as at HEAD.
    let errs = crate::common::load_errors_of(&undefined_eq(
        "constraint d: no ?x: col(?x: Color) -: PartialEq.eq(?x, ?x)",
        "    rule eq(?a, ?a) :- true",
    ));
    let joined = errs.join("\n");
    assert!(
        joined.contains("integrity constraint 'd' is violated"),
        "a decided witness is a violation; got:\n{joined}"
    );
    // And a constraint the defined `eq` refutes everywhere still holds: nothing is dropped.
    crate::common::load_kb_with(&undefined_eq(
        "constraint e: no ?x: col(?x: Color) -: PartialEq.eq(?x, blue)",
        "    rule eq(?a, ?a) :- true",
    ));
}

#[test]
fn a_constraint_over_a_call_no_implementation_runs_is_undecidable() {
    // K4JGC's shape: a spec nothing provides, so `Bag.add(…)` is a call that will never run
    // and `=` over it answers `Unknown { Unreduced }` — which, unlike a fault, does not mark
    // the search truncated.
    let msg = undecidable(
        r#"
namespace kdhqq.unreduced
  import anthill.prelude.{Int64, Bool, PartialEq, Eq}

  sort Bag
    sort T = ?
    requires Eq[T]
    provides PartialEq[T = Self, eq = sameBag]
    operation empty() -> Self
    operation add(b: Self, x: T) -> Self
    operation sameBag(a: Self, b: Self) -> Bool
  end

  sort P
    entity num(n: Int64)
  end
  fact num(n: 2)

  constraint u: no ?x: num(n: ?x) -: Bag.add(Bag[T = Int64].empty(), ?x) = Bag.add(Bag[T = Int64].empty(), ?x)
end
"#,
    );
    assert!(
        msg.contains("no implementation runs"),
        "the report says WHY the goal has no answer where the search recorded it; got:\n{msg}"
    );
}

#[test]
fn a_constraint_whose_body_flounders_is_undecidable() {
    // `?y` is bound by nothing: `gt(2, ?y)` waits for ever, and the branch is dropped.
    undecidable(
        r#"
namespace kdhqq.flounder
  import anthill.prelude.{Int64, Bool, PartialOrd}

  sort P
    entity num(n: Int64)
  end
  fact num(n: 2)

  constraint f: no ?x: num(n: ?x) -: anthill.reflect.SortDomainFill[Int64].fill(?y), PartialOrd.gt(?x, ?y)
end
"#,
    );
}

/// A value at `Term` may have no order, so the comparison is refused at load (proposal 060 §3), and
/// was undecidable before. Narrowed, the constraint is decided: `"a"` is no `Int64`, and `2` is above 1.
#[test]
fn a_comparison_of_a_value_at_term_is_refused_at_load() {
    let program = |fact: &str, goals: &str| {
        format!(
            r#"
namespace kdhqq.noorder
  import anthill.prelude.{{Int64, String, Bool, PartialOrd}}
  import anthill.reflect.{{SortDomain, Term}}
  entity holder(v: Term)
  fact holder(v: {fact})
  constraint o: no ?x: {goals}
end
"#
        )
    };
    let errors = crate::common::load_errors_of(&program("\"a\"", "holder(v: ?x) -: PartialOrd.gt(?x, 1)"));
    assert!(errors.len() == 1 && errors[0].contains("comes from the field `holder.v`, which is at `Term`"), "{errors:#?}");
    let narrowed = "holder(v: ?x), SortDomain[Int64].narrowAndFill(?x, ?y) -: PartialOrd.gt(?y, 1)";
    assert_eq!(crate::common::load_errors_of(&program("\"a\"", narrowed)), Vec::<String>::new());
    let errors = crate::common::load_errors_of(&program("2", narrowed));
    assert!(errors.len() == 1 && errors[0].contains("'o'"), "{errors:#?}");
}

/// Two clauses for `big`: one decides, one waits on `?y` for ever. Every `num` yields a
/// dropped branch through the second; `num(n: 2)` is also a DEFINITE answer through the first.
const MIXED: &str = r#"
namespace kdhqq.mixed
  import anthill.reflect.{SortDomainFill}
  import anthill.prelude.{Int64, Bool, PartialOrd}

  sort P
    entity num(n: Int64)
  end
  fact num(n: 2)

  rule big(?x: Int64) :- num(n: ?x), PartialOrd.gt(?x, 1)
  rule big(?x: Int64) :- num(n: ?x), SortDomainFill[Int64].fill(?y), PartialOrd.gt(?x, ?y)

  CONSTRAINT
end
"#;

#[test]
fn a_definite_witness_violates_a_no_constraint_whatever_was_dropped() {
    // Passes either way, by design: the count is already over `no`'s bound, and a dropped
    // branch could only add to it.
    let errs = crate::common::load_errors_of(
        &MIXED.replace("CONSTRAINT", "constraint n: no ?x: num(n: ?x) -: big(?x)"),
    );
    let joined = errs.join("\n");
    assert!(
        joined.contains("integrity constraint 'n' is violated"),
        "a definite witness decides `no`; got:\n{joined}"
    );
}

#[test]
fn a_definite_witness_satisfies_a_some_constraint_whatever_was_dropped() {
    // Passes either way, by design: `some` holds at one definite answer, and a dropped branch
    // cannot take it back.
    crate::common::load_kb_with(
        &MIXED.replace("CONSTRAINT", "constraint s: some ?x: num(n: ?x) -: big(?x)"),
    );
}

/// `owner` has a field the condition does not bind: in `forall ?x: item(n: ?x) -: owner(n: ?x)`
/// the omitted `o` is the body's own variable, existential as a Horn body's is (§6.2: the body
/// holds for every selected binding). `forall` was evaluated as `no ?x: item, not(owner)`, and
/// negation-as-failure waits for `o` to be bound, which nothing does: the branch was dropped,
/// so before this change the constraint HELD whether or not the owner existed, and with dropped
/// branches read as undecided it refused to load though it held (found by `/code-review`,
/// measured). It is now two searches — each selected binding put into the body, which is asked
/// for one definite answer.
fn owners(facts: &str, constraint: &str) -> String {
    format!(
        r#"
namespace kdhqq.owners
  import anthill.prelude.{{Int64}}

  sort P
    entity item(n: Int64)
    entity owner(n: Int64, o: Int64)
  end
{facts}
  {constraint}
end
"#
    )
}

#[test]
fn a_forall_over_a_field_the_condition_does_not_bind_holds_where_it_holds() {
    for constraint in [
        "constraint everyItemOwned: forall ?x: item(n: ?x) -: owner(n: ?x)",
        "constraint everyItemOwned: forall ?x: item(n: ?x) -: owner(n: ?x, o: ?o)",
    ] {
        crate::common::load_kb_with(&owners(
            "  fact item(n: 1)\n  fact owner(n: 1, o: 7)\n",
            constraint,
        ));
    }
}

#[test]
fn a_forall_over_a_field_the_condition_does_not_bind_is_violated_where_it_fails() {
    // The control the old shape could not give: item 2 has no owner, and nothing undecided
    // stands in the way — the body's search for `owner(n: 2, o: ?)` is complete and empty.
    let errs = crate::common::load_errors_of(&owners(
        "  fact item(n: 1)\n  fact item(n: 2)\n  fact owner(n: 1, o: 7)\n",
        "constraint everyItemOwned: forall ?x: item(n: ?x) -: owner(n: ?x)",
    ));
    let joined = errs.join("\n");
    assert!(
        joined.contains("integrity constraint 'everyItemOwned' is violated"),
        "item 2 has no owner; got:\n{joined}"
    );
}

#[test]
fn a_forall_whose_condition_leaves_a_shared_variable_open_is_undecidable() {
    // `anyTag(1, ?k)` holds for EVERY `?k`, and the body shares `?k`: the binding stands for
    // every value of it, which one body answer cannot settle. Universal, never read as
    // existential.
    let msg = undecidable(&owners(
        "  fact item(n: 1)\n  fact own(1, 7)\n  rule anyTag(?n, ?k) :- item(n: ?n)\n",
        "constraint c: forall ?x: anyTag(?x, ?k) -: own(?x, ?k)",
    ));
    assert!(msg.contains("left open"), "got:\n{msg}");
}

#[test]
fn a_negation_over_an_undefined_eq_is_undecidable() {
    // `not(eq(red, red))` is undecided because its inner goal is: `step_naf` drops the branch
    // (its own drop site, recorded under `Residuals::DropAndRecord`) — the `no` constraint
    // counted no witness and held before.
    undecidable(&undefined_eq(
        "constraint n: no ?x: col(?x: Color) -: not(PartialEq.eq(?x, ?x))",
        "",
    ));
}

#[test]
fn a_forall_with_no_condition_is_undecidable_over_a_variable() {
    // The bare binder: nothing selects `?x`, so the body must hold for every value of it —
    // which one `owner` row cannot settle. Read as "some owner exists", it held.
    let msg = undecidable(&owners(
        "  fact item(n: 1)\n  fact owner(n: 1, o: 7)\n",
        "constraint c: forall ?x -: owner(n: ?x)",
    ));
    assert!(msg.contains("no condition to select bindings"), "got:\n{msg}");
}
