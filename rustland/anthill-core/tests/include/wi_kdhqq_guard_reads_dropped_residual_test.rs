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
//! decided. `an_unorderable_comparison_was_already_undecidable` passes either way too: a
//! comparison with no order is a FAULT, which marks the search truncated on its own (WI-879);
//! it is here because the ticket's acceptance names it.
//!
//! MEASURED, the review fix alone backed out — an undecided `not(P)` with goals after it
//! dropped and recorded at once, as `Residuals::Drop` drops it: only
//! `a_branch_a_later_goal_refutes_is_not_left_undecided` fails.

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
        "constraint d: no ?x: col(?x) -: PartialEq.eq(?x, ?x)",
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
    // `forall ?x: P -: Q` is `no ?x: P, not(Q)`: `not(eq(red, red))` is undecided because its
    // inner goal is, and that branch is dropped by `step_naf` (a second drop site).
    undecidable(&undefined_eq(
        "constraint f: forall ?x: col(?x) -: PartialEq.eq(?x, ?x)",
        "",
    ));
}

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
                "fact isBlue(blue)\n  rule odd(?x) :- col(?x), not(PartialEq.eq(?x, ?x)), isBlue(?x)\n  \
                 constraint t: no ?x: col(?x) -: {body}"
            ),
            "",
        ));
    }
}

#[test]
fn a_decided_constraint_over_a_defined_eq_is_reported_as_before() {
    // CONTROL (the ticket's): the same program with the `eq` defined. Violated, as at HEAD.
    let errs = crate::common::load_errors_of(&undefined_eq(
        "constraint d: no ?x: col(?x) -: PartialEq.eq(?x, ?x)",
        "    rule eq(?a, ?a) :- true",
    ));
    let joined = errs.join("\n");
    assert!(
        joined.contains("integrity constraint 'd' is violated"),
        "a decided witness is a violation; got:\n{joined}"
    );
    // And a constraint the defined `eq` refutes everywhere still holds: nothing is dropped.
    crate::common::load_kb_with(&undefined_eq(
        "constraint e: no ?x: col(?x) -: PartialEq.eq(?x, blue)",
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

  constraint f: no ?x: num(n: ?x) -: PartialOrd.gt(?x, ?y)
end
"#,
    );
}

#[test]
fn an_unorderable_comparison_was_already_undecidable() {
    // Passes either way, by design — see the module doc.
    let msg = undecidable(
        r#"
namespace kdhqq.noorder
  import anthill.prelude.{Int64, String, Bool, PartialOrd}
  import anthill.reflect.Term
  entity holder(v: Term)
  fact holder(v: "a")
  constraint o: no ?x: holder(v: ?x) -: PartialOrd.gt(?x, 1)
end
"#,
    );
    assert!(msg.contains("'o'"), "got:\n{msg}");
}

/// Two clauses for `big`: one decides, one waits on `?y` for ever. Every `num` yields a
/// dropped branch through the second; `num(n: 2)` is also a DEFINITE answer through the first.
const MIXED: &str = r#"
namespace kdhqq.mixed
  import anthill.prelude.{Int64, Bool, PartialOrd}

  sort P
    entity num(n: Int64)
  end
  fact num(n: 2)

  rule big(?x) :- num(n: ?x), PartialOrd.gt(?x, 1)
  rule big(?x) :- num(n: ?x), PartialOrd.gt(?x, ?y)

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
