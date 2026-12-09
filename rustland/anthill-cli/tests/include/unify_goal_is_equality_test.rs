//! A `<=>` GOAL IS `=` TO THE SOLVER (user, 2026-12-08: "z3 should also accept <=> in
//! body as equality").
//!
//! A head written `lhs <=> rhs` is an equation, and z3 reads it as `(= lhs rhs)`
//! (`HeadShape::Equation`, WI-20261012-ZZ7PH). A GOAL written so — the bind, stored
//! `anthill.kernel.unify(lhs, rhs)` — was read as a call of a rule's predicate, since the
//! `@[simp]` equations are `unify`'s clauses. A proof whose body bound so was refused,
//! and a law whose premise did was left out. Now the goal is `(= lhs rhs)`, and `?x <=> e`
//! binds `?x` as `?x = e` does (the `anthill.kernel.unify` row of `SMT_BUILTINS`).
//!
//! The rows run `--dry-run` and read the document, so none passes for want of a solver.
//! A cited lemma's premise is `lift_implication_test`'s
//! `a_premise_written_with_a_bind_lifts_as_equality` (`anthill-smt-gen`).
//!
//! BACKED OUT (the row taken out of `SMT_BUILTINS`), MEASURED 2026-12-08: each row FAILS,
//! on the refusal or the warning quoted at its site, and the lift row with them.

use crate::common::{prove_dry_run, Output};

fn errors(out: &Output) -> Vec<&str> {
    out.diagnostics("error:").collect()
}

/// The statements of the document `--dry-run` printed for `rule`, between its header and
/// the closing rule: its comments, which name the rule, and its blank lines left out.
fn document_of<'a>(out: &'a Output, rule: &str) -> Vec<&'a str> {
    let header = format!("--- {rule} ---");
    let mut lines = out.stdout.lines().skip_while(|line| *line != header);
    assert_eq!(lines.next(), Some(header.as_str()), "stdout:\n{}", out.stdout);
    lines
        .take_while(|line| *line != "------")
        .filter(|line| !line.is_empty() && !line.starts_with(';'))
        .collect()
}

/// `Spec` over `T`, with `w` and `v` at it and `spec_body`, and `Scope`, which requires it
/// at its own `T`, with `scope_body`.
fn spec_and_scope(name: &str, spec_body: &str, scope_body: &str) -> String {
    format!(
        r#"
namespace test.unify_goal.{name}
  import anthill.prelude.PartialOrd.{{lt}}
  import anthill.prelude.{{Int64}}

  sort Spec
    sort T = ?
    operation w(a: T) -> Int64
    operation v(a: T) -> Int64
    {spec_body}
  end

  sort Scope
    sort T = ?
    requires Spec[T = T]
    {scope_body}
  end
end
"#
    )
}

/// A proof's own body that binds with `<=>` asserts the equality, as its `=` twin does.
///
/// BACKED OUT: FAILS — `p` refused, "the call of `anthill.kernel.unify` is answered by a
/// fact, and its argument 1 is a term the fact's slot is not compared with" (the
/// stdlib's ten `@[simp]` equations were read as the clauses that answer the call).
#[test]
fn a_bind_in_a_proofs_body_is_equality() {
    let out = prove_dry_run(
        "unify_goal_body",
        &spec_and_scope(
            "body",
            "",
            r#"
    rule p: lt(Spec.w(?a: T), 1) :- Spec.w(?a) <=> 0
    proof p by z3 end
    rule q: lt(Spec.w(?a: T), 1) :- Spec.w(?a) = 0
    proof q by z3 end"#,
        ),
    );
    assert_eq!(errors(&out), Vec::<&str>::new(), "stderr:\n{}", out.stderr);
    let w = "(test.unify_goal.body.Spec.w@test.unify_goal.body.Scope.T var_1)";
    let p = document_of(&out, "test.unify_goal.body.Scope.p");
    for line in [
        format!("(assert (= {w} 0.0))"),
        format!("(assert (not (< {w} 1.0)))"),
    ] {
        assert!(p.contains(&line.as_str()), "the document has\n  {line}\n{p:#?}");
    }
    // THE CONTROL: the `=` twin writes the same document.
    assert_eq!(p, document_of(&out, "test.unify_goal.body.Scope.q"));
}

/// `?x <=> e` defines `?x`, as `?x = e` does: the two proofs write one document.
///
/// BACKED OUT: FAILS — `p` refused, "the call of `anthill.kernel.unify` is answered by a
/// fact, and the fact's slot 1 is a value the call's variable there is not bound to".
#[test]
fn a_bind_of_a_variable_defines_it() {
    let out = prove_dry_run(
        "unify_goal_define",
        r#"
namespace test.unify_goal.define
  import anthill.prelude.PartialOrd.{lt}
  import anthill.prelude.{Float}

  sort Scope
    rule p: lt(?x: Float, 1.0) :- ?x <=> 0.0
    proof p by z3 end
    rule q: lt(?x: Float, 1.0) :- ?x = 0.0
    proof q by z3 end
  end
end
"#,
    );
    assert_eq!(errors(&out), Vec::<&str>::new(), "stderr:\n{}", out.stderr);
    let p = document_of(&out, "test.unify_goal.define.Scope.p");
    assert_eq!(
        p,
        vec!["(set-logic LRA)", "(assert (not (< 0.0 1.0)))", "(check-sat)"]
    );
    assert_eq!(p, document_of(&out, "test.unify_goal.define.Scope.q"));
}

/// A law whose premise binds with `<=>` is lowered, the premise its equality.
///
/// BACKED OUT: FAILS — the law is left out, and said: "1 of the 1 law it gives a proof is
/// not lowered to SMT … the law's premise `anthill.kernel.unify` is a rule's predicate".
#[test]
fn a_laws_premise_written_with_a_bind_is_lowered() {
    let out = prove_dry_run(
        "unify_goal_law",
        &spec_and_scope(
            "law",
            "rule v_zero: v(?a) = 0 :- w(?a) <=> 0",
            r#"
    rule p: lt(Spec.v(?a: T), 1) :- Spec.w(?a) <=> 0
    proof p by z3 end"#,
        ),
    );
    assert_eq!(errors(&out), Vec::<&str>::new(), "stderr:\n{}", out.stderr);
    let not_lowered: Vec<&str> = out
        .diagnostics("warning:")
        .filter(|line| line.contains("not lowered to SMT"))
        .collect();
    assert_eq!(not_lowered, Vec::<&str>::new(), "stderr:\n{}", out.stderr);
    let at = |op: &str| format!("(test.unify_goal.law.Spec.{op}@test.unify_goal.law.Scope.T var_0)");
    let law = format!(
        "(assert (forall ((var_0 test.unify_goal.law.Scope.T)) (=> (= {} 0.0) (= {} 0.0))))",
        at("w"),
        at("v")
    );
    let p = document_of(&out, "test.unify_goal.law.Scope.p");
    assert!(p.contains(&law.as_str()), "the document has\n  {law}\n{p:#?}");
}

/// THE LIBRARY'S LAWS THAT BIND SO ARE STILL LEFT OUT, by what else they read: `Stream`'s
/// six are guarded by `splitFirst(?s) <=> some(?p)` or `splitFirst(?s) === none`, and
/// `some(…)` has no SMT form, nor has `===`. The warning no longer names the bind. The
/// row moves when either is read; the same holds of `LogicalStream`'s two (MEASURED
/// 2026-12-08), and `Field`'s `<=>`-guarded law is left out for its bound `A`, before and
/// after.
///
/// BACKED OUT: FAILS — the warning names "the law's premise `anthill.kernel.unify` is a
/// rule's predicate" in place of `some`.
#[test]
fn the_librarys_laws_that_bind_so_wait_on_what_else_they_read() {
    let out = prove_dry_run(
        "unify_goal_stream",
        r#"
namespace test.unify_goal.stream
  import anthill.prelude.PartialOrd.{lt}
  import anthill.prelude.{Int64}

  sort Scope
    sort T = ?
    requires anthill.prelude.Stream[T = T]
    rule p: lt(1, 2) :- true
    proof p by z3 end
  end
end
"#,
    );
    assert_eq!(errors(&out), Vec::<&str>::new(), "stderr:\n{}", out.stderr);
    let warnings: Vec<&str> = out
        .diagnostics("warning:")
        .filter(|line| line.contains("not lowered to SMT"))
        .collect();
    assert_eq!(warnings.len(), 1, "stderr:\n{}", out.stderr);
    let warning = warnings[0];
    assert!(warning.contains("6 of the 6 laws"), "{warning}");
    assert!(
        warning.contains("v0: unhandled arithmetic op 'anthill.prelude.Option.some'")
            && warning.contains("v0: unhandled body goal functor 'anthill.kernel.struct_eq'"),
        "{warning}"
    );
    assert!(!warning.contains("anthill.kernel.unify"), "{warning}");
}
