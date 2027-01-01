//! WI-669 — body-derived defining equations for the prover/SMT tier
//! (design `docs/design/abstract-interpreter-and-rules.md` §3.4.1).
//!
//! `KnowledgeBase::op_defining_equations` specializes a pure bodied operation
//! one step over its parameters (as DeBruijn vars) and returns one guarded
//! equation per `if`-branch path — the equation set a proof asserts instead of
//! a hand-written `<=>` twin. This exercises the engine directly:
//!   - a single-arm arithmetic body → one unconditional equation;
//!   - an `if` body → two arms with a condition / negated-condition guard;
//!   - a `let` body (WI-679) → the binding inlines, into a guard or a nested
//!     expression, leaving the same equations as the let-free form;
//!   - a `match` body → loud decline (ADT defining equations are future).

use std::rc::Rc;

use anthill_core::intern::Symbol;
use anthill_core::kb::node_occurrence::{Expr, NodeOccurrence};
use anthill_core::kb::op_info::all_operation_params;
use anthill_core::kb::KnowledgeBase;

const SRC: &str = r#"
namespace test.wi669
  import anthill.prelude.{Int64, Bool, Option}
  import anthill.prelude.Numeric.{add}
  import anthill.prelude.Ord.{gte}
  import anthill.prelude.Option.{some, none}

  sort Ops
    operation double(x: Int64) -> Int64 = add(x, x)

    operation clamp(x: Int64) -> Int64 =
      if gte(x, 0) then x else 0

    operation grade(x: Int64) -> Int64 =
      if gte(x, 0)
        then if gte(x, 5) then 2 else 1
        else 0

    operation first_or(o: Option[T = Int64], d: Int64) -> Int64 =
      match o
        case some(v) -> v
        case none    -> d

    -- WI-679: a `let` binding is inlined during reduction. `nonneg` names
    -- the guard, then flows into the `if` condition — so the derived
    -- equations must be identical to `clamp`'s (two `gte`-guarded arms).
    operation clamp_let(x: Int64) -> Int64 =
      let nonneg = gte(x, 0)
      if nonneg then x else 0

    -- WI-679: a `let` whose value flows into a nested expression position.
    -- `y = add(x, x)` inlines into `add(y, x)` → `add(add(x, x), x)`.
    operation shifted(x: Int64) -> Int64 =
      let y = add(x, x)
      add(y, x)

    -- WI-679: a DESTRUCTURING `let some(a) = o` must decline — this arm
    -- does not PROJECT the value, so binding `a` to the whole `o` would be
    -- an unsound reduction. Only a top-level `Pattern::Var` is admitted.
    operation destructure_let(o: Option[T = Int64]) -> Int64 =
      let some(a) = o
      add(a, a)
  end
end
"#;

/// The op `Symbol` whose short name is `short`.
fn op_sym(kb: &KnowledgeBase, short: &str) -> Symbol {
    all_operation_params(kb)
        .into_iter()
        .map(|(s, _)| s)
        .find(|s| kb.local_name_of(*s).rsplit('.').next() == Some(short))
        .unwrap_or_else(|| panic!("operation `{short}` not found"))
}

#[test]
fn single_arm_body_yields_one_unconditional_equation() {
    let mut kb = crate::common::load_kb_with(SRC);
    let d = op_sym(&kb, "double");
    let eqs = kb
        .op_defining_equations(d)
        .expect("double must derive an equation");
    assert_eq!(eqs.len(), 1, "one arm for a single-expression body");
    assert!(
        eqs[0].guards.is_empty(),
        "an unconditional body has no guards"
    );
    assert_eq!(
        crate::common::head_short(&kb, &eqs[0].result),
        "add",
        "result is the body `add(?0, ?0)`"
    );
    if let Some(Expr::Apply { pos_args, .. }) = eqs[0].result.as_expr() {
        assert_eq!(pos_args.len(), 2);
    }
}

#[test]
fn if_body_yields_two_guarded_arms() {
    let mut kb = crate::common::load_kb_with(SRC);
    let c = op_sym(&kb, "clamp");
    let eqs = kb
        .op_defining_equations(c)
        .expect("clamp must derive equations");
    assert_eq!(eqs.len(), 2, "then-arm and else-arm");

    // then-arm: guarded by `gte(?0, 0)` (not negated).
    assert_eq!(eqs[0].guards.len(), 1);
    assert!(
        !eqs[0].guards[0].negated,
        "then-arm holds when the condition is true"
    );
    assert_eq!(
        crate::common::head_short(&kb, &eqs[0].guards[0].cond),
        "gte"
    );

    // else-arm: the SAME condition, negated.
    assert_eq!(eqs[1].guards.len(), 1);
    assert!(
        eqs[1].guards[0].negated,
        "else-arm holds when the condition is false"
    );
    assert_eq!(
        crate::common::head_short(&kb, &eqs[1].guards[0].cond),
        "gte"
    );
}

#[test]
fn let_binding_inlines_into_condition() {
    // WI-679: `let nonneg = gte(x, 0)` in the body must inline so the derived
    // equations match `clamp`'s exactly — two arms, each guarded by `gte`.
    let mut kb = crate::common::load_kb_with(SRC);
    let c = op_sym(&kb, "clamp_let");
    let eqs = kb
        .op_defining_equations(c)
        .expect("clamp_let must derive equations");
    assert_eq!(
        eqs.len(),
        2,
        "the inlined `let` leaves the same then/else arms as clamp"
    );
    assert_eq!(eqs[0].guards.len(), 1);
    assert!(!eqs[0].guards[0].negated);
    assert_eq!(
        crate::common::head_short(&kb, &eqs[0].guards[0].cond),
        "gte",
        "the let-bound guard inlined"
    );
    assert!(
        eqs[1].guards[0].negated,
        "else-arm negates the same inlined guard"
    );
}

#[test]
fn let_binding_inlines_into_nested_expression() {
    // WI-679: `let y = add(x, x)` inlines into `add(y, x)`, yielding one
    // unconditional arm whose result is `add(add(x, x), x)`.
    let mut kb = crate::common::load_kb_with(SRC);
    let s = op_sym(&kb, "shifted");
    let eqs = kb
        .op_defining_equations(s)
        .expect("shifted must derive an equation");
    assert_eq!(eqs.len(), 1, "no branches — one unconditional arm");
    assert!(eqs[0].guards.is_empty());
    assert_eq!(
        crate::common::head_short(&kb, &eqs[0].result),
        "add",
        "outer body is `add(y, x)`"
    );
    // The first argument is the inlined `y = add(x, x)`, not a residual binder ref.
    if let Some(Expr::Apply { pos_args, .. }) = eqs[0].result.as_expr() {
        assert_eq!(
            crate::common::head_short(&kb, &pos_args[0]),
            "add",
            "the let value `add(x, x)` was spliced into the first argument"
        );
    }
}

#[test]
fn destructuring_let_declines_loudly() {
    // WI-679: `let some(a) = o` binds a PROJECTION variable — this arm doesn't
    // project, so it must loudly decline (return None) rather than bind `a` to
    // the un-projected whole value. The single-var gate is a `Pattern::Var`
    // check, not a binder-count check (which `some(a)` — one binder — would slip
    // through).
    let mut kb = crate::common::load_kb_with(SRC);
    let f = op_sym(&kb, "destructure_let");
    assert!(
        kb.op_defining_equations(f).is_none(),
        "a single-binder destructuring `let some(a) = o` must decline, not mis-bind"
    );
}

#[test]
fn match_body_declines_loudly() {
    let mut kb = crate::common::load_kb_with(SRC);
    let f = op_sym(&kb, "first_or");
    assert!(
        kb.op_defining_equations(f).is_none(),
        "an ADT `match` body has no SMT defining-equation form in this increment"
    );
}

// ── WI-702 (proposal 054 §"Consumers that must decline it — loudly") ──────────
//
// An operation carrying a non-empty EFFECT ROW is NOT A FUNCTION, so it has no
// defining equations: for an `External` op `f(x) = f(x)` need not even hold across
// two calls. The defining-equation request sites (all routed through the shared
// `defining_equations` gate) decline it — and, unlike the STRUCTURAL declines
// above (`match` / destructuring `let`) that are legitimate silent absences, this
// decline is LOUD: it names the offending op and its effect row (repo principle:
// a loud error over a silent skip). The bulk SLD/relational paths keep their own
// silent gates; only these "specifically-requested" sites go loud.

/// `bump` and `bump_pure` share the body `add(x, 1)`; only the EFFECT ROW differs.
/// The pure twin deriving while `bump` declines pins the gate to the effect row,
/// not the body — so removing the gate reddens the FIRST assertion, not the third.
const EFFECTFUL_SRC: &str = r#"
namespace test.wi702eq
  import anthill.prelude.{Int64, External}
  import anthill.prelude.Numeric.{add}

  sort EffOps
    operation bump(x: Int64) -> Int64
      effects {External}
    = add(x, 1)

    operation bump_pure(x: Int64) -> Int64 = add(x, 1)
  end
end
"#;

#[test]
fn effectful_op_declines_defining_equations_but_pure_twin_derives() {
    let mut kb = crate::common::load_kb_with(EFFECTFUL_SRC);
    let bump = op_sym(&kb, "bump");
    let bump_pure = op_sym(&kb, "bump_pure");
    // Declined at every request site (all route through `defining_equations`).
    assert!(
        kb.op_defining_equations(bump).is_none(),
        "an `{{External}}`-rowed op is not a function — no defining equations"
    );
    assert!(
        kb.synthesize_op_defining_rule(bump).is_none(),
        "…and no synthesized defining rule either"
    );
    // The pure twin — SAME body, no effects — DOES derive: the gate keys on the
    // effect row, not the body shape.
    assert!(
        kb.op_defining_equations(bump_pure).is_some(),
        "the pure twin `add(x, 1)` must still derive its equation"
    );
}

#[test]
fn effect_row_blocking_equations_names_the_row() {
    let kb = crate::common::load_kb_with(EFFECTFUL_SRC);
    let bump = op_sym(&kb, "bump");
    let bump_pure = op_sym(&kb, "bump_pure");
    // The predicate the LOUD decline renders through names the offending row …
    let block = kb
        .effect_row_blocking_equations(bump)
        .expect("an effectful op reports a blocking effect row");
    assert!(
        block.row().contains("External"),
        "the reported row must name External, got `{}`",
        block.row()
    );
    // WI-1049 — and it must be classified EFFECTFUL, not effect-polymorphic:
    // `{External}` is a concrete label, so no carrier can make this op pure.
    // The `Polymorphic` arm is driven in `wi1049_effect_polymorphic_*`.
    assert!(
        matches!(block, anthill_core::kb::EquationBlock::Effectful(_)),
        "a concretely-`External` row is Effectful, not Polymorphic; got {block:?}"
    );
    // … and a pure op reports nothing (no false positive ⇒ no spurious diagnostic).
    assert!(
        kb.effect_row_blocking_equations(bump_pure).is_none(),
        "a pure op has no blocking effect row"
    );
}

// ── WI-669 inc-1b: synthesize a transient defining rule ──────────────────────

/// The `?result = <rhs>` body node of `op`'s synthesized defining rule: the
/// single body goal is `eq(?result, rhs)`; return `rhs` (the refolded body).
fn synth_body_rhs(kb: &mut KnowledgeBase, op: Symbol) -> Rc<NodeOccurrence> {
    let rid = kb
        .synthesize_op_defining_rule(op)
        .expect("op must synthesize a defining rule");
    let body = kb.rule_body_nodes(rid);
    assert_eq!(
        body.len(),
        1,
        "the defining rule has one `?result = <rhs>` body goal"
    );
    match body[0].as_expr() {
        Some(Expr::Apply { pos_args, .. }) if pos_args.len() == 2 => Rc::clone(&pos_args[1]),
        other => panic!("body goal must be `eq(?result, rhs)`, got {other:?}"),
    }
}

#[test]
fn synth_single_arm_body_is_bare_result_no_if() {
    let mut kb = crate::common::load_kb_with(SRC);
    let d = op_sym(&kb, "double");
    let rid = kb
        .synthesize_op_defining_rule(d)
        .expect("double synthesizes");
    // head `double(?0, ?result)`: one param + the result slot.
    assert_eq!(kb.rule_arity(rid), 2, "one parameter plus the result var");
    // The head functor is the op itself, so the emitter's rules_by_functor inline
    // finds it.
    assert!(
        kb.rules_by_functor(d).contains(&rid),
        "the synth rule is keyed under the op's own functor"
    );
    // A single-expression body refolds to its bare result — no `if`.
    let rhs = synth_body_rhs(&mut kb, d);
    assert_eq!(
        crate::common::head_short(&kb, &rhs),
        "add",
        "double's body is `add(?0, ?0)`, no conditional"
    );
}

#[test]
fn synth_if_body_refolds_to_ite() {
    let mut kb = crate::common::load_kb_with(SRC);
    let c = op_sym(&kb, "clamp");
    let rhs = synth_body_rhs(&mut kb, c);
    match rhs.as_expr() {
        Some(Expr::If { condition, .. }) => {
            assert_eq!(
                crate::common::head_short(&kb, condition),
                "gte",
                "clamp's guard is `gte(x, 0)`"
            );
        }
        other => panic!("clamp's body must refold to an `Expr::If`, got {other:?}"),
    }
}

#[test]
fn synth_nested_if_refolds_with_and_not() {
    let mut kb = crate::common::load_kb_with(SRC);
    let g = op_sym(&kb, "grade");
    let rhs = synth_body_rhs(&mut kb, g);
    // grade: if x>=0 then (if x>=5 then 2 else 1) else 0. Three arms refold to
    // `ite(and(g0,g1), 2, ite(and(g0, not g1), 1, 0))`: the outer guard conjoins,
    // the middle guard negates.
    let Some(Expr::If {
        condition,
        else_branch,
        ..
    }) = rhs.as_expr()
    else {
        panic!("grade must refold to a nested `Expr::If`");
    };
    assert_eq!(
        crate::common::head_short(&kb, condition),
        "and",
        "the outer arm's guard is a conjunction"
    );
    let Some(Expr::If {
        condition: inner_cond,
        ..
    }) = else_branch.as_expr()
    else {
        panic!("grade's else must be the next `Expr::If`");
    };
    // inner condition is `and(gte(x,0), not(gte(x,5)))` — assert the `not` appears.
    assert_eq!(
        crate::common::head_short(&kb, inner_cond),
        "and",
        "the middle arm's guard is a conjunction"
    );
    if let Some(Expr::Apply { pos_args, .. }) = inner_cond.as_expr() {
        assert!(
            pos_args
                .iter()
                .any(|a| crate::common::head_short(&kb, a) == "not"),
            "the middle arm negates the inner guard"
        );
    }
}

#[test]
fn synth_match_body_declines() {
    let mut kb = crate::common::load_kb_with(SRC);
    let f = op_sym(&kb, "first_or");
    assert!(
        kb.synthesize_op_defining_rule(f).is_none(),
        "a `match` body has no synthesizable defining rule in this increment"
    );
}

#[test]
fn synth_is_idempotent() {
    let mut kb = crate::common::load_kb_with(SRC);
    let c = op_sym(&kb, "clamp");
    let first = kb.synthesize_op_defining_rule(c).expect("first synth");
    let second = kb.synthesize_op_defining_rule(c).expect("second synth");
    assert_eq!(
        first, second,
        "a second synthesis reuses the existing defining rule"
    );
    assert_eq!(
        kb.rules_by_functor(c).len(),
        1,
        "no duplicate defining rule is registered"
    );
}

// ── WI-681: transitive seam reaches an op called one inline-level down ────────

const SEAM_SRC: &str = r#"
namespace test.wi669seam
  import anthill.reflect.{SortDomainFill}
  import anthill.prelude.{Int64}
  import anthill.prelude.Numeric.{add}

  sort Ops
    operation twice(x: Int64) -> Int64 = add(x, x)
  end

  -- `twice` is called inside `helper`, not directly in `obligation`.
  rule helper(?r: Int64) :- SortDomainFill[Int64].fill(?x), Ops.twice(?x, ?r)
  rule obligation(?w: Int64) :- helper(?w)
end
"#;

/// `helper` has a typed column, so the goal that calls it is handed a provider. FAILS with
/// `goal_functor` reading a plain call alone.
#[test]
fn transitive_seam_synthesizes_op_called_one_level_down() {
    let mut kb = crate::common::load_kb_with(SEAM_SRC);
    let twice = op_sym(&kb, "twice");
    // Before: `twice` has only its op body — no relational defining rule.
    assert!(
        kb.rules_by_functor(twice).iter().all(|r| kb.is_fact(*r)),
        "no defining rule for `twice` before the seam runs"
    );
    // The obligation calls `twice` only transitively (through `helper`), so the
    // scan must recurse into the inlined rule's body to reach it.
    kb.synthesize_body_derived_defrules("test.wi669seam.obligation");
    assert!(
        kb.rules_by_functor(twice).iter().any(|r| !kb.is_fact(*r)),
        "the transitive seam synthesizes `twice`'s defining rule"
    );
}
