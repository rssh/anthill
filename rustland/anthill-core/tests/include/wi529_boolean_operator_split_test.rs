//! WI-529: position-directed resolution of the boolean operators `not`/`or`/`and`
//! plus prefix `-` (`neg`).
//!
//! The decided design (docs/design/kernel-vocab-provenance.md §C.1) splits each
//! boolean operator by syntactic position:
//!
//!   * an **operation body** is value/eval context — `not`/`or`/`and` mean the
//!     dispatched Bool VALUE ops (`Bool.not`/`Bool.or`/`Bool.and`, which have eval
//!     builtins). This is the NEW capability: op-body `not(x)` was broken before
//!     (it resolved to `kernel.not`, the NAF primitive, which has no eval builtin).
//!   * a **rule body goal** is resolver context — `not(goal)` stays
//!     negation-as-failure (`anthill.kernel.not`) and `or(g1,g2)` stays disjunction
//!     (`anthill.kernel.or`), unchanged.
//!
//! `neg` (a new spec op, defaulted to `sub(zero-val, a)`) routes to `Numeric.neg`
//! everywhere (not position-directed). Prefix `-x` SUGAR on non-literals is deferred —
//! it collides with negative-literal lexing (`/-?[0-9]+/`) — so `neg(x)` is the form;
//! negative literals (`-1`, `-0.45`) lex directly and are unaffected.
//!
//! The eval tests below are the load-routing proof: if op-body `not(true)` still
//! resolved to `kernel.not`, eval would error (no eval builtin) rather than yield
//! `false`. The resolver side (rule-body `not` = NAF, `or` = disjunction) is also
//! covered by `push_choice_test` and the typing tests; one NAF test is repeated
//! here to nail the position-direction contrast.

use crate::common::{self, interp_for};
use anthill_core::eval::Value;
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term::{Term, Var};
use smallvec::SmallVec;

fn expect_bool(v: Value) -> bool {
    match v {
        Value::Bool(b) => b,
        other => panic!("expected Bool, got {other:?}"),
    }
}

/// WI-20260827-14EV6: the read is CARRIER-NEUTRAL — it asserts which VALUE the
/// evaluator produced, not which `Value` variant carried it. Hence the `kb`: a
/// hash-consed `Value::Term` is only readable through the term store.
///
/// The `kb` comes SECOND on purpose. Every caller is shaped
/// `expect_int(interp.call(…).unwrap(), interp.kb())`, and Rust evaluates arguments
/// left to right, so the `&mut` borrow for `call` ends before the shared `kb()` read
/// begins. With the parameters the other way round it does not compile.
fn expect_int(v: Value, kb: &anthill_core::kb::KnowledgeBase) -> i64 {
    crate::common::scalar_int(kb, &v).unwrap_or_else(|| panic!("expected Int64, got {v:?}"))
}

const EVAL_SRC: &str = r#"
namespace test.wi529.eval
  import anthill.kernel.{not, or}
  import anthill.prelude.Bool.{and}
  import anthill.prelude.{Bool, Int64}
  import anthill.prelude.Additive.{neg}
  -- op bodies are evaluated: not/or/and are the dispatched Bool VALUE ops
  operation t_not() -> Bool = not(true)
  operation t_bang() -> Bool = !false
  operation t_and_tt() -> Bool = and(true, true)
  operation t_and_tf() -> Bool = and(true, false)
  operation t_or_ff() -> Bool = or(false, false)
  operation t_or_tf() -> Bool = or(true, false)
  -- `neg` → Numeric.neg. Prefix `-x` SUGAR on non-literals is deferred (collides with
  -- negative-literal lexing); `neg(x)` is the form, negative literals (`-7`) lex directly.
  operation t_neg() -> Int64 = neg(7)
  operation t_negvar(x: Int64) -> Int64 = neg(x)
end
"#;

/// Op-body `not`/`!`/`and`/`or` resolve to the dispatched `Bool` value ops and
/// evaluate. Reaching a Bool result at all proves the routing: `kernel.not` /
/// `kernel.or` have no eval builtin, so a mis-route would error here.
#[test]
fn op_body_boolean_ops_eval_as_bool_values() {
    let mut interp = interp_for(EVAL_SRC);
    let call = |interp: &mut anthill_core::eval::Interpreter, name: &str| {
        interp
            .call(name, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
            .unwrap_or_else(|e| panic!("call {name}: {e:?}"))
    };

    assert!(
        !expect_bool(call(&mut interp, "test.wi529.eval.t_not")),
        "not(true) = false"
    );
    assert!(
        expect_bool(call(&mut interp, "test.wi529.eval.t_bang")),
        "!false = true"
    );
    assert!(
        expect_bool(call(&mut interp, "test.wi529.eval.t_and_tt")),
        "and(true, true) = true"
    );
    assert!(
        !expect_bool(call(&mut interp, "test.wi529.eval.t_and_tf")),
        "and(true, false) = false"
    );
    assert!(
        !expect_bool(call(&mut interp, "test.wi529.eval.t_or_ff")),
        "or(false, false) = false"
    );
    assert!(
        expect_bool(call(&mut interp, "test.wi529.eval.t_or_tf")),
        "or(true, false) = true"
    );
}

/// `neg(...)` routes to `Numeric.neg` and evaluates (the new `numeric_neg` builtin
/// handles every Numeric carrier). Prefix `-x` SUGAR on non-literals is deferred — it
/// collides with negative-literal lexing — so `neg(x)` is the form here; negative
/// literals (`-7`) lex directly and are unaffected.
#[test]
fn neg_evals_via_numeric_neg() {
    let mut interp = interp_for(EVAL_SRC);
    let neg = interp
        .call("test.wi529.eval.t_neg", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call t_neg");
    assert_eq!(expect_int(neg, interp.kb()), -7, "neg(7) = -7");

    let negvar = interp
        .call("test.wi529.eval.t_negvar", &anthill_core::eval::HostValue::all(&[Value::Int(7)])).map(|h| h.value)
        .expect("call t_negvar");
    assert_eq!(expect_int(negvar, interp.kb()), -7, "neg(x) with x=7 is -7");
}

/// Regression (review finding): a namespace may BOTH `import anthill.kernel.{not}`
/// (to use NAF `not(goal)` in its rules) AND use `not(x)` in an OPERATION body. The
/// import resolves `not` → kernel.not via a `Found` hit, which would shadow the op-body
/// routing; the post-resolution redirect maps kernel.not → Bool.not in op-body context
/// regardless, so `flip()` evaluates as boolean negation while the rule's `not` stays NAF.
#[test]
fn op_body_not_is_bool_even_when_kernel_not_imported() {
    let src = r#"
namespace test.wi529.shadow
  import anthill.kernel.{not}
  import anthill.prelude.{Bool}
  fact p(1)
  rule has_p() :- not(p(2))            -- rule-body NAF: stays kernel.not
  operation flip() -> Bool = not(true) -- op-body value: must be Bool.not
end
"#;
    let mut interp = interp_for(src);
    let r = interp
        .call("test.wi529.shadow.flip", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("call flip");
    assert!(
        !expect_bool(r),
        "op-body not(true) = false (Bool.not) even though kernel.not is imported"
    );
}

/// Contrast: in a RULE BODY, `not(goal)` is still negation-as-failure
/// (`anthill.kernel.not`), unaffected by the op-body Bool routing. `allowed(?x)`
/// holds for the `num` that is not `blocked` — pure NAF semantics.
///
/// NOTE THE MISSING HALF, which this fixture's shape is exactly why it was missed:
/// there is no `import anthill.prelude.Bool` here, so `not` reaches
/// `anthill.kernel.not` through the implicit-prelude FALLBACK — and a fallback is
/// below scope resolution. Add that import and this test's own claim stopped being
/// true: `not` became `Bool.not` and NAF silently went off. The op-body direction
/// above HAS its import-shadow twin (`op_body_not_is_bool_even_when_kernel_not_imported`);
/// the rule-body direction did not get one until **WI-1046**, which routes it with the
/// mirror redirect. That ticket's suite is `wi1046_boolean_goal_routing_test`; this
/// test stays as the un-imported baseline the pair is measured against.
#[test]
fn rule_body_not_stays_negation_as_failure() {
    let src = r#"
namespace test.wi529.naf
  sort N
    entity n1
    entity n2
  end
  fact num(n1)
  fact num(n2)
  fact blocked(n1)
  rule allowed(?x) :- num(?x), not(blocked(?x))
end
"#;
    let mut kb = common::load_kb_with(src);
    let allowed_sym = kb
        .try_resolve_symbol("test.wi529.naf.allowed")
        .expect("allowed symbol");
    let n2_sym = kb
        .try_resolve_symbol("test.wi529.naf.N.n2")
        .expect("n2 symbol");

    let x_sym = kb.intern("_x");
    let x_vid = kb.fresh_var(x_sym);
    let x_term = kb.alloc(Term::Var(Var::Global(x_vid)));
    let goal = kb.alloc(Term::Fn {
        functor: allowed_sym,
        pos_args: SmallVec::from_slice(&[x_term]),
        named_args: SmallVec::new(),
    });

    let cfg = ResolveConfig::default();
    let solutions = kb.resolve(&[goal], &cfg).expect("the query types");
    assert_eq!(
        solutions.len(),
        1,
        "exactly n2 is allowed (n1 is blocked → NAF fails)"
    );
    let bound = kb.reify(x_term, &solutions[0].subst).expect_term();
    assert_eq!(bound, kb.alloc(Term::Ref(n2_sym)), "allowed binds ?x = n2");
}
