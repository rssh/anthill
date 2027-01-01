//! WI-650 / WI-651 / WI-652 — the SHAPES of `=` / `!=` over two `Map`s, each of which was a load
//! error while `Map`'s `eq` was a body-less operation nothing implemented (`Eq[Map] declared
//! but unimplemented`, `check_eq_override_backing`). Since WI-20261129-ZY2BQ `Map`'s equality is
//! written in its provision (`map.anthill`: the sizes, then every entry of one map looked up in
//! the other, its value compared through `V`'s `PartialEq`), so each shape LOADS AND DECIDES:
//! a rule-body goal over two `Map` parameters, an operation body, a compound operand, the
//! `put` / `empty` operands the WI-652 ticket wrote, the dot form `a.eq(b)`, and a quantifier
//! constraint's guard. Each row drives the comparison and asserts its verdict.
//!
//! FAILS WHEN BACKED OUT (the provision back to the body-less `eq`; MEASURED): the five
//! `map_eq_*_decides` rows, at load — until WI-20261201-TX62Q with `Eq[Map] declared but
//! unimplemented` at each comparison, the controls passing; since it with the LIBRARY refused at
//! `Map.eq`'s declaration (the host makes `Map`'s values, so no provider can supply it), and
//! every row of this file with it (2026-12-02).
//!
//! The controls load as before: `===` over maps, and `Set`'s `eq` in the shapes the WI-652
//! channels read. And a carrier of the user's whose own `eq` is declared and left unimplemented
//! is still refused at load — ONCE, at that `eq`'s declaration (`OperationWithoutDefinition`).
//! It was reported a second time at the comparison by WI-650's check, which
//! WI-20261201-TX62Q removed (`wi_tx62q_carrier_eq_test` has the rest). FAILS WHEN BACKED OUT
//! (the check restored): `a_carriers_unimplemented_eq_is_refused`, two errors where it wants
//! one, under both spellings — MEASURED.
use anthill_core::eval::{HostValue, Value};

use anthill_core::kb::resolve::ResolveConfig;

use crate::common::{interp_for, load_errors_of, query_goals};

/// Assert a source loads with no errors (a control that must stay clean).
fn assert_loads_clean(src: &str) {
    if let Err(errs) = crate::common::try_load_kb_with(src) {
        panic!("expected a clean load; got errors:\n{}", errs.join("\n"));
    }
}

const SRC: &str = r#"
namespace mapeq
  import anthill.prelude.{Bool, Int64, Map, Eq}
  import anthill.prelude.PartialEq.{eq, neq}

  operation one() -> Map[K = Int64, V = Int64] = Map.put(Map.put(Map.empty(), 1, 10), 2, 20)
  operation other() -> Map[K = Int64, V = Int64] = Map.put(Map.put(Map.empty(), 2, 20), 1, 10)
  operation third() -> Map[K = Int64, V = Int64] = Map.put(Map.empty(), 1, 10)
  operation build_map(x: Int64) -> Map[K = Int64, V = Int64] = Map.put(Map.empty(), x, x)

  -- A rule-body goal over two `Map` parameters.
  operation same(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool
  rule same(?a, ?b) :- eq(?a, ?b)
  operation differ(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool
  rule differ(?a, ?b) :- neq(?a, ?b)
  rule sameOneOther() :- same(one(), other())
  rule sameOneThird() :- same(one(), third())
  rule differOneThird() :- differ(one(), third())

  -- An operation body.
  operation sameBody(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool = eq(a, b)
  operation differBody(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool = neq(a, b)

  -- Compound operands, and `put` / `empty` written in the goal.
  rule number(?x: Int64) :- num(?x)
  rule compound(?x: Int64) :- number(?x), eq(build_map(?x), build_map(?x))
  rule putEmpty() :- eq(Map.put(Map.empty(), 1, 2), Map.put(Map.empty(), 1, 2))
  rule putEmptyNot() :- eq(Map.put(Map.empty(), 1, 2), Map.empty())

  -- The dot form.
  operation sameDot(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool = a.eq(b)
  operation sameDotRule(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool
  rule sameDotRule(?a, ?b) :- ?a.eq(?b)
  rule dotRule() :- sameDotRule(one(), other())

  -- A quantifier constraint's guard: two equal maps everywhere, so nothing violates it.
  fact num(1)
  fact num(2)
  fact num(3)
  constraint c: no ?x: num(?x: Int64) -: neq(build_map(?x), build_map(?x))
end
"#;

fn call_bool(interp: &mut anthill_core::eval::Interpreter, op: &str, args: &[Value]) -> bool {
    match interp.call(&format!("mapeq.{op}"), &HostValue::all(args)).map(|h| h.value) {
        Ok(Value::Bool(b)) => b,
        other => panic!("`{op}` answers a Bool, got {other:?}"),
    }
}

fn map(interp: &mut anthill_core::eval::Interpreter, op: &str) -> Value {
    interp.call(&format!("mapeq.{op}"), &[]).expect("builds a map").value
}

/// How many definite answers the goal `mapeq.<goal>` has.
fn holds(interp: &mut anthill_core::eval::Interpreter, goal: &str) -> usize {
    let kb = interp.kb_mut();
    let goals = query_goals(kb, &[&format!("mapeq.{goal}")]);
    kb.resolve_typed(&goals, &ResolveConfig::default()).iter().filter(|s| s.is_definite()).count()
}

/// A rule-body `eq` / `neq` goal whose operands are typed `Map[Int64, Int64]` by the operation's
/// parameters (WI-650's and WI-651's shapes): decided by entries.
#[test]
fn map_eq_in_a_rule_body_goal_decides() {
    let mut interp = interp_for(SRC);
    assert_eq!(holds(&mut interp, "sameOneOther()"), 1, "the same entries, in two orders");
    assert_eq!(holds(&mut interp, "sameOneThird()"), 0, "`third` has no key 2");
    assert_eq!(holds(&mut interp, "differOneThird()"), 1);
}

/// An operation body comparing its two `Map` parameters with `eq` and `neq`.
#[test]
fn map_eq_in_an_operation_body_decides() {
    let mut interp = interp_for(SRC);
    let (one, other, third) = (map(&mut interp, "one"), map(&mut interp, "other"), map(&mut interp, "third"));
    assert!(call_bool(&mut interp, "sameBody", &[one.clone(), other]));
    assert!(!call_bool(&mut interp, "sameBody", &[one.clone(), third.clone()]));
    assert!(call_bool(&mut interp, "differBody", &[one, third]));
}

/// WI-652's compound operands: calls returning maps, and `put` / `empty` written in the goal.
#[test]
fn map_eq_over_compound_operands_decides() {
    let mut interp = interp_for(SRC);
    assert_eq!(holds(&mut interp, "compound(3)"), 1);
    assert_eq!(holds(&mut interp, "putEmpty()"), 1);
    assert_eq!(holds(&mut interp, "putEmptyNot()"), 0);
}

/// WI-652's dot form `a.eq(b)`, in an operation body and in a rule body.
#[test]
fn map_eq_in_the_dot_form_decides() {
    let mut interp = interp_for(SRC);
    let (one, other, third) = (map(&mut interp, "one"), map(&mut interp, "other"), map(&mut interp, "third"));
    assert!(call_bool(&mut interp, "sameDot", &[one.clone(), other]));
    assert!(!call_bool(&mut interp, "sameDot", &[one, third]));
    assert_eq!(holds(&mut interp, "dotRule()"), 1);
}

/// WI-652's quantifier constraint: its guard compares two maps at load, and decides — each map
/// equals itself, so nothing violates `c` and the file loads, and `d`, which forbids a map equal
/// to itself, is reported violated.
#[test]
fn map_eq_in_a_quantifier_constraint_decides() {
    assert_loads_clean(SRC);
    let src = r#"
namespace mapeq.violated
  import anthill.prelude.{Map, Int64}
  import anthill.prelude.PartialEq.{eq}
  operation build_map(x: Int64) -> Map[K = Int64, V = Int64] = Map.put(Map.empty(), x, x)
  fact num(1)
  fact num(2)
  constraint d: no ?x: num(?x: Int64) -: eq(build_map(?x), build_map(?x))
end
"#;
    let errs = load_errors_of(src);
    assert!(
        matches!(errs.as_slice(), [e] if e.contains("integrity constraint 'd' is violated")),
        "every map equals itself, so `d` is violated; got {errs:#?}"
    );
}

// ── Controls ────────────────────────────────────────────────────────────────

#[test]
fn map_struct_eq_loads_clean() {
    // `===` is STRUCTURAL (`struct_eq`, not `Eq.eq`); it never dispatches to the carrier's
    // `eq`.
    let src = r#"
        namespace mapeq.structeq
          import anthill.prelude.{Bool, Int64, Map}
          operation same(a: Map[K = Int64, V = Int64], b: Map[K = Int64, V = Int64]) -> Bool
          rule same(?a, ?b) :- ?a === ?b
        end
    "#;
    assert_loads_clean(src);
}

#[test]
fn set_eq_in_body_loads_clean() {
    let src = r#"
        namespace mapeq.seteq
          import anthill.prelude.{Bool, Int64, Set, Eq}
          import anthill.prelude.PartialEq.{eq}
          operation same(a: Set[T = Int64], b: Set[T = Int64]) -> Bool
          rule same(?a, ?b) :- eq(?a, ?b)
        end
    "#;
    assert_loads_clean(src);
}

#[test]
fn set_eq_dot_form_in_op_body_loads_clean() {
    let src = r#"
        namespace mapeq.setdot
          import anthill.prelude.{Bool, Int64, Set, Eq}
          operation same(a: Set[T = Int64], b: Set[T = Int64]) -> Bool
            = a.eq(b)
        end
    "#;
    assert_loads_clean(src);
}

#[test]
fn set_eq_compound_operand_loads_clean() {
    let src = r#"
        namespace mapeq.setcompound
          import anthill.prelude.{Bool, Int64, Set, Eq, todo}
          import anthill.prelude.PartialEq.{eq}
          operation build_set(x: Int64) -> Set[T = Int64] = todo()
          operation same(x: Int64) -> Bool
          rule same(?x) :- eq(build_set(?x), build_set(?x))
        end
    "#;
    assert_loads_clean(src);
}

#[test]
fn abstract_spec_redeclaring_eq_loads_clean() {
    // WI-652 correctness: a USER spec that redeclares a bodyless `eq` (a sort DISTINCT from
    // `PartialEq`) is an abstract requirement satisfied by impls, not an unbacked concrete
    // override.
    let src = r#"
        namespace mapeq.userspec
          import anthill.kernel.{not}
          import anthill.prelude.Bool
          sort MyEq
            sort T = ?
            operation {
              eq(a: T, b: T) -> Bool
            }
            operation neq2(a: T, b: T) -> Bool = not(eq(a, b))
          end
        end
    "#;
    assert_loads_clean(src);
}

/// A carrier whose own `eq` is declared and left unimplemented is refused at load, as `Map`'s
/// was: comparing two of its values would reach no member. Refused ONCE, at the `eq`'s
/// declaration, whichever way the carrier's constructor is spelled (sort-nested `bag`, or the
/// eponymous `Bag` of §6.3).
#[test]
fn a_carriers_unimplemented_eq_is_refused() {
    for ctor in ["bag", "Bag"] {
        let src = r#"
        namespace mapeq.unbacked
          import anthill.prelude.{Bool, Int64, PartialEq, Eq}
          import anthill.prelude.PartialEq.{eq}
          sort Bag
            entity CTOR(n: Int64)
            provides PartialEq[T = Self]
            provides Eq[T = Self]
            operation eq(a: Self, b: Self) -> Bool
          end
          operation same(a: Bag, b: Bag) -> Bool = eq(a, b)
        end
    "#
        .replace("CTOR", ctor);
        let errs = load_errors_of(&src);
        assert!(
            matches!(errs.as_slice(), [e] if e.contains("`mapeq.unbacked.Bag.eq` has no definition")),
            "`{ctor}`: one defect, one report — at the declaration; got {errs:#?}"
        );
    }
}
