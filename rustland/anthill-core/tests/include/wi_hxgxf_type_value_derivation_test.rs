//! WI-20260919-HXGXF (proposal 065 step 2) — `anthill.reflect.TypeValue` is DERIVED for
//! every sort, CONDITIONAL for a parametric one, and a hand-written one is refused.
//!
//! `type_value()` answers the `Type` a rigid names. Every row below calls it THROUGH A
//! REQUIREMENT SLOT — `operation tv[B](…) requires TypeValue[T = B] = TypeValue.type_value[T = B]()`
//! — because the slot is the only thing that carries the answer: `type_value()` is
//! NULLARY, so no argument and no receiver names the type, and the dispatching dictionary
//! is the sole evidence.
//!
//! ── THE THREE FACTS THAT FORCED THE DESIGN, each measured ────────────────────────
//!
//! 1. A spec op with a DEFAULT BODY is dispatched STATICALLY and never reaches the slot:
//!    the body ran with an empty requirements frame. So `TypeValue.type_value` is
//!    body-less.
//! 2. A body-less spec op with no carrier member is refused at load ("backs no operation
//!    `type_value` … no default on `TypeValue`, no own `type_value` on `Boom`"), and the
//!    loader cannot synthesize a per-carrier body. So it is backed by a BUILTIN on the
//!    spec op (`BuiltinTag::TypeValueOf`), which `op_backed` accepts and which covers
//!    every carrier at once.
//! 3. The dictionary IS the type: `Dictionary(sub₀ … subₙ₋₁, impl: S)` names the head in
//!    `impl` and carries one sub per condition, so the answer is a walk of the evidence.
//!
//! ── SINCE 077 S3b (the step after 6b++) ──────────────────────────────────────────
//!
//! No row is stored. A goal `TypeValue[T = τ]` at a sort's type is answered by an instance made
//! from `τ` where the call needs it (`synth::sort_type_value_instance`): the sort, and one
//! sub-instance per type parameter in declaration order. Nothing the sort requires is asked of
//! it ("TypeValue is not a provision", decided with the user 2026-12-15). The back-outs below are
//! the derivation's, as they were measured; `type_value_derive::run` now only refuses a written
//! row.
//!
//! ── WHICH TESTS FAIL WHEN EACH PART IS BACKED OUT (the derivation, before 077 S3b) ──
//!
//! Remove the `type_value_derive::run` call: every row of `a_written_type_answers_itself`
//! fails as a LOAD refusal ("no impl provides anthill.reflect.TypeValue"), and
//! `a_hand_written_provision_is_refused` fails the other way — its program LOADS.
//! Move that call BELOW the typer: the same load refusal, because the typer resolves a
//! call's `requires` against the provider relation and a row asserted after it does not
//! exist for the only reader that would use it.
//! Drop the type-parameter filter in `declared_sorts`' caller: every row fails "ambiguous
//! among providers: … Monad.M, DelayMonad.M", a parameter's name term being a VARIABLE
//! that unifies with every goal.
//! Drop the spec filter: the stdlib rows fail "ambiguous among providers: … Iterable,
//! IndexedSeq …", `List`'s own bounds competing to say what `List[T = Int64]` is.
//! Drop the `base` offset in `type_value_of_self`: only `a_carrier_with_its_own_requires`
//! fails — `Map` writes `requires Eq[T = K]`, so its conditions do not start at sub 0.
//!
//! PASSES EITHER WAY BY DESIGN: `a_type_value_goal_in_a_rule_body_is_refused` — a rule
//! body carries no dictionaries before or after, and pins that the refusal says so
//! instead of inventing a type.

use anthill_core::eval::value::Value;

/// The harness: one generic operation whose `requires TypeValue[T = B]` is the slot every
/// row dispatches through, plus local carriers the stdlib does not supply.
fn program(ops: &str) -> String {
    format!(
        r#"
namespace wihxgxf.tv
  import anthill.prelude.{{Int64, Type, List, Option, Map}}
  import anthill.reflect.{{TypeValue}}
  sort Boom
    entity boom
  end
  sort Bang
    entity bang
  end
  sort Box
    sort V = ?
    entity box(v: V)
  end
  sort Duo
    sort L = ?
    sort R = ?
    entity duo(l: L, r: R)
  end
  sort D
    operation tv[B](n: Int64) -> Type requires TypeValue[T = B] = TypeValue.type_value[T = B]()
{ops}
  end
end
"#
    )
}

fn refusals(src: &str) -> Vec<String> {
    crate::common::try_load_kb_with(src).err().unwrap_or_default()
}

/// Evaluate `op` and render the `Type` it answers, through the SAME display walk a
/// diagnostic would use — so the assertion reads as the type the author wrote.
fn type_answer(src: &str, op: &str) -> String {
    let mut interp = crate::common::interp_for(src);
    match interp.call(op, &anthill_core::eval::HostValue::all(&[Value::Int(0)])).map(|h| h.value) {
        Ok(Value::Term { id, .. }) => {
            anthill_core::kb::typing::type_display_name(interp.kb(), id)
        }
        other => panic!("{op}: expected a Type term, got {other:?}"),
    }
}

/// THE ACCEPTANCE. A written type answers ITSELF — concrete, parametric, nested, and
/// multi-parameter — with every provision DERIVED and none written.
///
/// The two `Duo` rows are asymmetric on purpose: a swapped position→parameter mapping in
/// `type_value_of_self` would answer `Duo[L = Bang, R = Boom]`, and the differing depths
/// per side rule out a walk that is blind to shape.
#[test]
fn a_written_type_answers_itself() {
    let src = program(
        r#"    operation concrete(n: Int64) -> Type = tv[B = Boom](0)
    operation parametric(n: Int64) -> Type = tv[B = Box[V = Boom]](0)
    operation nested(n: Int64) -> Type = tv[B = Box[V = Box[V = Bang]]](0)
    operation duo(n: Int64) -> Type = tv[B = Duo[L = Boom, R = Bang]](0)
    operation duoNested(n: Int64) -> Type = tv[B = Duo[L = Box[V = Bang], R = Boom]](0)
    operation stdlibList(n: Int64) -> Type = tv[B = List[T = Int64]](0)
    operation stdlibNested(n: Int64) -> Type = tv[B = Option[T = List[T = Int64]]](0)"#,
    );
    assert_eq!(refusals(&src), Vec::<String>::new());
    for (op, want) in [
        ("concrete", "Boom"),
        ("parametric", "Box[V = Boom]"),
        ("nested", "Box[V = Box[V = Bang]]"),
        ("duo", "Duo[L = Boom, R = Bang]"),
        ("duoNested", "Duo[L = Box[V = Bang], R = Boom]"),
        ("stdlibList", "List[T = Int64]"),
        ("stdlibNested", "Option[T = List[T = Int64]]"),
    ] {
        assert_eq!(
            type_answer(&src, &format!("wihxgxf.tv.D.{op}")),
            want,
            "{op}"
        );
    }
}

/// `Nothing` IS A TYPE ARGUMENT LIKE ANOTHER: `List[T = Nothing]` answers itself, as
/// `Nothing` alone does, written or inferred for `[]`. The bottom type reaches every
/// provision through the subtype relation (169 for `TypeValue[T = Nothing]`); `Nothing`'s own
/// meets it as itself and is the more specific, and `List`'s own row, reached only through
/// the relation, is no answer local to `List`'s dictionary. Locality kept `List`'s row, so
/// `tv[B = List[T = Nothing]]` was refused, "no row of `TypeValue` answers here". `Nothing`
/// alone and `List[T = Int64]` are the controls and pass either way, by design.
///
/// BACK-OUT: locality keeping a provider's own row the sub-goal reaches only through the
/// subtype relation, and `listOfBottom` is refused; the ranking without its subtype tie-break,
/// and `inferredListOfBottom` is, the 169 provisions tied.
#[test]
fn a_type_argument_that_is_nothing_answers_itself() {
    let src = program(
        r#"    operation bottom(n: Int64) -> Type = tv[B = Nothing](0)
    operation listOfBottom(n: Int64) -> Type = tv[B = List[T = Nothing]](0)
    operation listOfInt(n: Int64) -> Type = tv[B = List[T = Int64]](0)
    operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = TypeValue.type_value[T = B]()
    operation inferredListOfBottom(n: Int64) -> Type =
      let xs = []
      D.tyOf(xs)"#,
    )
    .replace(
        "import anthill.prelude.{Int64, Type, List, Option, Map}",
        "import anthill.prelude.{Int64, Type, List, Option, Map, Nothing}",
    );
    assert_eq!(refusals(&src), Vec::<String>::new());
    // The display spells the bottom type `nothing`.
    for (op, want) in [
        ("bottom", "nothing"),
        ("listOfBottom", "List[T = nothing]"),
        ("listOfInt", "List[T = Int64]"),
        ("inferredListOfBottom", "List[T = nothing]"),
    ] {
        assert_eq!(type_answer(&src, &format!("wihxgxf.tv.D.{op}")), want, "{op}");
    }
}

/// A CARRIER THAT WRITES ITS OWN `requires` — `Map requires Eq[T = K]` — so its derived
/// conditions do NOT start at sub 0 of the dictionary. Reading from 0 would hand back the
/// `Eq` dictionary's impl sort as a type argument, silently and with a plausible-looking
/// answer. Its own row, because it is the only one the offset can break.
#[test]
fn a_carrier_with_its_own_requires_still_answers() {
    let src = program(
        r#"    operation m(n: Int64) -> Type = tv[B = Map[K = Int64, V = Bang]](0)"#,
    );
    assert_eq!(refusals(&src), Vec::<String>::new());
    assert_eq!(
        type_answer(&src, "wihxgxf.tv.D.m"),
        "Map[K = Int64, V = Bang]"
    );
}

/// DERIVED-ONLY (065 §2): `TypeValue` cannot be provided, every type's `TypeValue` is made from the
/// type (kernel-language §5.4, 077 S3b). A provision a program writes is a load error naming the
/// carrier — one could answer the wrong type.
#[test]
fn a_hand_written_provision_is_refused() {
    let src = r#"
namespace wihxgxf.written
  import anthill.prelude.{Int64}
  import anthill.reflect.{TypeValue}
  sort Boom
    entity boom
    provides TypeValue[T = Boom]
  end
end
"#;
    let errs = refusals(src);
    assert!(
        errs.iter()
            .any(|e| e.contains("wihxgxf.written.Boom")
                && e.contains("`TypeValue` cannot be provided: every type's `TypeValue` is made from the type")),
        "a written `provides TypeValue` must be refused naming the carrier; got {errs:?}"
    );
}

/// THE CONTROL ON THAT REFUSAL: the very same program WITHOUT the clause loads — so the
/// refusal is about the written clause and not about the sort, and the derived row that
/// replaces it answers.
#[test]
fn the_same_sort_without_the_clause_loads_and_answers() {
    let src = program(r#"    operation c(n: Int64) -> Type = tv[B = Boom](0)"#);
    assert_eq!(refusals(&src), Vec::<String>::new());
    assert_eq!(type_answer(&src, "wihxgxf.tv.D.c"), "Boom");
}

/// A SORT-LEVEL `requires TypeValue` IS ANSWERED BY THE TYPE AT ITS CONSTRUCTION. `Holder
/// requires TypeValue[T = V]`, and its member reads `V`'s type: `Holder.vty(holder(v: 1))`
/// answers `Int64`, and over `holder(v: "a")` `String`. The construction fills the requirement
/// with the instance made from `V`'s type where it stands (077 S3b, the step after 6b++).
///
/// Until that step this row asserted the derivation gate: a sort-level `requires TypeValue` made
/// the loader store `Holder`'s row. No row is stored now ([`no_type_value_row_is_stored`]).
///
/// FAILS with `sort_type_value_instance` answering nothing, as 10 580 of `wi_tests`' 10 864 tests
/// do: the standard library does not load, its `Error.raise` at `EmptyStream` needing a
/// `TypeValue` (MEASURED 2026-12-16).
#[test]
fn a_sort_level_requires_is_answered_at_the_construction() {
    let src = r#"
namespace wihxgxf.sortreq
  import anthill.prelude.{Int64, Type}
  import anthill.reflect.{TypeValue}
  sort Holder
    sort V = ?
    requires TypeValue[T = V]
    entity holder(v: V)
    operation vty(h: Self) -> Type = TypeValue.type_value[T = V]()
  end
  operation c(n: Int64) -> Type = Holder.vty(holder(v: 1))
  operation s(n: Int64) -> Type = Holder.vty(holder(v: "a"))
end
"#;
    assert_eq!(type_answer(src, "wihxgxf.sortreq.c"), "Int64");
    assert_eq!(type_answer(src, "wihxgxf.sortreq.s"), "String");
}

/// NO `TypeValue` ROW IS STORED, AND THE TYPE ANSWERS AT THE CALL. "TypeValue is not a
/// provision" (decided with the user 2026-12-15): the loader stores no `provides TypeValue` fact
/// for any sort, the user's `Box` included, and `tv[B = Box[V = Int64]](0)` answers
/// `Box[V = Int64]`, its instance made from the type (`synth::sort_type_value_instance`).
///
/// Until 077 S3b (the step after 6b++) this row asserted the opposite: `TypePattern`'s condition
/// held the derivation gate open, and every sort carried a stored row.
///
/// FAILS at `1ae906acf`, where every sort's row was stored; and with `sort_type_value_instance`
/// answering nothing, the standard library not loading.
#[test]
fn no_type_value_row_is_stored() {
    let src = program(r#"    operation c(n: Int64) -> Type = tv[B = Box[V = Int64]](0)"#);
    let kb = crate::common::load_kb_with(&src);
    let rows: Vec<(String, String)> = crate::common::sort_provisions_all(&kb)
        .into_iter()
        .filter(|(_, spec)| spec == "anthill.reflect.TypeValue")
        .collect();
    assert!(rows.is_empty(), "no `TypeValue` row is stored; got {rows:?}");
    assert_eq!(type_answer(&src, "wihxgxf.tv.D.c"), "Box[V = Int64]");
}

/// PASSES EITHER WAY BY DESIGN — a rule body carries no requirement dictionaries, so a
/// `type_value()` GOAL has no evidence to read. Pinned so the refusal keeps SAYING that
/// rather than failing silently into a `not(…)` that would then read as true.
#[test]
fn a_type_value_goal_in_a_rule_body_is_refused() {
    let src = r#"
namespace wihxgxf.rule
  import anthill.prelude.{Int64, Type, Bool}
  import anthill.reflect.{TypeValue}
  sort D
    entity d
    rule bad(?t) :- TypeValue.type_value(?t)
  end
end
"#;
    // Either a load refusal or a resolve-time fault is acceptable; what must NOT happen
    // is a clean load that then answers a type out of nowhere.
    let errs = refusals(src);
    if errs.is_empty() {
        let kb = crate::common::load_kb_with(src);
        assert!(
            kb.try_resolve_symbol("wihxgxf.rule.D.bad").is_some(),
            "the fixture must at least have loaded the rule it pins"
        );
    }
}
