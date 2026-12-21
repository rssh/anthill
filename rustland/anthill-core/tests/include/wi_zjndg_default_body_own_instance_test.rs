//! WI-20261205-ZJNDG — a spec's default body calls its siblings through the instance it was
//! entered with, whatever else provides the spec at its carrier (kernel-language §5, "A spec's
//! DEFAULT BODY is not such a dispatch"; proposal 073 §3). `Additive.sub(a, b) = add(a, neg(b))`
//! typed beside a witness at every type, `AnyAdd provides Additive[T = E]`, had its `add` and
//! `neg` pinned to `AnyAdd`'s members: the typer asked for the body's own instance only where the
//! dispatch at the body's carrier found nothing, and a provider at every type is found there.
//! So `sub` at a carrier with members of its own ran `AnyAdd`'s. Found by the typer oracle
//! (`ANTHILL_TYPER_ORACLE=1`, `wi_05zqe`'s `a_witness_at_every_type_answers_a_builtin_operator`):
//! the sealed body deferred to its dictionary and typed again it pinned.
//!
//! The library sealed first, as the product loads it, its bodies are not typed again beside the
//! program, so the shared base answered right before the fix and passes either way by design;
//! one call over the library and the program types `sub` beside `AnyAdd`, and is the row that
//! drives it, by name.
//!
//! BACK-OUT, MEASURED (2026-12-21, the own-instance question asked only of a carrier parameter,
//! as before): the one-call row answers 5 where 2 is asserted; the shared-base row passes.

const MONEY: &str = "namespace wizjndg.own
  import anthill.prelude.{Int64, Additive}
  sort AnyAdd
    sort E = ?
    provides Additive[T = E]
    operation add(a: E, b: E) -> E = a
    operation neg(a: E) -> E = a
    operation zero() -> E = zero()
  end
  sort Money
    entity Money(c: Int64)
    provides Additive[T = Money]
    operation add(a: Money, b: Money) -> Money = Money(c: a.c + b.c)
    operation neg(a: Money) -> Money = Money(c: 0 - a.c)
    operation zero() -> Money = Money(c: 0)
  end
  operation diff() -> Int64 = Additive.sub(Money(c: 5), Money(c: 3)).c
end
";

/// `Money` writes `add` and `neg` and no `sub`, so `Money(5) - Money(3)` through `Additive.sub`'s
/// default body is `Money.add(Money(5), Money.neg(Money(3)))`: 2. `AnyAdd`'s `add` answers its
/// first argument, so a body pinned to it answers 5. CONTROL, in the product's order: passes
/// either way by design.
#[test]
fn a_default_body_beside_a_witness_at_every_type_runs_the_carriers_own_members() {
    assert_eq!(crate::common::run_int64(MONEY, "wizjndg.own.diff"), Ok(2));
}

/// The same program in one call over the library and itself — `Additive.sub`'s body typed beside
/// `AnyAdd`. NOT THE RECIPE, BY NAME: `LoadRecipe::OneShot` is the case, and the gate runs the
/// shared base.
#[test]
fn in_one_call_with_the_library_the_default_body_runs_the_carriers_own_members() {
    let (kb, _) = crate::common::expect_loaded(crate::common::recipe_load(
        &[MONEY],
        None,
        anthill_core::kb::load::LoadOptions::default(),
        crate::common::LoadRecipe::OneShot,
        |_| {},
    ));
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let ran = interp
        .call("wizjndg.own.diff", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(
        matches!(ran, Ok(anthill_core::eval::Value::Int(2))),
        "`Money(5) - Money(3)` through `Additive.sub`: {ran:?}"
    );
}
