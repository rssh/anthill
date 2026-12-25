## Attributes

- id: WI-20261225-4AJ2B-a-fact-of-an-anthill-reflect
- created: 2026-12-25T07:45:09Z

- status: Open
- status_agent: user
- status_at: 2026-12-25T07:45:09Z

- acceptance: cargo-test

## Description

A FACT OF AN `anthill.reflect` ENTITY WRITTEN BY POSITION IS STORED AS WRITTEN — so every goal and reader that names its fields misses it, and a goal written by position misses every fact written by name. A positional argument fills the declared fields not given by name, in declared order, and the two spellings are one fact; for these entities they are two. Found 2026-12-22 measuring WI-20261221-0H36M; filed with the user 2026-12-25 as a bug ("Covariant(sort: ?s, param: ?p) - should include Box. File a bug").

  namespace pos.b1
    import anthill.prelude.{Int64}
    import anthill.reflect.typing.{Covariant}
    sort Box
      sort T = ?
      entity mk(v: T)
    end
    entity Pair2(a: Int64, b: Int64)
    fact Pair2(1, 2)
    fact Covariant(Box, T)
  end

MEASURED 2026-12-25 (the debug CLI, `anthill query --path`, at 007e17fc3):

  Pair2(a: ?a, b: ?b), Pair2(?a, ?b)       both find 1, 2
  Covariant(sort: ?s, param: ?p)           the library's 12 facts, NOT Box
  Covariant(?s, ?p)                        Box only, none of the library's 12

THE CONTROLS, each normalized and found both ways: the program's own entity with the same `Symbol` fields (`entity Mark(sort: Symbol, param: Symbol)`, `fact Mark(Box, T)`); the same entity declared in another file of the program and imported. Measured 2026-12-22 the same in a load after the library's and in one call over both.

THE CAUSE: `KnowledgeBase::positional_to_named_plan` (`kb/resolve.rs:11881`) answers `Skip` for every functor whose qualified name starts with `anthill.reflect.`, written for the reflect `Expr` / `Pattern` meta-constructors (`ho_apply`, `match_expr`, …), whose positional shape is their encoding ("mirrors the loader's exclusion"). The prefix takes in every entity declared there — the relations a program writes and asks (`Covariant`, `DefaultProvider`, …, in `reflect/typing.anthill`) and the loader's records. Both of the loader's conversions read it (`kb/load.rs` 27458 and 35415), and runtime lowering does too. The fix is presumably to name the forms the exclusion is for (`node_occurrence::ReflectForm`, the `Pattern` constructors), not the namespace; which entities keep their positional shape is to be measured at the fix, not assumed.

BESIDE IT: `DefaultProvider` written by position is refused at load since WI-20261221-0H36M's first batch (e43b893ee, `MalformedMark::Positional`), because of this — once a positional mark reads as the named one, that refusal is to be reconsidered there. Whether a program may write the loader's own records (`OperationInfo`, `ProvisionMemberInfo`) is a separate question (0H36M).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh), each driven: with `fact Covariant(Box, T)`, `Covariant(sort: ?s, param: ?p)` finds Box beside the library's facts and `Covariant(?s, ?p)` finds all of them; a `DefaultProvider` mark written by position picks its provider as the named one does (or its refusal is kept, said at the site); THE CONTROLS, a reflect `Expr` / `Pattern` form keeps its positional encoding (the reflect-form suites unchanged), and a program's own entity reads as before; scripts/test.sh and scripts/families.sh green.

