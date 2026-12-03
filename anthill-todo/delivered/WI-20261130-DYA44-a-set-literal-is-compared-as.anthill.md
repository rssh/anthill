## Attributes

- id: WI-20261130-DYA44-a-set-literal-is-compared-as
- created: 2026-11-30T15:38:45Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-03T10:05:38Z

- acceptance: cargo-test

- depends_on: WI-20260926-QCJ0B-set-s-operations-have-no, WI-20261130-C77F3-sortedset-does-not-provide-set

- tags: proposal-068

## Description

A SET LITERAL `{…}` IS COMPARED AS IT IS WRITTEN, NOT AS A SET: `{1, 2} = {2, 1}` answers no solutions in a rule body and `not(...)` over it proves a falsehood; in an operation body the literal builds a `Set` with no carrier.

DECIDED WITH THE USER 2026-11-30 on WI-20260926-QCJ0B: the literal at `Set[T = X]` is desugared by typing through a LADDER: `HashSet` where `X` provides `Hash`, else `SortedSet` where `X` provides `Ord`, else a LOAD ERROR naming `X`, `Hash` and `Ord`, with the repair (give `X` one, or name a provider). NO list-backed fallback (user: inefficient). QCJ0B lands an interim first: a rule-body comparison over a literal is UNDECIDED, not false; this ticket replaces it.

MEASURED 2026-11-30 on 0441d9975: `rule l1() :- {1, 2} = {2, 1}` no solutions; `rule l3() :- not({1, 2} = {2, 1})` true; `rule l2() :- {1, 2} = {1, 2}` true. The literal stays a reflect `SetLiteral` term (convert.rs `BuildFrame::SetLiteral`; eval.rs dedups it structurally). In an operation body `Set.contains({1, 2}, 1)` loaded and died 'operation has no body: Set.contains' (WI-20261017-CK7PP's note on QCJ0B).

WORK. Typing builds the literal through the ladder's provider, `empty` then `insert` per element, in an operation body and in a rule body (a goal argument is a value, 068 §1); where no type is written, the element type is read from the elements. The value codec (term_ser, WI-20261125-SCPW9): a value at `Set` read through the ladder and written from any provider's value; the `Set.insert` / `Set.empty` chain (`SET_EMPTY`) retired. DECIDE WITH THE USER: a literal at a place typed by a provider (`SortedSet[T = String, O = ByLength]`) builds through that provider (kernel-language §4.6's 'a position declares an element type when its expected type is headed by the literal's own collection' names `Set` only). Spec text, wording with the user before it changes: kernel-language §2's literal row ('desugared by typing to concrete constructors'), §8.3's `eq({1,2}, {2,1})` and `some({1,2}) = some({2,1})` sentences.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): `{1, 2} = {2, 1}` holds and `not(...)` over it fails, in a rule body and in an operation body; `{1, 2}` at `Set[T = Int64]` is a `HashSet`, at an `X` with `Ord` and no `Hash` a `SortedSet` ordered by `X`'s `Ord`, at a `Y` with `Eq` alone a load error naming `Y`; `wi_scpw9_set_map_spec_values_test`'s set rows restated. CONTROLS: `ListLiteral` and `TupleLiteral` unchanged; QCJ0B's interim rows now answer their truth.

## Changes

### 2026-11-30T20:57:43Z — feedback — user

2026-11-30: the LADDER part moved into WI-20260926-QCJ0B (decided with the user): the typer desugars a set literal to HashSet's construction there, in operation and rule bodies. What stays here: the SortedSet rung (after WI-20261130-C77F3), a literal at a place typed by a provider, and the value codec (term_ser's Set.insert / Set.empty chain).

### 2026-12-03T07:33:50Z — feedback — user

2026-12-03: the SortedSet rung landed with WI-20261130-C77F3 (ce2c0d1de): a literal of an element type with an Ord and no Hash is a SortedSet ordered by that Ord, and the refusal names both rungs. What stays here: (1) a literal at a place typed by a provider, measured on ce2c0d1de: `let s: SortedSet[T = Int64, O = Descending] = {1, 3, 2}` is refused ('expected SortedSet[T = Int64, O = Descending], got SortedSet[T = Int64, O = Int64]') — desugar_set_literal builds SortedSet.empty[T = elem]() and its recv_type without the expected type's O, and the rung asks Ord of the element where SortedSet[O = W] needs only W's WeakOrd (found by /code-review on C77F3); the decision the description names is still the user's; (2) the value codec (term_ser's Set.insert / Set.empty chain), now with two providers to read and write.

### 2026-12-03T10:05:25Z — feedback — user

Delivered in dd8189749. Decided with the user 2026-12-03: a set literal at a place typed by a provider is built by that provider at the parameters the place writes (SortedSet[T = Int64, O = Descending]), the provider's own requires asked, not the ladder's rung. The codec reads a value at Set as the chain of the provider the literal's ladder selects (HashSet, or SortedSet at the element's own Ord), paired by default, and writes it from any stdlib provider's value (either chain, Set.insert read; a running HashSet or SortedSet; a pair); as_instance pairs a set at Set; a chain from Set.empty() is refused. Spec approved by the user (kernel-language §2, §4.6; proposal 021 Sets, refined after the review). /code-review's findings fixed, each a row. Pre-existing, reported: a decoded set is a stored chain a host call hands unevaluated (as a decoded map's). Gate 13246 / 0 / 26, families green.

