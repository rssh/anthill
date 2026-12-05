## Attributes

- id: WI-20261204-HHHCD-proposal-078-s0-a-provision-is
- created: 2026-12-04T16:36:01Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-05T08:41:45Z

- acceptance: cargo-test

- tags: proposal-078

## Description

PROPOSAL 078 S0: A PROVISION IS A CANDIDATE WHERE ITS CONDITIONS HOLD — every head-matching provision's conditions are resolved before candidates are ranked (docs/proposals/078-conditional-default-providers.md §2, §6 S0; decided with the user 2026-12-04: "if we want conditions working, then before; after it is useless"). It is what 058 §3.6 and §3.8 already state ("a default only ever chooses among candidates that already resolved"; "a condition admits, it never ranks") and the resolver does not do.

TODAY `typing::synth::resolve_inner` collects every provision whose HEAD matches, ranks them (bracket, own provision, specificity, default rung) and commits to one; only then are the chosen one's conditions and its provider's own `requires` resolved, an unmet one being the refusal (WI-869). MEASURED on bcc9b01c5: `ViaRed provides Desc[T = Box[T = E]] :- Red[T = E]` beside `ViaBlue … :- Blue[T = E]`, `Int64` providing `Red` only — `Desc.describe(box(v: 1))` is refused as an ambiguous dispatch; `ViaRed` alone answers 10.

THE RULE. A candidate is a provision whose head matches the goal and whose conditions — its `:-` and its provider's own `requires`, at the goal's bindings — resolve. A condition answers in three values, as type checking already answers a spec goal (`InstanceVerdict` in `kb/typing/provider_constraint.rs`): HOLDS — a candidate; REFUTED (`NoMatch`) — none; UNDECIDED — it ties (`Ambiguous`), its chain re-enters its goal (`Cyclic`), or its carrier is not known — an ERROR naming the candidate and why its condition is undecided, never a dropped candidate and never a held one. Ranking and the `Ambiguous` refusal apply to the candidates that remain. Where none remains, the refusal names each head-matching provision with its unmet condition (today: the chosen one's).

THE SEAL. A later provision that makes a condition of a SEALED call hold — a `Hash` at a stdlib type that had none, making `HashSet` a candidate at a sealed dispatch there — changes how a sealed body reads and is refused (`ChangesSealedCode`, kernel-language §8.3). `kb/typing/sealed.rs::provisions_that_change_a_sealed_dispatch` compares the answer at the provision's OWN head; MEASURE FIRST whether it already refuses a provision where no sealed one answered before, and add the refusal if it does not.

SPEC: kernel-language §8.7 *Which one a call gets* — candidates are counted once their conditions hold.

ACCEPTANCE (every row driven, its back-out named at its site): the ViaRed/ViaBlue probe answers 10; with neither condition met, refused naming both unmet conditions; a condition that ties is an error naming the tie (not the next candidate answering); a condition whose chain re-enters its goal is an error; the sealed-condition row above refused; the existing tie rows (CXR5B, wi860, wi_9wvt7) unchanged, or moved with the reason written at the row. A full-workspace run after /code-review.

## Changes

### 2026-12-04T17:13:57Z — feedback — user

EXTERNAL REVIEW 2026-12-04, answered with the user the same day (078 §2 and §6 S0 amended). (1) CONDITIONS BY SPECIFICITY TIER, not every head-matching provision's: a provision's conditions are asked where no strictly more specific head-matching provision holds, the most specific first. Same answers wherever every condition asked is decided; it never asks a dominated provision. It keeps wi_9wvt7_review5_test::a_refinements_condition_takes_the_refinements_provision working: at Desc[T = Dog] the more specific Dog holds and AnimalDesc (whose condition is Desc[T = Dog] again) is not asked, so no Cyclic. A cycle with no independent answer (AnimalDesc without Dog's provision), or among provisions of one tier, stays the error. The least-fixpoint alternative was considered and not taken. (2) NoMatch CARRIES TWO TIES TODAY: kb/typing/synth.rs returns NoMatch where two named requirements of the scope both answer and nothing names one (scope_requirement_tie, WI-20261013-50ZMN) and for a contested frame slot (contested_slot_refusal). FIRST give them an undecided result of their own, so NoMatch means only that no provider answers; only then may NoMatch eliminate a candidate. ADDED ROWS: the AnimalDesc test unchanged with no cycle reported; AnimalDesc alone refused as a cycle; a same-tier cycle refused; a scope tie inside a candidate's condition refused as undecided, not the candidate dropped.

### 2026-12-04T20:06:15Z — feedback — user

SECOND REVIEW (session anthill-52), 2026-12-04, answered with the user (078 §2 and §6 S0 amended). (1) NOT AVAILABLE replaces 'refuted': a condition holds, is not available (no provision answers it, judged over everything loaded; NoMatch once its ties are taken out), or is undecided (a tie, a cycle, an unbound variable). (2) A MORE SPECIFIC PROVISION WHOSE CONDITION IS NOT AVAILABLE HANDS THE CALL TO A LESS SPECIFIC ONE, and only then. Example: Desc[T = Box[T = Int64]] :- Foo with no Foo, so the generic Desc[T = Box[T = E]] answers. Today the specific provision is chosen and its unmet condition is the refusal (WI-869). An undecided condition is the error, never a fall-through. (3) TIER DEFINED: a provision's conditions are asked unless a strictly more specific head-matching provision is a candidate; specificity is a partial order (maximal_candidates). ADDED ROWS: the fall-through and its undecided counterpart; an undecided condition of a dominated provision does not refuse the call.

