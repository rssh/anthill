## Attributes

- id: WI-20261204-DVHYW-proposal-078-s2-the-set
- created: 2026-12-04T16:36:28Z

- status: Open
- status_agent: user
- status_at: 2026-12-04T16:36:28Z

- acceptance: cargo-test

- depends_on: WI-20261204-41GH9-proposal-078-s1-providers

- tags: proposal-078

## Description

PROPOSAL 078 S2: THE SET LITERAL IS BUILT BY THE LADDER, AND TYPED AT THE INTERFACE — the typer's ladder (`typing::set_construction_of`, `declared_element_type`'s rung) retired (docs/proposals/078-conditional-default-providers.md §3, §3.4, §6 S2). Needs S1.

`{}` and `{1, 2}` at an element type are built by the provider the ladder chooses at `Set[T = …]` (S0's candidates, S1's preference facts), as `Set.empty()` is, instead of the Rust-coded "HashSet where `Hash`, else SortedSet where `Ord`" (QCJ0B, C77F3). The literal's value has the interface's type, `Set[T = Int64]` (§3.4, decided with the user 2026-12-04). MEASURED on 384969ca2: today the literal is typed at its provider — `let s = {1, 2}` then `HashSet.insert(s, 3)` loads — and a value typed `Set[T = Int64]` is refused at `HashSet.insert` ("expected `HashSet[T = Int64]`, got `Set[T = Int64]`"). So this stage CHANGES the literal's type: a program that used a literal as a `HashSet` names the provider instead.

ACCEPTANCE (every row driven): the literal's rows (QCJ0B, C77F3, DYA44) unchanged where they use the literal as a `Set`, rewritten to name the provider where they use it as a `HashSet`, each rewrite listed; `{1, 2}` typed `Set[T = Int64]`; at an `Ord`-only element a `SortedSet` runs underneath; at an element with neither, refused naming both conditions (no longer the typer's own message); the retired functions gone, not bypassed. A full-workspace run after /code-review.

