## Attributes

- id: WI-20261130-C77F3-sortedset-does-not-provide-set
- created: 2026-11-30T15:38:33Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T15:38:33Z

- acceptance: cargo-test

- depends_on: WI-20260926-QCJ0B-set-s-operations-have-no

- tags: proposal-068

## Description

`SortedSet` DOES NOT PROVIDE `Set`, SO THE SET LADDER HAS NO ORDERED RUNG: a set of an element type with `Ord` and no `Hash` cannot be built or called through `Set`.

DECIDED WITH THE USER 2026-11-30 on WI-20260926-QCJ0B: `Set` is a spec its providers implement, with no implementation of its own; every operation but `empty` is dispatched on its first argument; `empty` is the identity each provider supplies; the set literal at `Set[T = X]` is built by `HashSet` where `X` provides `Hash`, else by `SortedSet` where `X` provides `Ord`, else refused at load. This ticket is the ordered provider.

WHY IT IS NOT ONE TODAY. sortedset.anthill, 'AND NO `provides Set` EITHER, deliberately': it has no `subset` / `intersection` / `difference` (its note says `member`, stale: the operation is `contains` since WI-939), and under a coarse `WeakOrd` it stores classes and its `union` keeps the left operand's representative, so `union` is not commutative and `Set`'s laws do not hold there.

WORK. `subset`, `intersection`, `difference` on `SortedSet`; the element walk WI-20260926-QCJ0B adds to `Set`; `provides Set[…]` with its members. DECIDE WITH THE USER: `Set` provided only where `O` is an `Ord` (a provision conditioned on the named slot), or at every `WeakOrd` with the class reading stated. The second argument of each two-set operation is any `Set` (decided on QCJ0B): a `SortedSet` member reads a set of another provider through the walk and may take its own path for its own kind.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): `Set.insert` / `contains` / `union` / `intersection` / `difference` / `subset` / `eq` called on a `SortedSet` value through `Set`, in an operation body and in a rule body, each answering its value; a mixed `eq` of a `HashSet` and a `SortedSet` holding the same elements holds, and `not(...)` over it fails; `Set`'s laws over `empty()` at `SortedSet`'s carrier, driven or their status measured. CONTROLS: the `SortedSet` suites (wi456_*, wi844_*) unchanged; the coarse-`WeakOrd` rows as the decision above says.

