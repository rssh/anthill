## Attributes

- id: WI-20261130-C77F3-sortedset-does-not-provide-set
- created: 2026-11-30T15:38:33Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-03T07:32:22Z

- acceptance: cargo-test

- depends_on: WI-20260926-QCJ0B-set-s-operations-have-no

- tags: proposal-068

## Description

`SortedSet` DOES NOT PROVIDE `Set`, SO THE SET LADDER HAS NO ORDERED RUNG: a set of an element type with `Ord` and no `Hash` cannot be built or called through `Set`.

DECIDED WITH THE USER 2026-11-30 on WI-20260926-QCJ0B: `Set` is a spec its providers implement, with no implementation of its own; every operation but `empty` is dispatched on its first argument; `empty` is the identity each provider supplies; the set literal at `Set[T = X]` is built by `HashSet` where `X` provides `Hash`, else by `SortedSet` where `X` provides `Ord`, else refused at load. This ticket is the ordered provider.

WHY IT IS NOT ONE TODAY. sortedset.anthill, 'AND NO `provides Set` EITHER, deliberately': it has no `subset` / `intersection` / `difference` (its note says `member`, stale: the operation is `contains` since WI-939), and under a coarse `WeakOrd` it stores classes and its `union` keeps the left operand's representative, so `union` is not commutative and `Set`'s laws do not hold there.

WORK. `subset`, `intersection`, `difference` on `SortedSet`; the element walk WI-20260926-QCJ0B adds to `Set`; `provides Set[…]` with its members. DECIDE WITH THE USER: `Set` provided only where `O` is an `Ord` (a provision conditioned on the named slot), or at every `WeakOrd` with the class reading stated. The second argument of each two-set operation is any `Set` (decided on QCJ0B): a `SortedSet` member reads a set of another provider through the walk and may take its own path for its own kind.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): `Set.insert` / `contains` / `union` / `intersection` / `difference` / `subset` / `eq` called on a `SortedSet` value through `Set`, in an operation body and in a rule body, each answering its value; a mixed `eq` of a `HashSet` and a `SortedSet` holding the same elements holds, and `not(...)` over it fails; `Set`'s laws over `empty()` at `SortedSet`'s carrier, driven or their status measured. CONTROLS: the `SortedSet` suites (wi456_*, wi844_*) unchanged; the coarse-`WeakOrd` rows as the decision above says.

## Changes

### 2026-12-03T07:30:53Z — feedback — user

Delivered in ce2c0d1de. Decided with the user 2026-12-02: Set is provided only where the provider a SortedSet's type binds at O is a full Ord (option A), through a new condition form on a named slot's provider, `provides Set[T = T] :- O: Ord[T]` (the user chose the language extension over providing at every WeakOrd); a condition's binding its spec does not declare is now refused (the user's second decision); the tree's same-ordering union is renamed `merge` and `union` is Set's, taking any Set second (the user's third decision; a binding `union = unionSet` beside an own `union` is an ambiguous dispatch by the existing rule). The literal ladder gained its SortedSet rung. Spec text approved by the user (kernel-language §2 literal row, §8 conditional provisions, §8 equality paragraph). /code-review findings fixed in the same commit, each a row (a where member's frame panicked; a requirement in scope answered a slot goal; the contract check read a slot condition as plain; the direct call's refusal named a selection never written; an unreadable slot was dropped silently). Left for WI-20261130-DYA44: a literal at SortedSet[T = Int64, O = Descending] is refused (the desugar builds at the element's own Ord). Pre-existing, reported to the user, not changed: Set.sameElements(...) as a rule-body GOAL answers no solutions even when true (a7e1f91ee, HashSet too); a rule body passing a two-set member's result to an operation's Set parameter dies in the bridge's internal-error debug assertion (HashSet too, VB19N's shape); the bracket Set.empty[Set = HashSet, T = Int64]() the two-provider refusal offers fails one step later. Gate 13238 / 0 / 26, families green, scaland 816 + 51 + 1.

