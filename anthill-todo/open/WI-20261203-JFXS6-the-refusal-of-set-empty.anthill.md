## Attributes

- id: WI-20261203-JFXS6-the-refusal-of-set-empty
- created: 2026-12-03T10:21:00Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:21:00Z

- acceptance: cargo-test

- tags: proposal-068

## Description

THE REFUSAL OF `Set.empty()` OFFERS A REPAIR THAT DOES NOT LOAD: with two providers of `Set` (`HashSet`, and `SortedSet` since WI-20261130-C77F3) `Set.insert(Set.empty(), 1)` is WI-20261122-CXR5B's ambiguous dispatch, '… write `[Set = anthill.prelude.HashSet]` (or another of them) in the call's bracket list'; the bracket written, the call is refused again.

MEASURED on ce2c0d1de: `Set.insert(Set.empty[Set = HashSet](), 1)` is refused, '`Hash[T = HashSet.T]`' unresolved (the bracket fixes no `T`); `Set.insert(Set.empty[Set = HashSet, T = Int64](), 1)` is refused, 'insert.s: `HashSet` used at `Set`: … `Hash[T = ?]` beneath it does not hold'. `HashSet.empty[T = Int64]()` loads. With one provider (before C77F3) the call was the generic-provision refusal, whose repair is the provider's own member.

DECIDE WITH THE USER: make the bracket repair load (the provider's `T` bound from the call's `T` or the type expected, and the value converted at the spec), or have the refusal offer the provider's own member (`HashSet.empty[T = …]()`) where the provider has a requirement the bracket does not fix.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): the repair the refusal offers loads and runs (`Set.contains(<it>, 1)` false, after an insert of 1 true), at HashSet and at SortedSet. CONTROL: WI-20261122-CXR5B's bracket rows (`Src.make[Src = Ones]()`) unchanged.

