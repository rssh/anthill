## Attributes

- id: WI-20261203-JFXS6-the-refusal-of-set-empty
- created: 2026-12-03T10:21:00Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:21:00Z

- acceptance: cargo-test

- depends_on: WI-20261204-41GH9-proposal-078-s1-providers

- tags: proposal-068

## Description

THE REFUSAL OF `Set.empty()` OFFERS A REPAIR THAT DOES NOT LOAD: with two providers of `Set` (`HashSet`, and `SortedSet` since WI-20261130-C77F3) `Set.insert(Set.empty(), 1)` is WI-20261122-CXR5B's ambiguous dispatch, '… write `[Set = anthill.prelude.HashSet]` (or another of them) in the call's bracket list'; the bracket written, the call is refused again.

MEASURED on ce2c0d1de: `Set.insert(Set.empty[Set = HashSet](), 1)` is refused, '`Hash[T = HashSet.T]`' unresolved (the bracket fixes no `T`); `Set.insert(Set.empty[Set = HashSet, T = Int64](), 1)` is refused, 'insert.s: `HashSet` used at `Set`: … `Hash[T = ?]` beneath it does not hold'. `HashSet.empty[T = Int64]()` loads. With one provider (before C77F3) the call was the generic-provision refusal, whose repair is the provider's own member.

THE DEFAULT IS ALREADY DECIDED FOR MAPS, and a set should take it too (amended with the user 2026-12-03, after WI-20261015-H6323). Library proposal 001-map §Key discipline (user, 2026-11-17): "`Map.empty()` at `K = String` is a hash map, and at a key sort that provides `Ord` and writes no `hash`, a sorted map" — the interface's `empty()` is not ambiguous, the key type's instances choose the provider. That is the ladder the set literal `{}` already takes (WI-20260926-QCJ0B, C77F3's `SortedSet` rung, `typing::set_construction_of`): `HashSet` where the element type provides `Hash`, else `SortedSet` where it provides `Ord`. So `Set.empty()` at a known `T` is built by the ladder's provider, as `{}` at that `T` is, and the ambiguity refusal stays only where `T` provides neither, or where nothing fixes `T`.

DECIDE WITH THE USER, beside the ladder: (a) the bracket repair — `Set.empty[Set = SortedSet, T = Int64, O = Descending]()`, a program choosing against the ladder — loads (the provider's `T` bound from the call's `T` or the type expected, the value converted at the spec), or the refusal offers the provider's own member (`SortedSet.empty[T = …, O = …]()`) where the bracket fixes too little; (b) 001's Open Q 14, decided once for `Set` and `Map`: whether the value the default builds has the provider's type (`HashSet[T = Int64]`) or the interface's, the provider known only to its dictionary. WI-20261118-7ZGNY (001 phase 2b, `SortedMap` and the default map) meets the same question for `Map.empty()`; whichever is decided here is its answer too.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): `Set.empty()` at `T = Int64` (from the call's bracket, and from the type expected) is a `HashSet` and runs (`Set.contains(<it>, 1)` false, after an insert of 1 true); at an element sort that provides `Ord` and no `Hash`, a `SortedSet`, running the same; at an element type with neither, refused at load naming both rungs. The repair the refusal offers loads and runs, at HashSet and at SortedSet (a written `O` against the ladder). CONTROLS: WI-20261122-CXR5B's bracket rows (`Src.make[Src = Ones]()`) unchanged; the set literal's ladder rows (QCJ0B, C77F3, DYA44) unchanged.

