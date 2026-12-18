## Attributes

- id: WI-20261217-R4G9V-partialord-s-gt-gte-lt-lte
- created: 2026-12-17T03:04:14Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-17T11:58:01Z

- acceptance: cargo-test

- tags: typing

## Description

PARTIALORD'S gt/gte/lt/lte DEFAULTS STOP REACHING INTO WeakOrd (decided with the user 2026-12-17: "we should move gt/lt defaults to the sort where compare is defined … or have them depend on partialCompare"; "if it is declared [in PartialOrd], they should depend on partialCompare").

TODAY `stdlib/anthill/prelude/ordered.anthill` declares on `PartialOrd` `gt(a: T, b: T) -> Bool requires WeakOrd[T] = Int64.gt(WeakOrd.compare(a, b), 0)` and three like it: a default in `PartialOrd` written from an operation of another spec. That is what made kernel-language §8.7 need its default-body rule, and what makes the ordering tower cyclic: `WeakOrd requires PartialOrd[T]`, and `PartialOrd`'s defaults require `WeakOrd[T]`. Library proposal 004 designed `PartialOrd` with its own `partialCompare(a, b) -> Option[Int64]` and gt/lt derived from it; WI-644 shipped without it ("the Option-compare refinement is a follow-up"), WI-1109 dropped that note, and no ticket carried it.

THE RULE: a default in `PartialOrd` is written only from `PartialOrd`'s own operations.

ONE OF TWO OPTIONS, chosen with the user at the start of the work:
(A) `PartialOrd`'s four have no default. `WeakOrd` defines them from `compare` and provides `PartialOrd` with them bound — `WeakOrd provides PartialOrd[T = T, gt = WeakOrd.gtByCompare, …]` in place of `requires PartialOrd[T]`.
(B) `PartialOrd` declares `partialCompare(a, b) -> Option[Int64]` (`none` = unordered) and its four defaults are written from it. `Float`'s `partialCompare` is IEEE (a NaN operand gives `none`); a carrier with `compare` gets `partialCompare = some(compare(a, b))`, from `WeakOrd`'s provision of `PartialOrd` or written by the carrier.

MEASURED FOR (A), 2026-12-17, with the stdlib edited (not committed):
- The stdlib loads. `Pair`'s own `provides PartialOrd[Self] :- WeakOrd[A], WeakOrd[B]` was removed, so its `PartialOrd` comes from `WeakOrd`.
- A carrier writing only `provides WeakOrd` (or only `provides Ord`) and `compare` loads; its `gt` resolves to `WeakOrd.gtByCompare` (forwarded provisions carry the bindings), and `WeakOrd`'s own `max` answers.
- BUT calling that `gt` dies: "dispatching dict for anthill.prelude.WeakOrd.compare has arity 2 but its requires chain wants 1 slot(s)". `gtByCompare` is entered with the `PartialOrd` dictionary as `__req_self`, and its call `compare(a, b)` reads it as a `WeakOrd` dictionary. The layout fix: a dictionary of a spec obtained through another spec's `provides` (a conversion) carries the dictionary it was obtained from, and that spec's bound members are entered with it (operation-call-model.md §2.3, provider half) — possible now that `WeakOrd` no longer contains `PartialOrd`. (B)'s bound `partialCompare` meets the same gap unless the carrier writes it.
- A carrier writing BOTH `provides PartialOrd` and `provides WeakOrd` with `compare` alone is refused at load ("provides PartialOrd but supplies no gt"): its written row keeps precedence over the derived one (fill silence). Such fixtures drop their `provides PartialOrd` line — `wi_sm910`'s `Point` fixtures and others among the 19 test files that write both; count them first.
- Earlier, the plain swap of `requires PartialOrd[T]` for `provides PartialOrd[T = T]`, defaults kept: anthill-core 12 541 passed / 5 failed, the five pinning the old declaration (`wi_bvg8m` ×1, `wi_zvpxs` ×3, `wi1110::an_ord_carrier_still_owes_eq`).

ALSO: kernel-language.md's ordering-tower examples and §8.7's `PartialOrd.gt` example (the default-body rule then has no stdlib instance, and its example becomes a user program's), library proposal 007, `ordered.anthill`'s header comments. operation-call-model.md §1.2's note, §16.4 and WI-20261216-P0R3N item (5) point here for the tower change. scaland loads the same stdlib, so its suite runs too.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the chosen option; `Float`, `Int64`, `Pair`, a compare-only `WeakOrd` carrier and an `Ord`-only carrier each answer gt/gte/lt/lte/max/min, driven through generic callers holding `PartialOrd`, `WeakOrd` and `Ord`; the layout row's back-out measured (the arity error returns); the migrated fixtures listed; full gate green, `scripts/families.sh` green, scaland `sbt testFull` green.

## Changes

### 2026-12-17T11:57:54Z — feedback — user

Delivered e056f5fe8. Option (B), decided with the user 2026-12-17: PartialOrd declares partialCompare(a, b) -> Option[Int64] and writes gt/gte/lt/lte from it; WeakOrd provides PartialOrd[T = T, partialCompare = WeakOrd.partialCompareByCompare] in place of requires PartialOrd[T], so a carrier writing compare (or providing only Ord) has the comparisons; Float writes an IEEE partialCompare; Int64/String/BigInt keep their host gt and bind partialCompare to WeakOrd's. Making WeakOrd's provision run took a language rule (kernel-language §5.1, approved by the user): S provides X gives X at the types where S holds, and only there — a spec provision that binds an operation is conditioned on its provider, its dictionary carries the carrier's own S. A type writing its own version of an operation it reaches through such a provision is refused at load until WI-20261216-P0R3N (its item 6). Tests: wi_r4g9v_provides_holds_where_its_provider_does_test, back-outs in its header.

