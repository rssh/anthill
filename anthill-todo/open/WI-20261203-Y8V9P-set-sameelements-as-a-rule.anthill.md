## Attributes

- id: WI-20261203-Y8V9P-set-sameelements-as-a-rule
- created: 2026-12-03T10:20:20Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:20:20Z

- acceptance: cargo-test

- tags: proposal-068

## Description

`Set.sameElements` AS A RULE-BODY GOAL ANSWERS NO SOLUTIONS WHERE IT HOLDS: `rule a() :- Set.sameElements({1, 2}, {2, 1})` answers nothing — a silent false — where `rule e(?x) :- ?x <=> Set.sameElements({1, 2}, {2, 1})` answers `true`.

MEASURED on a7e1f91ee (before WI-20261130-C77F3) and again on dd8189749, at HashSet: the goal above, no solutions; `Set.sameElements(h12(), h12())` (`h12()` a set typed `Set[T = Int64]`), no solutions; `Set.subset({1, 2}, {2, 1})` as a goal, true; `Set.sameElements(a, b) = true` as a goal holds (WI-20261130-C77F3's rows use that spelling). Not diagnosed. `sameElements` is the operation `Set`'s `provides PartialEq[T = Self, eq = sameElements]` binds as its `eq`, which `subset` is not.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): in a rule body `Set.sameElements({1, 2}, {2, 1})` holds, `Set.sameElements({1, 2}, {3})` is refuted, and `not(...)` over the first fails — at a HashSet and at a SortedSet (C77F3's `s123()`). CONTROLS: `?x <=> Set.sameElements(...)` and `Set.subset(...)` as goals unchanged.

