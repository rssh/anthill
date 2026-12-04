## Attributes

- id: WI-20261203-Y8V9P-set-sameelements-as-a-rule
- created: 2026-12-03T10:20:20Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-03T19:05:47Z

- acceptance: cargo-test

- tags: proposal-068

## Description

`Set.sameElements` AS A RULE-BODY GOAL ANSWERS NO SOLUTIONS WHERE IT HOLDS: `rule a() :- Set.sameElements({1, 2}, {2, 1})` answers nothing — a silent false — where `rule e(?x) :- ?x <=> Set.sameElements({1, 2}, {2, 1})` answers `true`.

MEASURED on a7e1f91ee (before WI-20261130-C77F3) and again on dd8189749, at HashSet: the goal above, no solutions; `Set.sameElements(h12(), h12())` (`h12()` a set typed `Set[T = Int64]`), no solutions; `Set.subset({1, 2}, {2, 1})` as a goal, true; `Set.sameElements(a, b) = true` as a goal holds (WI-20261130-C77F3's rows use that spelling). Not diagnosed. `sameElements` is the operation `Set`'s `provides PartialEq[T = Self, eq = sameElements]` binds as its `eq`, which `subset` is not.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): in a rule body `Set.sameElements({1, 2}, {2, 1})` holds, `Set.sameElements({1, 2}, {3})` is refuted, and `not(...)` over the first fails — at a HashSet and at a SortedSet (C77F3's `s123()`). CONTROLS: `?x <=> Set.sameElements(...)` and `Set.subset(...)` as goals unchanged.

## Changes

### 2026-12-03T19:05:31Z — feedback — user

Delivered in bcc9b01c5, with WI-20261015-H6323, whose rows found the cause. A rule-body goal the typer sent through a dictionary (ConcreteApplyWithin) — Set.sameElements over two sets, classified to HashSet.sameElements or SortedSet's — read only the SPELLED op's Bool view, and the body-less view leaves out the eq a carrier's equality dispatches to (is_eq_dispatch_target), which sameElements is. So the goal found no clause and answered nothing. dispatched_bool_relation now asks the dictionary's target as it asks a pinned one (goal_dict_target, kb/resolve.rs). Acceptance rows in wi_h6323_map_readable_test::set_same_elements_as_a_goal_decides: at a HashSet and at a SortedSet (C77F3's s123()), the goal holds, {1, 2} vs {3} is refuted, not(…) over the first fails, a SortedSet against a literal holds; controls ?x <=> Set.sameElements(…) and Set.subset(…) as a goal unchanged. Back-out measured at the row: hSame, tSame, tMixed answer nothing and hNot, tNot hold.

