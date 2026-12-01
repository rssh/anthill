## Attributes

- id: WI-20261201-TX62Q-wi-650-s-check-has-no-target
- created: 2026-12-01T09:54:40Z

- status: Open
- status_agent: user
- status_at: 2026-12-01T09:54:40Z

- acceptance: cargo-test

## Description

WI-650'S CHECK HAS NO TARGET LEFT, and where a program reaches it the defect is reported twice: `check_eq_override_backing` (TypeError::EqOverrideUnbacked, 'Eq override declared but unimplemented') refuses a comparison through a carrier's own eq that nothing implements, and Map was the carrier it was written for. Since WI-20261129-ZY2BQ Map's eq is written in its provision, and no stdlib carrier reaches the check.

MEASURED 2026-12-01 on ZY2BQ's tree: a user carrier `sort Bag { entity bag(n: Int64); provides PartialEq[T = Self]; provides Eq[T = Self]; operation eq(a: Self, b: Self) -> Bool }` with `operation same(a: Bag, b: Bag) -> Bool = eq(a, b)` reports '`Bag.eq` has no definition: no body, no @[host_implemented] claim, no builtin and no clause defines it …' at the declaration and, beside it, 'Eq override declared but unimplemented' at the comparison: two errors for one defect. eq_derive reads the same predicate (`typing::sorts_with_unbacked_eq`, its `unbacked_eq` set), now with nothing in it for a program that loads.

WHAT IS ASKED. Delete the check and what only it reads (check_eq_override_backing, carrier_has_unbacked_eq_override, TypeError::EqOverrideUnbacked, eq_derive's unbacked_eq / sorts_with_unbacked_eq), or show a program that reaches the check and nothing else refuses, keep it for that, and say so at its site.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the Bag program reports its defect once; map_eq_error_test's a_carriers_unimplemented_eq_is_refused still refuses it; every other suite as before.

