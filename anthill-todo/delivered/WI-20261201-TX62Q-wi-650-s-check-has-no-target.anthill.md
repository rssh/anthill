## Attributes

- id: WI-20261201-TX62Q-wi-650-s-check-has-no-target
- created: 2026-12-01T09:54:40Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-02T02:57:11Z

- acceptance: cargo-test

## Description

WI-650'S CHECK HAS NO TARGET LEFT, and where a program reaches it the defect is reported twice: `check_eq_override_backing` (TypeError::EqOverrideUnbacked, 'Eq override declared but unimplemented') refuses a comparison through a carrier's own eq that nothing implements, and Map was the carrier it was written for. Since WI-20261129-ZY2BQ Map's eq is written in its provision, and no stdlib carrier reaches the check.

MEASURED 2026-12-01 on ZY2BQ's tree: a user carrier `sort Bag { entity bag(n: Int64); provides PartialEq[T = Self]; provides Eq[T = Self]; operation eq(a: Self, b: Self) -> Bool }` with `operation same(a: Bag, b: Bag) -> Bool = eq(a, b)` reports '`Bag.eq` has no definition: no body, no @[host_implemented] claim, no builtin and no clause defines it …' at the declaration and, beside it, 'Eq override declared but unimplemented' at the comparison: two errors for one defect. eq_derive reads the same predicate (`typing::sorts_with_unbacked_eq`, its `unbacked_eq` set), now with nothing in it for a program that loads.

WHAT IS ASKED. Delete the check and what only it reads (check_eq_override_backing, carrier_has_unbacked_eq_override, TypeError::EqOverrideUnbacked, eq_derive's unbacked_eq / sorts_with_unbacked_eq), or show a program that reaches the check and nothing else refuses, keep it for that, and say so at its site.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the Bag program reports its defect once; map_eq_error_test's a_carriers_unimplemented_eq_is_refused still refuses it; every other suite as before.

## Changes

### 2026-12-02T02:57:08Z — feedback — user

Implemented 2026-12-02 (a3b165587). DECIDED WITH THE USER: (1) delete WI-650's check and everything only it reads (check_eq_override_backing, EqOverrideUnbacked, carrier_has_unbacked_eq_override, its channels, eq_derive's unbacked_eq). (2) Review found the one shape only it refused that can have values: a sort whose values the HOST makes (Map before ZY2BQ, Function, Cell, the scalars, tuples). Its own eq left undefined is now refused at its DECLARATION (UnprovidableOwner::HostValued); kernel-language §5.4 wording agreed with the user. A user's constructor-less, unprovided sort has no value at all (a host result at it is refused for want of a provider), so its comparison loads and its run stops there.
NOT AS THE TICKET WORDED IT: the check was not only redundant, it was WRONG. It refused an eq written by cases (`rule eq(bag(?n), bag(?n)) :- true`, the repair M8QWJ's own refusal advises), and it took derived equality away from a composite holding such a carrier. Both are now rows that decide.
DONE: the Bag program reports its defect once, under both constructor spellings (map_eq_error_test::a_carriers_unimplemented_eq_is_refused). wi_tx62q_carrier_eq_test has 4 rows: eq by cases decides in rule and operation bodies; a composite holding it derives and decides; a user's unprovided sort loads and stops at its value; and a host carrier's undefined eq is refused once each for Map, Map by a @[simp] equation, Function and NamedTuple, via one-call library rewrites. Back-outs measured one at a time, named in the header. map_eq's quantifier row now drives a violated constraint.
Filed with the user: WI-20261202-KDHQQ (a `no` constraint reads a complete residual as holding — a witness's undefined eq; at HEAD too).
Gate: scripts/test.sh, 36 binaries, 13120 passed / 0 failed / 26 ignored; families.sh green; /code-review three rounds, findings in the commit.

