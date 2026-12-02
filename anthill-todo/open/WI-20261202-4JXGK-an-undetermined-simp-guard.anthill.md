## Attributes

- id: WI-20261202-4JXGK-an-undetermined-simp-guard
- created: 2026-12-02T11:22:23Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T11:22:23Z

- acceptance: cargo-test, scaland-sbt-test

## Description

AN UNDETERMINED @[simp] GUARD LETS THE NEXT EQUATION FIRE. Spec §5.3: an undetermined guard suspends — the redex is left standing rather than rewritten. The three firing sites read GuardVerdict::NotHeld as 'try the next candidate' (resolve.rs, the apply_eq_rules loop: NotHeld => continue; simp_rewrite.rs fire loop; typing/dot_rule.rs), and NotHeld means both REFUTED and UNDETERMINED, so an overlapping equation fires in place of one whose guard was merely undecided.

MEASURED 2026-12-02 with the CLI on c4dc6de11 (found by /code-review, WI-20261202-KDHQQ round 2): fact src(1, 42), rule src(?a, ?p) :- Int64.lt(?p, ?q) (floundering), operation pick(x: Int64) -> Int64, rule h: pick(?a) <=> ?p :- src(?a, ?p) @[simp], rule d: pick(?a) <=> 0 @[simp]: ?v <=> pick(1) answers ?v = 0. Control: without the floundering clause, ?v = 42 — h is tried first and wins. Pre-existing for every undetermined guard (a floundered not(...), an open-world operand); KDHQQ (c4dc6de11) makes a binding guard undetermined in more cases.

WHAT IS ASKED. Split GuardVerdict::NotHeld into Refuted and Undetermined; on Undetermined each firing site stops trying candidates and leaves the redex standing. Say at each site which verdicts the guard paths produce (the open-world decline, the depth cap SIMP_GUARD_MAX_DEPTH, the guard that does not type, an unbound RHS variable).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): pick(1) is left unrewritten in the measured program at all three sites; a refuted guard still falls through to d; every other suite as before.

