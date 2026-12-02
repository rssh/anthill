## Attributes

- id: WI-20261202-AB0N1-a-binding-simp-guard-counts
- created: 2026-12-02T11:21:29Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T11:21:29Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A BINDING @[simp] GUARD COUNTS ANSWERS THAT DIFFER ONLY IN A GUARD-ONLY VARIABLE AS TWO WITNESSES. guard_verdict (simp_rewrite.rs) decides whether a guard that binds a right-hand-side variable DETERMINES the rewrite by the number of answers (max_solutions: 2, two = undetermined), and the answers are deduplicated by projecting onto the whole guard goal vector — guard-only variables included. Spec §5.3: a guard variable the right-hand side does not mention constrains nothing. So a witness that is unique where it matters is declined.

MEASURED 2026-12-02 with the CLI on c4dc6de11 (found by /code-review, WI-20261202-KDHQQ round 2): fact p(1, 42, 7), fact p(1, 42, 8), operation r(a: Int64) -> Int64, rule h: r(?a) <=> ?p :- p(?a, ?p, ?b) @[simp]: the query ?v <=> r(1) leaves unify(?v, r(1)) as a residual. Control: the same with one row (q(1, 42, 7), rule k: s(?a) <=> ?p :- q(?a, ?p, ?b) @[simp]) answers ?v = 42. Pre-existing (the count predates KDHQQ); KDHQQ's decline on an incomplete search (c4dc6de11) widens it — a dropped branch that would bind the same witness also declines.

WHAT IS ASKED. Decide uniqueness on the RHS variables the guard binds (the needed set): two answers that agree on every needed binding are one witness. The search then has to look past two answers (two agreeing ones do not settle it) — say how far, and keep a guard over many agreeing answers bounded.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): r(1) rewrites to 42; two rows with different ?p still decline; every other suite as before.

