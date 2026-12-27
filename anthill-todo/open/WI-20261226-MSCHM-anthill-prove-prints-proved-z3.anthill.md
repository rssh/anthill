## Attributes

- id: WI-20261226-MSCHM-anthill-prove-prints-proved-z3
- created: 2026-12-26T10:26:31Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:26:31Z

- acceptance: cargo-test

## Description

`anthill prove` PRINTS "proved (z3: unsat)" FOR A CLAIM NO SOLVER SAW — a rule marked `by trust` is reported exactly as one Z3 has proved, even when the claim is false. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED:
  rule nonsense: ?a >= 0.0 -: ?a <= 1.0
  proof nonsense by trust(reason: "false, on purpose") end
`✓ t1.nonsense: proved (z3: unsat)`, "summary: 1 proved, 0 failed". Control: the same rule `by z3(logic: "LRA")` gives COUNTEREXAMPLE.

WHY. The driver's print (`rustland/anthill-cli/src/prove.rs`, the match on `outcome.verdict`) writes one fixed line for every `Verdict::Proved`, and `dispatch_trust` returns `Verdict::Proved`. A few lines above, the same loop already tells the two apart (`DischargeKind::Trusted` / `Sound`). `dispatch_derivation` returns `Proved` too, so by the same code a `by derivation` proof is printed as Z3's (read, not run). `anthill check` does say "trusted axiom".

WHAT IT COSTS. The drones example prints 14 proved, and two of the 14 are assumptions (`triangle_inequality`, `velocity_envelope`); a third, `step_distance_lemma`, has two trusted steps. A reader of the output cannot know.

PROPOSED. The line names what discharged the claim: `trusted: <reason>` for trust, `proved (derivation)` for SLD, `proved (z3: unsat)` for Z3 alone. The summary counts trusted claims apart, as `check` does. A structured proof with a trusted step says so.

ACCEPTANCE. The example above is not printed as proved by Z3 and not counted as proved; its reason is printed. `prove_trust_test` asserts "proved" for trusted rules today and changes with it.

