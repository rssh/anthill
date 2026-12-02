## Attributes

- id: WI-20261202-KDHQQ-a-no-constraint-reads-an
- created: 2026-12-02T00:48:57Z

- status: Open
- status_agent: user
- status_at: 2026-12-02T00:48:57Z

- acceptance: cargo-test

## Description

A `NO` CONSTRAINT READS AN UNDECIDED COMPARISON AS HOLDING. `eval_count_guard` (kb/mod.rs) counts only definite solutions, and reads a result as undecidable only when the search was TRUNCATED. A builtin that leaves its goal undecided but COMPLETE returns `BuiltinResult::delay()` with `truncated: false`: `sem_eq_dispatch`'s `PredicateProof::Undefined` (a carrier `eq` declared and defined by nothing, WI-1092), the Ord family's no-order arm (WI-879), WI-1091's unstamped dispatch. The answer comes back a residual, and the guard reads zero definite answers as "holds". WI-879's comment at the no-order arm names this risk ("a NAF/guard consumer reading an empty result as refutation would then decide from a comparison that never happened") and counts on the residual to prevent it; the guard does not read residuals.

MEASURED 2026-12-02 with the CLI on WI-20261201-TX62Q's tree (found by its /code-review, finding 2). At HEAD by reading: the removed WI-650 check never looked at a witness's `eq`. The fixture: `sort Color { entity red; entity blue }`, `sort ColorEq { provides PartialEq[T = Color]; operation eq(a: Color, b: Color) -> Bool }`, `fact col(red)`, `constraint d: no ?x: col(?x) -: PartialEq.eq(?x, ?x)`. It loads clean, though `red = red`. Control: the same with `rule eq(?a, ?a) :- true` in `ColorEq` reports 'integrity constraint 'd' is violated'.

WHAT IS ASKED. A guard whose body leaves a complete residual must not read it as holding. Either the guard answers `GuardStatus::Undecidable` with the residual's reason, as WI-628 does for truncation, or the builtins' "undecided for want of a definition" becomes an error the stream records (`BuiltinResult::Error` exists; the `Undefined` arm's comment that the resolver has no error channel is stale). Decide which with the user: the first moves every guard over a floundering body.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the fixture's `d` is reported (violated or undecidable, as decided), the control as before, and the Ord no-order shape likewise; every other suite as before.

