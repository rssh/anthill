## Attributes

- id: WI-20261202-KDHQQ-a-no-constraint-reads-an
- created: 2026-12-02T00:48:57Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-02T08:26:55Z

- acceptance: cargo-test

## Description

A `NO` CONSTRAINT READS AN UNDECIDED COMPARISON AS HOLDING. `eval_count_guard` (kb/mod.rs) counts only definite solutions, and reads a result as undecidable only when the search was TRUNCATED. A builtin that leaves its goal undecided but COMPLETE returns `BuiltinResult::delay()` with `truncated: false`: `sem_eq_dispatch`'s `PredicateProof::Undefined` (a carrier `eq` declared and defined by nothing, WI-1092), the Ord family's no-order arm (WI-879), WI-1091's unstamped dispatch. The answer comes back a residual, and the guard reads zero definite answers as "holds". WI-879's comment at the no-order arm names this risk ("a NAF/guard consumer reading an empty result as refutation would then decide from a comparison that never happened") and counts on the residual to prevent it; the guard does not read residuals.

MEASURED 2026-12-02 with the CLI on WI-20261201-TX62Q's tree (found by its /code-review, finding 2). At HEAD by reading: the removed WI-650 check never looked at a witness's `eq`. The fixture: `sort Color { entity red; entity blue }`, `sort ColorEq { provides PartialEq[T = Color]; operation eq(a: Color, b: Color) -> Bool }`, `fact col(red)`, `constraint d: no ?x: col(?x) -: PartialEq.eq(?x, ?x)`. It loads clean, though `red = red`. Control: the same with `rule eq(?a, ?a) :- true` in `ColorEq` reports 'integrity constraint 'd' is violated'.

WHAT IS ASKED. A guard whose body leaves a complete residual must not read it as holding. Either the guard answers `GuardStatus::Undecidable` with the residual's reason, as WI-628 does for truncation, or the builtins' "undecided for want of a definition" becomes an error the stream records (`BuiltinResult::Error` exists; the `Undefined` arm's comment that the resolver has no error channel is stale). Decide which with the user: the first moves every guard over a floundering body.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the fixture's `d` is reported (violated or undecidable, as decided), the control as before, and the Ord no-order shape likewise; every other suite as before.

## Changes

### 2026-12-02T08:26:43Z — feedback — user

Implemented 2026-12-02 (edae344b3). DECIDED WITH THE USER: the GUARD reads the residual (the ticket's first option), not each producer turning its delay into a fault; kernel-language §8.4 states it. ResolveConfig.definite_only is now residuals: Residuals {Yield, Drop, DropAndRecord}; the integrity guards resolve DropAndRecord, the first branch dropped is kept on ResolveStats::dropped_residual (goals, bindings, recorded causes), and guard_search_incomplete reads truncated || dropped_residual. Drop (prover, @[simp] guards, Γ proofs, sort goals) is unchanged.
WIDER THAN THE TICKET: three producers loaded clean, all now undecidable — the undefined eq (the fixture), a call no implementation runs (Unknown{Unreduced}, K4JGC's Bag shape), and a plain flounder (gt(?x, ?y)). The Ord no-order arm was already covered: a fault, which marks the search truncated (WI-879).
DONE: the fixture's d is reported undecidable naming eq(red, red); the control still violated; the Ord shape undecidable. wi_kdhqq_guard_reads_dropped_residual_test has 9 rows (back-outs measured, in the file). wi_9wvt7_review6's a_caught_account row asserted a forall over a goal with no answer LOADS — the unsound reading; it now asserts the same undecided verdict for split and viaOp, never a fault. Measured before the decision: option A across all of anthill-core moved that row and nothing else.
/code-review: 7 findings, 6 fixed (important: an undecided not(P) dropped before its tail ran refused a constraint that holds — it now waits behind the tail). Not fixed, reported to the user: simp_rewrite's guard_verdict takes one definite solution as determining a rewrite while ignoring truncation and dropped branches (pre-existing; spec §5.3 says a definite witness fires regardless of truncation).
Gate: scripts/test.sh, 36 binaries, 13129 passed / 0 failed / 26 ignored.

### 2026-12-02T11:13:09Z — feedback — user

Follow-up c4dc6de11 (2026-12-02), asked by the user (close the simp-guard finding inline with DropAndRecord): a @[simp] guard that BINDS a right-hand-side variable resolves Residuals::DropAndRecord and declines where its search was truncated or dropped a branch (a second witness may sit there); a test guard is unchanged; spec §5.3 narrowed. /code-review round 2 found a REGRESSION of edae344b3: forall over a field the condition does not bind (forall ?x: item(n: ?x) -: owner(n: ?x)) refused to load — NAF waits on the body's own variable. forall is now two searches (each selected binding put into the body, asked for one definite answer; body-only variables existential; a shared variable the condition leaves open, or the bare binder, undecided; one shared step budget), the reading agreed with the user and stated in §6.2. Multi-atom forall bodies stay refused (user), its old unsoundness reason removed from spec and loader text. Round 3 fixes in the commit. Reported to the user, not filed: a binding guard's uniqueness counted over guard-only variables; an undetermined simp guard lets the next equation fire; read_facts_resolved drops floundered rows silently. Gate: 36 binaries, 13135 passed / 0 failed / 26 ignored; families.sh green.

### 2026-12-02T11:25:20Z — feedback — user

Filed with the user 2026-12-02, the review findings reported earlier: WI-20261202-AB0N1 (a binding @[simp] guard counts answers that differ only in a guard-only variable as two witnesses; measured), WI-20261202-4JXGK (an undetermined @[simp] guard lets the next equation fire; measured), WI-20261202-KXRJ9 (read_facts_resolved drops a floundered row silently; by reading), WI-20261202-Q6WV3 (a forall whose condition does not write its binder reads it as the body's own; measured).

