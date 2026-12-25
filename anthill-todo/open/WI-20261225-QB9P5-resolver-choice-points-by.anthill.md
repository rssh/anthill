## Attributes

- id: WI-20261225-QB9P5-resolver-choice-points-by
- created: 2026-12-25T10:32:23Z

- status: Open
- status_agent: claude
- status_at: 2026-12-25T10:32:23Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20261225-ZDG12-resolver-a-goal-that-waits

- tags: proposal-076

## Description

Resolver: choice points by height, and a scope whose last goal is called is not kept (proposal 076 Stage C)

WHAT. docs/proposals/076-goal-scope-in-the-search.md §6 Stage C, on Stage A's scopes. NOT APPROVED TO BUILD YET (076's status: "the other stages are not approved yet"): this ticket starts with the user's approval of the stage. One stack of choice points, each (a continuation, sigma, the store, the alternatives left); the live branch is not on it. A choice point is released at its last alternative: a call with one candidate pushes none ("last" has to be known: extent rows are matched lazily, and waiting clauses come after the candidates). A scope whose LAST goal is called is not kept: the callee's scope links to the scope's caller, and the scope's duties at its exit ride with the callee, each in O(1) -- a guard to decide, carried as (the scope's call height, the store at its call), the outermost kept where several elided scopes have one; the commit, carried the same way; assumptions to drop, carried as a count. In proof mode each scope is a node of the record, so no scope is elided there. The cut barrier is the scope's call height, as in WAM and ELPI, not a tag found by scanning for a frame (apply_cut).

WHY. Memory: with no choice point left, each call of a deterministic recursion still links a scope to its caller's, so at the base of cnt(n) n scopes are live with the choice-point stack empty (076, review of 2026-11-24). And this stage gives the exit at which the guard of an independent goal (076 §3) and the commit (076 §4) are built.

WHO WAITS FOR IT. WI-20261122-VT9S7 (the guard) and WI-20261122-P6G1P (the commit) wait for this ticket, as 076's header said they would once Stage C had a ticket; until 2026-12-25 they waited for Stage A's alone. Stage D (the fair region, the cost of a fill by size) waits for it too.

LEFT TO THIS STAGE BY 076 (§10). Question 8: what a local variable is under a bounded quantifier or a forall_impl is written down with this stage; until it is, such a variable is not counted as local, and no guard is placed on its account. Question 2: the guard's soundness rests on the rule that a rule body performs no effect (kernel-language.md §5.3), which was read in the spec and not run when 076 was written, so the three refusals are a control here.

ORDER. Waits for Stage B. Stages B and C come after 077 S3b, which is built.

DONE WHEN (076's own measures), on both implementations, rustland and scaland. (1) Peak live scopes and peak live choice points on cnt are both bounded; on the control and the growing chain of 076's MEASURED section (a recursion that is not a last call: chain with ok(1) after it) scopes are linear, one a level, and choice points bounded. The CONTROL of the measurement is the same probes on the tree the work starts from. It is measured again with the guard on when WI-20261122-VT9S7 is built. (2) A call with one candidate pushes no choice point. (3) The cut rows are unchanged, with the barrier read as the scope's call height. (4) Proof records are unchanged: no scope is elided in proof mode. (5) Over operation stamp() -> Int64 effects {Clock} = 3, the clauses ?x <=> stamp(), stamp(?x) and not(stamp(3)) are refused at load. (6) The full gate, scripts/families.sh and sbt testFull.

