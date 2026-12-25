## Attributes

- id: WI-20261225-ZDG12-resolver-a-goal-that-waits
- created: 2026-12-25T10:31:59Z

- status: Open
- status_agent: claude
- status_at: 2026-12-25T10:31:59Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-076

## Description

Resolver: a goal that waits stays in the body it was written in (proposal 076 Stage B)

WHAT. docs/proposals/076-goal-scope-in-the-search.md §6 Stage B. NOT APPROVED TO BUILD YET (076's status: "the other stages are not approved yet"): this ticket starts with the user's approval of the stage. A goal that waits goes behind its SIBLINGS -- the goals of the scope it was asked in -- and no further. Woken by a binding of one of its blockers, it is asked next, before any ready goal, in the context it was first asked in: that depth, those assumptions, that proof tag. A scope that has only waiting goals left exits and hands them to its caller's scope, where they wait behind the caller's siblings; its exit is then not definite. A hand-over moves the WAIT, not the context: a consequent that waited under a hypothesis is proved under that hypothesis, though the discharge that made it has exited. At the query's scope, what still waits is the residual.

WHY. Today a waiting goal is carried out of the body it was written in: past __pop_assumption, so outside the assumptions it was written under, and into a resolvent whose length is the residualization gate's measure. 076 calls the stage a correction of how 068 §2.2 was implemented, and records the user on it (2026-11-28, open question 5): "looks like I miss 068 — I mean delay until the end of the current goal".

THE REPRESENTATION (076). The continuation is shared since Stage A, so an inner scope cannot write into an outer one. What waits is a store of the BRANCH, beside sigma: a persistent map from a blocker to the goals waiting on it, as sigma's constraints are (WI-502). An entry is (the goal; its context -- depth, assumptions, proof tag -- captured when it first waited; its owner, the scope now responsible for it). Handing goals to the caller changes the owner and nothing else. A definite exit is a scope that hands nothing to its caller. RETIRED BY IT: the rotation, the consecutive_delays >= goals.len() gate, and passing a suspended goal over on each of its turns.

DECIDED ALREADY (076 §10, with the user 2026-11-28). Question 6: a scope that hands waiting goals to its caller exits, not definitely, and the caller goes on. Question 5: 068 §2.2, docs/design/068-implementation.md and kernel-language.md §8.3 are reworded when this stage is delivered, against the rows it moves; that text is shown to the user before it is applied.

ORDER. After Stage A (WI-20261127-AGR9S, delivered 2026-11-28) and after 077 S3b (built): nothing this ticket waits for is open. Stage C waits for this ticket, and Stage D for Stage C. Its order against WI-20261221-KRBX3, the build of the rewrite of proposal 060, is not decided.

DONE WHEN (076's own measures), on both implementations, rustland and scaland. (1) A consequent that waits on a caller variable under a discharge -- (forall(?n), h(?n) -: c(?n, ?y)) with c waiting on ?y -- is handed to the caller, the caller binds ?y, and the woken c needs h to be proved: it holds. Its CONTROL: the suspension given its owner's assumptions instead, under which it fails. (2) A Parked goal keeps its place behind its siblings in its own scope, and a sibling that fails still refutes the clause. (3) Every place where the answers or the proof records of today's suites depend on a waiting goal having left its body is listed for the user, not adjusted silently: each is a test of the old behaviour or a defect the old behaviour hid. (4) The full gate, scripts/families.sh and sbt testFull.

