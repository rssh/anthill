# The requirement channel — merged into `operation-call-model.md`

**This document was merged into [`operation-call-model.md`](./operation-call-model.md) on
2026-12-16** and no longer holds a design. The two were split by side — this one the SLD side, that
one eval — because a dictionary was a term on one side and an arena handle on the other. WI-1045
made it one value, and one design now covers both sides.

Code comments and other documents cite this file's sections. They map as follows:

| was here | now in `operation-call-model.md` |
|---|---|
| Status | Status |
| §1 The correction (a rule has callers; it lacked a channel) | §8 (a dictionary in a rule body is a logic variable in σ) |
| §2 The model (a dictionary is a term) | §2.1 |
| §2.1 Staging invariant — run time performs no typing | §3 |
| §3 Surface — `require[X]`, an interpreted term | removed by proposal 060.1 §5; the declared form is §8.1, the record in §17 |
| §4 Semantics — determined, never chosen | §8.3 |
| §5 The environment is eliminated during typing (the weave, the anchor rule, the call site drives it) | §8.1–§8.2 (the inference it described is withdrawn; §17) |
| §5.1 The clause environment a condition is routed in | §8.4 |
| §5.2 One classification per call | §8.5 |
| §6 The crossings | §9 |
| §7 Consumers | §9 (`Branch` / `Suspension`); the WI-1037 note is dropped (it described that ticket's fix) |
| §8 Non-goals | §8.6 |
| §9 One representation | §2.1, §2.2 |
| §9.1 WI-869's unfilled slot | §2.2 (no partial dictionary), §2.5 (absence) |
| §10 items 1, 2 — delivered | §17 |
| §10 item 3 (eval→SLD handoff) | §9; §17 |
| §10 item 4 (the bridge deviation) | §15 item 1 |
| §10 item 5 (attribution) | §17 (withdrawn with `require[X]`) |
| §11 Delivered by WI-1040 | §8.2, §17 |

**Part of this document was stale when it was merged.** Its §3–§5 described `require[X]` and the
inference of a rule body's requirements, which proposal 060.1 removed on 2026-11-04 (WI-20261104-J9SSG),
and a goal passing its callee nothing, which WI-20261102-ATVC1 changed. The merged text describes the
code as it runs; §17 of `operation-call-model.md` records each change.

The text as it stood before the merge is in git history:
`git show 9e3dd64d0:docs/design/requirement-channel.md`.
