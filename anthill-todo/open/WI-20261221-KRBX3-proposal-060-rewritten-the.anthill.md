## Attributes

- id: WI-20261221-KRBX3-proposal-060-rewritten-the
- created: 2026-12-21T08:29:58Z

- status: Open
- status_agent: claude
- status_at: 2026-12-21T08:29:58Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20261127-V69PS-proposal-077-a-spec-s-rule, WI-20261105-MP9C8-a-rule-body-dot-on-an-untyped

- tags: proposal-060

## Description

Proposal 060 rewritten: the caller proves what it passes, and a rule's clauses are chosen at load -- stages S0-S5, S1 first
WHAT. The new text of proposal 060 is drafted in docs/design/060-draft.md. Its decisions, 1 to 27, each in the user's words, are in docs/design/060-rewrite.md §2.1. The text is NOT approved yet: that is stage S0. Until then docs/proposals/060-clause-level-requirements-and-typed-heads.md and docs/kernel-language.md stay as they are. Filed with the user 2026-12-21, after the review of the open tickets of 060 and 068 (docs/design/060-068-ticket-review.md).

WHY. A type in a rule head is tested today when the program runs: a test in front of the clause's body walks the whole value, and the program does not show that walk (decision 1: a walk of a value at a boundary is written in the program). And a column with no written type gets a type that the load finds in the rule's body, and callers are held to it (060.1 §8.21).

THE RULES TO BUILD (the draft's sections; the decision numbers are those of 060-rewrite.md §2.1).
- A typed position is a typed column of a goal, a typed field of an entity, a parameter or the declared result of an operation (decision 9).
- The caller proves what it passes (draft §3; decisions 6, 7, 17, 20). At load, each bound value passed at a typed position is proven, or the clause is refused and the message names what to write. Proven: one of the clause's own typed columns or a part of one, until a goal of the body has it at an untyped column; a value an earlier goal gives at a typed column of the same type; a value tested by a check the program writes; a value the program writes, if the type's check holds of it at load; the result of an operation with no effect, at its declared type.
- A column with no written type has no type (draft §2; decision 8). 060.1 §8.21 is taken back. A clause's own untyped column passed at a typed position is refused.
- A fact with no declared type is untyped; a fact of an entity keeps its field types (draft §5; decision 18).
- The choice among a rule's clauses by column type is made at load (draft §4; decisions 10, 24). For a goal and a clause there are three cases: the clause applies; the clause does not apply; it is not known at load, and then the rule that has the goal is refused.
- Every clause head is stored as one kernel term, `anthill.kernel.TypedHead(relation, types(…), args(…))`, for a rule and for a fact alike (draft §6; decisions 12, 13, 15).
- The test in front of a typed rule's body goes. `rule p(?x: T) :- body` runs `body`, then `SortDomain[T].fill(?x)`: the fill lists the values where the body bound none, and tests the value the body bound (decisions 3, 4, 7).
- A value the program writes at a typed position has the type's check run on it at load: it holds, it fails (a load error), or it waits (then the program writes the check) (draft §8; decision 23). Over a domain written by hand, `operation mk(c: Colour) -> Pair = pair(a: red, b: c)` is refused until proposal 072 gives a constructor its condition (decision 25).
- A host operation's result is proven at its declared type. A debug switch, off by default, tests each host result and stops the run at a wrong one (decision 21).

STAGES.
S0 THE TEXT. The open points are decided with the user first: the short spelling of a written check, with the user's `rule narrow[A](?x, ?y: A) :- ?y <=> ?x` and its sign (060-rewrite.md §2.24, §2.25); a goal that no clause applies to (draft §10 point 3a; WI-20261207-BGPXB asks for a refusal); the order of two goals (060-rewrite.md §2.26 points 2 and 3); the spellings `types(…)` and `args(…)`. Then proposals 060 and 060.2 are written from the draft, and its six changes to proposal 077 are applied.
S1 MEASURE, nothing built. Behind a switch, kept as a patch beside its record, count in the gate, the standard library and the examples: the clauses that pass their own untyped column at a typed position; the goals that pass a bound value with no proof; the goals where the choice of a clause is not known at load; the goals that no clause applies to; the callers held today to a type found in another rule's body. The plan is revised with the user on the counts.
S2 THE HEAD AS ONE TERM, AND THE CHOICE AT LOAD. Every clause head is stored as `TypedHead`; the discrimination tree reads it; a goal writes its argument types at load. The choice among a rule's clauses is made at load. The test when the program runs still stands, so no answer moves; what moves is the goals refused as not known at load.
S3 THE RULE OF PROOF, at every typed position. A column with no written type has no type; a fact with no declared type is untyped; a value the program writes is checked at load. The standard library, the examples and the tests write their types, or the check.
S4 THE TEST IN FRONT OF A BODY IS REMOVED. A call that passes a proven value runs no test in the rule it calls. The debug switch for host results.
S5 THE TEXT of docs/kernel-language.md, agreed with the user first. With it: the last stage of WI-20261127-DAPCN (060.1 §9 S5), and the parts of 077's text that speak of the test in front of a body.

NOT IN IT. The explicit bridge from an untyped value to a typed rule (decision 19), and a refined type over another sort (draft §10 point 1): later proposals.

WAITS ON. WI-20261127-V69PS: this ticket builds on `SortDomain.check`, on a domain as a provision and on typed facts, which that ticket builds, and it replaces that ticket's check in front of a body. WI-20261105-MP9C8 (critical): under decision 8 more variables have no type, and a dot on a variable with no type answers its own text as data today (`u(box(v: 4), ?x)` answers `?x = box(v: 4).peek`, measured 2026-12-21); that refusal comes first.

CARRIES. The case of WI-20261207-50795 (the order of two goals), which waits on this ticket. The case `c6` of gap 3 and the case of gap 5 of WI-20261205-SQ17T, as its note of 2026-12-21 rewrites them. Related, with no edge: WI-20261207-BGPXB and WI-20261024-TC54R, recommended before S3; WI-20261130-VB19N, smaller after S3; WI-20261208-JPR49 (decision 5: a walk the load generates does not touch the native stack limit); WI-20261017-WPBXQ (072; decision 25); WI-20261102-2KC3A (scaland reads `rule p(x: T)`, the form the draft's §1 uses).

ACCEPTANCE. S1 is reported first, with its counts, and nothing is built before the plan is revised on them. Every stage's tests DRIVE the capability: the goal is resolved and its answers are asserted, or the load is refused and its message is asserted. Each test names at its site which tests fail with the change backed out, as measured. The gate: rustland/scripts/test.sh, scripts/families.sh, scaland `sbt testFull`. /code-review before each commit.

