## Attributes

- id: WI-20261225-H2K2R-resolver-a-fair-region-a
- created: 2026-12-25T10:32:47Z

- status: Open
- status_agent: claude
- status_at: 2026-12-25T10:32:47Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20261225-QB9P5-resolver-choice-points-by

- tags: proposal-076

## Description

Resolver: a fair region -- a branch deferred to the next level, in place of rounds by size (proposal 076 Stage D)

WHAT. docs/proposals/076-goal-scope-in-the-search.md §6 Stage D. NOT APPROVED TO BUILD YET (076's status: "the other stages are not approved yet"): this ticket starts with the user's approval of the stage. A fair region is a choice point of its own kind, standing at the region's call, and inside it the search runs in LEVELS: level k is plain depth-first search with a budget of k units; a branch that wants unit k + 1 is DEFERRED to level k + 1 -- saved with its continuation, sigma, the store and the clause it was about to open, and counted as a failure in the current level; when backtracking reaches the agenda it restores the deferred branches of level k + 1 as its alternatives, in the order they were deferred, each with its budget one unit higher; the region is exhausted when a level deferred nothing. The agenda has four operations (open, defer, next, close), and none of them knows about domains. It replaces the rounds by size of WI-20260911-09E6M, where round k asks the fill afresh and builds every smaller value again.

WHY. The user, 2026-12-25, after step 6 of 077's stage S4: "question 10 -- size-based fi;ll is inefficient.  We should file ticket to fix it (depends from continueation)", and then "or width-based explore search". The branch that is put aside and taken up again is that continuation, and the search that goes one level after another is that search by width (docs/design/077-s4-plan.md, Question 11). MEASURED 2026-11-27 (076; the fewest --max-steps giving n answers of rule nats(?x: Nat) :- true over a sort Nat with zero and succ(n: Nat), debug CLI), rounds against the same relation written depth-first: 5 answers 90 / 28 steps; 10 answers 305 / 58; 20 answers 1 110 / 118; 40 answers 4 220 / 238 -- quadratic where a type has one value of each size. MEASURED at step 6 of 077's stage S4 (the plan, 13.3): the first 40 trees of a sort with wleaf and wnode(l: WTree, r: WTree) take 836 steps by size, where a fill that the program wrote took 282 in the order of its rules.

DECIDED ALREADY (076 §10, with the user 2026-11-28). Question 10: built after Stage A, and after Stages B and C. Question 11: a region is opened by a goal of a relation declared fair, with the attribute @[fair] on the declared member, which is SortDomain.fill since Fillable was removed (2026-12-19). Question 12: a clause of a fair relation spends one unit when its head binds an unbound variable of the goal to a constructor of a sort that has at least one field; a tuple is not one. Question 13: no guard for a goal whose proof deferred a branch; the region as a whole is guarded from outside. From 076's text of the stage: the region's extent is from the fair goal to the end of the body it was written in; a cut in a scope drops the deferred branches that came from inside it, and a cut that commits past the region closes it.

SINCE 076 WAS WRITTEN (077 stage S4, commit c17f30fe6, 2026-12-25). The per-sort table that 076 names as what opens rounds is deleted (SortDomainEntry::generates_by_size, is_derived_fill_relation): the search asks whether a relation is the fill of a sort (KnowledgeBase::is_fill_relation, SearchStream::fill_opens_rounds), and a fill that a program writes is run by size as one that the compiler makes. What 076 lists under "What it retires" is read against that: FrameState::SizeRounds becomes the agenda, SizeBudget.remaining stays as the level's budget, the admission filter of __size_round_end goes.

NOT COVERED, and stated by 076: a caller's generator after a callee whose answers are infinite.

ORDER. Waits for Stage C, which waits for Stage B. The declaration on SortDomain.fill needs 077 S2, which is built.

DONE WHEN (076's own measures), on both implementations, rustland and scaland. (1) The Nat table above with deferral in place of rounds is linear; its CONTROL, deferral replaced by dropping the branch (today's rounds), is quadratic again. (2) Every answer and its order stay as they are: WI-20260911-09E6M's rows -- an_infinite_domain_is_fair (the seven lists), a free Tree at 1, 1, 2, 5, 14 by size, each once with answer dedup off, alphabet-words at 27 / 12 and tiny-sat at 2, the cut rows -- and the rows of a fill that a program writes (wi_v69ps_s4_step6_every_fill_alike_test). A row that pins a number of steps is measured again and listed. (3) Peak deferred branches per level on Tree, measured. (4) Two fills with a goal between them in one body are fair against each other; they are not today. (5) The full gate, scripts/families.sh and sbt testFull.

