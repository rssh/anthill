## Attributes

- id: WI-20261208-JPR49-native-stack-per-search-level
- created: 2026-12-08T11:15:48Z

- status: Open
- status_agent: user
- status_at: 2026-12-08T11:15:48Z

- acceptance: cargo-test, scaland-sbt-test

## Description

Native stack per search level about doubled between 38a8235e8 and 662512cca: a recursive lookup half as deep overflows an 8 MiB stack
MEASURED 2026-12-08 in anthill-traces, a client of anthill-core's public API (debug build, macOS, the process's 8 MiB main thread); filed at the user's request. The relation is the textbook recursive membership, over entity Item(id: Int64) and entity Bag(items: List[Item]):
  fact member(?x, cons(head: ?x, tail: ?))
  rule member(?x, cons(head: ?, tail: ?t)) :- member(?x, ?t)
  rule has_item(Bag(items: ?xs), ?x) :- member(?x, ?xs)
and the goal has_item(b, Item(id: N)) with b a ground Bag of the items 1..N, so that it is found at depth N. The goal is built term to term and run as one typed LogicalQuery by KnowledgeBase::execute_typed_logical_query_with, max_depth 100 + N.
- At 38a8235e8: N = 800 decided (holds); N = 1200 overflows the stack, and the process aborts.
- At 662512cca: N = 400 decided; N = 450 overflows, and the process aborts.
- On a 2 MiB thread (a cargo test thread), the same lookup with N = 150 at depth 250, decided at 38a8235e8, overflows at 662512cca, and so do two other searches over the same list. With 8 MiB test threads every row of anthill-traces passes at 662512cca, no verdict moved: the answers are the same, the stack each level of the search takes grew about twofold or more.
The code commits between are 2af448b41 (077 S3.5a and S3.5b) and a9b8dddc7 (077 S3.5c); not bisected. anthill-traces now runs its command on a thread with a 256 MiB stack (as resolve.rs's own depth guards run on 64 MiB), so it is not blocked; a client on a default stack is: a search 450 deep aborts a debug build on its main thread, and 250 deep a test thread.
DONE WHEN: the stack a search level takes is measured at both commits by a depth-guard row on a thread of a fixed size (as debruijn_large_head_and_body is), and either brought back near 38a8235e8's, or the growth is recorded as what typed queries cost, with the depth a default 8 MiB main thread and a 2 MiB test thread reach.

## Changes

### 2026-12-20T07:55:53Z — feedback — claude

A WALK THE LOADER GENERATES TAKES ONE SEARCH LEVEL PER LIST ELEMENT. The default depth limit (100) leaves a list of 99 elements undecided; raised far enough for 10 000 elements, the process aborts on its stack. Found 2026-12-20 while working WI-20261127-V69PS (077 S3b.6c); MEASURED with the release CLI (built 2026-12-18, 8 MiB main thread), probes not kept.

The walk is `List`'s derived `SortDomain` code: `cons`'s clause checks the tail inside its own, so each element is one level deeper. No program writes it; the kernel adds it in three places:
(1) A typed head's `fill` after the body. Over `fact srcF([1, …, n])` and `fact srcF(["a"])`, `rule listI(?l: List[T = Int64]) :- srcF(?l)` takes 23, 30, 44, 72, 128, 240 steps at n = 1, 2, 4, 8, 16, 32 (the least `--max-steps` that answers), 7 per element; `rule listU(?l) :- srcF(?l)` takes 9 at every n. At n = 100 `listI(?l)` is "truncated at --max-depth; a missing answer is UNDECIDED".
(2) A column with no written type whose type the load infers. `rule src(?l) :- ?l <=> [1, …, 100]` writes no type, yet `src(?l)` is truncated: its column is inferred `List[Int64]` and runs the check (kernel-language §5.3). `fact srcF([1, …, 100])` answers.
(3) A typed rule calling an untyped one. `rule listI(?l: List[T = Int64]) :- src(?l)`, `src` as in (2): n = 98 answers, n = 99 is truncated. Over a `src` that also holds `["a"]`, `listI` and `rule listU(?l) :- src(?l)` both grow 7 steps per element (32 and 51 at n = 1, 249 and 268 at n = 32): the walk is `src`'s own.

Raised: `--max-depth 300` answers (3) at n = 100 in 0.51 s, the stdlib load included; `--max-depth 3000` n = 1 000 in 0.95 s; `--max-depth 9000` answers (1) at n = 3 000. At n = 10 000 (`--max-depth 30000`) and 30 000, (1) aborts: "has overflowed its stack", exit 134. The walk is cheap in steps; what stops it is the depth limit, and past that the stack each level takes, which this ticket is about.

The user, 2026-12-20: "Generated List traverse should not touch stack limit." A walk of a bound value always ends, since the value is finite, so a level per element bounds nothing the limit is for. PROPOSED ACCEPTANCE, beside this ticket's: (1)–(3) answer at n = 100 000 under the default `--max-depth`, on the CLI's main thread, in the gate's build and at opt-level 0, steps still linear in n.

