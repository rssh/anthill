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

