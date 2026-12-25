# Review of the tickets of proposals 077 and 060, after the text of 060 was approved

Written 2026-12-23, at the user's request: "now, let review again 077 and 060 tickets".

The first review of these tickets is [`060-068-ticket-review.md`](060-068-ticket-review.md)
(2026-12-21). It was written when the new text of 060 had decisions 1 to 27. Since then decisions
28 to 49 were made, the text was approved, and it was written into
[`docs/proposals/060-clause-level-requirements-and-typed-heads.md`](../proposals/060-clause-level-requirements-and-typed-heads.md)
with thirteen changes to proposal 077. This review asks one thing of each ticket: does it still
say what the approved text says?

Everything here is read from the tickets and the two proposals. One program was run, on today's
build, for the order of two stages (section 2.3).

**Done 2026-12-23.** The user answered: "ok, let make changes to tickets." The four changes to
tickets are made the same day, each word for word as written below, and `anthill-todo fsck` says
"layout ok": the new description of `KRBX3` (section 2.4), the note on `V69PS` (section 3.3), and
the notes on `50795` and `BGPXB` (section 4). The row of 077's table of stages (section 3.3) is a
proposal's text and not a ticket, so it was asked on its own: the user, 2026-12-23, "yes". It is
written into 077 §8 the same day. Proposal 060.1 is reviewed and changed too
([`060.1-review-after-060.md`](060.1-review-after-060.md)). Sections 1 to 4 are the review as it was written, before any
ticket was changed.

**Words.** *The approved text*: proposal 060 as it reads since 2026-12-23. *Decision 38*: entry 38
of [`060-rewrite.md`](060-rewrite.md) §2.1. A ticket is named by its code: `KRBX3` is
`WI-20261221-KRBX3`.

## 1. The result in short

| ticket | what it is | does it still say what the approved text says? | what I propose |
|---|---|---|---|
| `KRBX3` (open; waits on `V69PS` and `MP9C8`) | the build of the new 060 | **No.** Its description is of 2026-12-21. Five of its rules are changed by decisions 28 to 49, one stage is missing, and two notes correct it piece by piece (section 2) | a new description, in place of the old one (section 2.4) |
| `V69PS` (claimed) | proposal 077; stages S4 and S5 are left | **Yes, with its two notes of 2026-12-21.** Two small things are to add (section 3) | one note, and one row of 077's table of stages (section 3.3) |
| `50795` (open; waits on `KRBX3`) | the order of two goals changes what loads | its question is decided now: both orders are refused (decision 28) | one note (section 4) |
| `BGPXB` (open) | a value of another sort at a typed column loads, and answers nothing | its last note says that one of its two cases is "the new 060's". The approved text decides neither case | one note (section 4) |
| `DAPCN`, `SQ17T`, `MP9C8` | 060.1 §9; five gaps; a dot on a variable with no type | **Yes.** Their notes of 2026-12-21 hold as written | nothing |

No new ticket, and no change of an edge. The order agreed on 2026-12-21 stands: `V69PS` first,
then `KRBX3`.

One thing found on the way is not a ticket's: proposal 060.1 is the one text of the family that
was not read against the rewrite (section 5).

## 2. `KRBX3`: the build of the new 060

### 2.1 Where it stands

Open, and not started. Its stage S0, the text, is done today. It waits on `V69PS` and on `MP9C8`.
`DAPCN` and `50795` wait on it. It has two notes: one of 2026-12-21 (decisions 28 to 38), and
one of today (the text is approved; decisions 39 to 49).

### 2.2 What its description says, and what the approved text says

The description was written for decisions 1 to 27. Rules that it states, and that changed:

| the description (word for word) | the approved text |
|---|---|
| "Proven: … a value tested by a check the program writes" | A written check, `SortDomain[A].check(?x)`, proves nothing. The program writes `narrow` (§3; decision 35). This takes back a rule that is built: a written check proves at a type parameter of a clause |
| "`rule p(?x: T) :- body` runs `body`, then `SortDomain[T].fill(?x)`: the fill lists the values where the body bound none, and tests the value the body bound" | The clause of `p` gets no `fill` goal for `?x`. A `fill` goal stands at the end of the body, the side of `\|` or the query that writes a typed variable which the rule head does not write. It does nothing for a variable that has a value ("The rule", item 2; decisions 39, 40, 47) |
| "it waits (then the program writes the check)" | then the program narrows the value (§8) |
| "At load, each bound value passed at a typed position is proven" | the same, and a new variable is not passed to an operation (§3; decision 33) |
| "three cases: the clause applies; the clause does not apply; it is not known at load" | the same, and two cases more: a new variable at clauses that write different types is refused (decision 46), and an argument whose type is a type parameter of its own clause is the third case (decision 49) |

What the description does not have at all:

- `narrow[T](?v, ?x, ?open)`, given for every type, and the library's `fillEach` and
  `narrowAndFill` (§3; decisions 41 to 43);
- a `fill` goal in front of each cut (§3; decision 45);
- that the translation itself adds `narrow` and `fillEach` to a clause whose typed rule-head
  variable gets a value that nothing proves ("The rule", item 1).

### 2.3 The stages

| the description's stage | finding |
|---|---|
| S0, the text: "proposals 060 and 060.2 are written from the draft, and its six changes to proposal 077 are applied" | done today: one file, and thirteen changes |
| S1, measure | its list of what to count is of 2026-12-21. Missing: a call of an operation with a new variable; a value that a written check proves today; the two new cases of the choice at load; the scopes and the cuts that get a `fill` goal; the types at which a value is narrowed |
| S2, the head as one term, and the choice at load | stands. Two points of the text are decided in it: the names of the two inner parts of `TypedHead` (§6), and a column at which one clause writes a type and another writes none (§10, item 9) |
| S3, the rule of proof: "The standard library, the examples and the tests write their types, or the check" | **a stage is missing in front of it.** Under decision 35 a program writes `narrow`, and not the check. So `narrow`, `fillEach` and `narrowAndFill` are built before the load refuses a clause and names them. No stage builds them |
| S4, "THE TEST IN FRONT OF A BODY IS REMOVED" | it is one sentence, and the approved text gives it five pieces: the `fill` goal at the end of the scope that writes the variable; nothing for a variable that has a value; the `fill` goal in front of a cut; the clause's own `fill` goal and the test in front of its body removed; the mark of a trusted call and the kernel's type test removed |
| S5, the text of `kernel-language.md` | stands. One piece more: 167 lines in 65 files cite a section of the old text of 060 |

**Why `narrow` comes before the rule of proof, and the `fill` goals after it.**

- The rule of proof refuses a clause and says "narrow the value". A program can follow that only
  if `narrow` exists. (Read from the text.)
- Today a typed rule gives its own columns their values, and an untyped rule may call it with its
  own column. Measured on the CLI built 2026-12-21
  (`docs/measurements/060-077-ticket-review/q-over-p.anthill`, `q-over-p-today.txt`):

  ```anthill
  rule p(?x: Colour) :- true
  rule q(?v) :- p(?v)
  ```

  `q(?v)` loads and answers `red`, `green`, `blue`: the values are `p`'s. Under the approved text
  `p` runs nothing for its column, and the `fill` goal is the caller's. `q` has no typed variable,
  so it gets none, and `q(?v)` would answer once, with no value. So the `fill` goals can move only
  after the load refuses `q`: that is the rule of proof. (The second half is read from the text.)

The stage numbers stay as they are, because other tickets name them ("stage S4 of `KRBX3`" in
`V69PS`; "before S3" in `BGPXB`). The missing stage is the first half of S3.

### 2.4 The description, rewritten

The tool can replace a description (`anthill-todo update <id> --description`). The old one stays
in git. The other way is a third note, and then a reader takes the rules from a description that
three notes correct. I recommend the new description.

*The text, as it would be written:*

> Proposal 060 rewritten: the caller proves what it passes, and a rule's clauses are chosen at load -- stages S1-S5, S1 first
>
> (Description rewritten 2026-12-23 for the approved text. The notes below, of 2026-12-21 and 2026-12-23, speak of the description as it stood before. Nothing of them is needed besides this text.)
>
> WHAT. docs/proposals/060-clause-level-requirements-and-typed-heads.md, rewritten and approved with the user 2026-12-23. Each decision, 1 to 49, in the user's words: docs/design/060-rewrite.md §2.1. The translation, goal by goal: docs/design/060-translation.md. The thirteen changes to proposal 077 that go with it are written into 077. Nothing of it is built. docs/kernel-language.md says what is built, and changes in the last stage.
>
> WHY. A type in a rule head is tested today when the program runs: a test in front of the clause's body walks the whole value, and the program does not show that walk (decision 1: a walk of a value at a boundary is written in the program). A `fill` goal goes into a value that its variable already has. And a column with no written type gets a type that the load finds in the rule's body, and callers are held to it (060.1 §8.21).
>
> THE RULES TO BUILD (the sections are the proposal's).
> - The translation adds three kinds of goal, and no other ("The rule"). After a goal of a body that gives a typed variable of the rule head a value that nothing proves: `narrow[T](?v, ?x, ?open)`. It runs the check of `T` on the value of `?v`. `?x` gets the value only if the check holds, and `?open` gets the parts with no value, each with the `SortDomain` of its type. At the end of that body: `fillEach(?open)`, which gives those parts their values. At the end of the body, the side of `|` or the query that writes a typed variable `?b` which the rule head does not write: `SortDomain[B].fill(?b)`.
> - A `fill` goal does nothing for a variable that has a value, and it does not go into a value (§1).
> - A clause gets no `fill` goal for a typed variable of its own rule head, and a call runs no test and no `fill` goal in the rule that it calls (§3). The one exception is a cut: in front of each cut, a `fill` goal for each typed variable that a goal written before the cut has.
> - A typed position is a typed column of a goal, a typed field of an entity, or a parameter or the declared result of an operation. A column with no written type has no type, and a clause that passes its own untyped column at a typed position is refused (§2). 060.1 §8.21 is taken back.
> - The caller proves what it passes (§3). A value passed at a typed position is proven by the typing of the clause (kernel-language §5.3), or the clause is refused at load, and the message says to narrow the value. A written check, `SortDomain[A].check(?x)`, proves nothing: this takes back the built rule that a written check proves at a type parameter of a clause. A variable that a goal has at an untyped column has no proof, wherever that goal is written. A new variable is not passed to an operation.
> - `narrow` is given for every type, as `check` and `fill` are. `fillEach` and `narrowAndFill[A](?x, ?y)` are rules of the standard library (§3).
> - The choice among a rule's clauses by column type is made at load (§4). For a goal and a clause there are three cases: the clause applies; the clause does not apply; it is not known at load, and then the clause that has the goal is refused. A new variable gets its type from the column, and if the clauses that apply write different types the goal is refused. An argument whose type is a type parameter of its own clause, at a column of another type, is the third case.
> - A fact with no declared type is untyped; a fact of an entity keeps its field types (§5).
> - Every clause head, of a rule and of a fact, is one kernel term, `anthill.kernel.TypedHead(relation, argument types, arguments)`, and a goal is the same term (§6).
> - A value the program writes at a typed position has the type's check run on it at load: it holds, it fails (a load error), or it waits on a variable (then the program narrows the value) (§8). Over a domain written by hand, an operation body that builds a value of the sort from a part the load cannot decide is refused, until proposal 072 is built.
> - A host operation's result is proven at its declared type. A debug switch, off by default, tests each host result and stops the run at a wrong one (§3).
>
> STAGES. S0, the text, is done (2026-12-23).
> S1 MEASURE, nothing built. Behind a switch, kept as a patch beside its record, count in the gate, the standard library and the examples: (a) the clauses that pass their own untyped column at a typed position; (b) the goals that pass a value with no proof, and among them those where a written check proves the value today; (c) the calls of an operation with a new variable; (d) the goals where the choice of a clause is not known at load, with the two cases of 2026-12-22 and 2026-12-23 counted apart (a new variable at clauses that write different types; a type parameter of the goal's own clause); (e) the goals that no clause applies to; (f) the callers held today to a type found in another rule's body; (g) the bodies, sides of `|` and queries that get a `fill` goal, and the cuts that get one in front; (h) the types at which a value would be narrowed, to see whether `Set`, `Stream` or `Map` are among them (their check is the part of step 6c that WI-20261127-V69PS did not build). The plan is revised with the user on the counts.
> S2 THE HEAD AS ONE TERM, AND THE CHOICE AT LOAD. Every clause head is stored as `TypedHead`; the discrimination tree reads it; a goal writes its argument types at load. The choice among a rule's clauses is made at load. The test when the program runs still stands, so no answer moves; what moves is the goals refused as not known at load. Decided with the user in this stage: the names of the two inner parts of `TypedHead` (060 §6), and a column at which one clause writes a type and another writes none (060 §10, item 9).
> S3 THE RULE OF PROOF, in two steps. S3.1 `narrow`: `narrow[T](?v, ?x, ?open)` is given for every type, beside `check`, and `fillEach` and `narrowAndFill` are written in the standard library. Nothing is refused yet. Decided with the user first: the namespace that declares the three, and the type of the third column (060 §10, items 6 and 10). S3.2 the rule of proof at every typed position: a column with no written type has no type; a fact with no declared type is untyped; a written check proves nothing; a value the program writes is checked at load. The standard library, the examples and the tests write their types, or `narrowAndFill`.
> S4 THE `fill` GOALS OF THE TRANSLATION, AND NOTHING IN THE RULE THAT IS CALLED. A `fill` goal at the end of the body, the side of `|` or the query that writes the variable, and in front of each cut. A `fill` goal does nothing for a variable that has a value. The clause's own `fill` goal and the test in front of its body are removed, and with them the mark of a trusted call and the kernel's type test (step 6f of WI-20261127-V69PS). The debug switch for host results. Decided with the user when the stage reaches them: a variable that no answer holds, and a rule that an operation reads (060 §10, items 7 and 8). This stage comes after S3.2: until the load refuses an untyped rule that passes its own column at a typed column, such a rule has no `fill` goal of its own and relies on the one in the rule that it calls.
> S5 THE TEXT of docs/kernel-language.md, agreed with the user first. With it: the last stage of WI-20261127-DAPCN (060.1 §9 S5), what kernel-language says of a typed column for proposal 077, and the references to sections of the old text of 060 in code, tests and kernel-language.md (167 lines in 65 files on 2026-12-23; the old text is docs/design/060-before-the-rewrite.md).
>
> LEFT TO THE BUILD BY THE TEXT, which says what the goals do and not how the build does it: how the clauses of a provision say "nothing for a variable that has a value" for `fill`; how the build finds the parts with no value where a block writes its `check` by hand; how the translated text passes a value that a typed variable already has; whether a rule whose translated body reads no `SortDomain` still takes one; how a stored answer of a tabled goal holds a goal that waits.
>
> NOT IN IT. The explicit bridge from an untyped value to a typed rule, and a refined type over another sort (060 §10, items 5 and 1): later proposals. Whether a goal that no clause applies to is refused at load (060 §10, item 4): WI-20261207-BGPXB. How many programs the rules refuse (060 §10, item 3) is S1's count.
>
> WAITS ON. WI-20261127-V69PS: this ticket builds on `SortDomain.check`, on a domain as a provision and on typed facts, which that ticket has built. Its stage S4 makes a provision the one place that a domain comes from, and `narrow` is derived there. This ticket replaces what that ticket built for a typed column: the check in front of a body, the `fill` after it, and the check at a column with no written type (its steps 3 to 5). WI-20261105-MP9C8 (critical): under §2 more variables have no type, and a dot on a variable with no type answers its own text as data today (`u(box(v: 4), ?x)` answers `?x = box(v: 4).peek`, measured 2026-12-21); that refusal comes before S3.2.
>
> CARRIES. The case of WI-20261207-50795 (the order of two goals): both orders are refused (decision 28), and the two clauses are a test of S3.2. The case `c6` of gap 3 and the case of gap 5 of WI-20261205-SQ17T, as its note of 2026-12-21 rewrites them. Related, with no edge: WI-20261207-BGPXB and WI-20261024-TC54R, recommended before S3; WI-20261130-VB19N, smaller after S3; WI-20261208-JPR49 (a walk that the load generates does not touch the native stack limit: under this text the walk is `narrow`'s); WI-20261017-WPBXQ (072); WI-20261102-2KC3A (scaland reads `rule p(x: T)`, the form of 060 §1).
>
> ACCEPTANCE. S1 is reported first, with its counts, and nothing is built before the plan is revised on them. Every stage's tests DRIVE the capability: the goal is resolved and its answers are asserted, or the load is refused and its message is asserted. Each test names at its site which tests fail with the change backed out, as measured. The gate: rustland/scripts/test.sh, scripts/families.sh, scaland `sbt testFull`. /code-review before each commit.

*What is mine in it, and was not decided by the user:* the order of S3.1, S3.2 and S4 (section
2.3 gives the reason), the list (a) to (h) of S1, and which open point of the text is decided in
which stage.

## 3. `V69PS`: proposal 077

### 3.1 Where it stands

Claimed. Stage S3b is closed with what is built (its note of 2026-12-21). Left: S4 (the table of
domains is deleted; the domains of the primitive types are written in the standard library; a
domain written by hand is a provision) and S5 (the text). Its next step is S4.

### 3.2 What was read

| the ticket, or 077's table of stages | after the approval |
|---|---|
| the description: "DECIDED, AND BINDING ON THE STAGES. Question 8: a trusted call runs nothing; a call that is not trusted runs the deep check in front of its body and the fill after it" | superseded in part, and 077 says so since today (open question 8). The ticket's note of 2026-12-21 says it too. Nothing to add |
| "DONE WHEN … `cons(head: 5, tail: "junk")` is refused by a check-only column (S3b)" | built in step 5, and taken back: 077 says so since today (§8). The note of 2026-12-21 says that steps 3, 4 and 5 stay as built until `KRBX3` replaces them. Nothing to add |
| S5: "060 section 2.3, 066 section 3, 067 section 3" | **out of date.** 060 has no §2.3 now: `SortDomain` is 077's, and the old text of 060 is kept in `060-before-the-rewrite.md`. Proposal 067 is withdrawn. Left of the list: `kernel-language.md` §5.3 and §8.7, and 066 §3 |
| S4: "primitives in stdlib source". 077 §1 writes `Int64`'s `fill` as `rule fill(?x) :- domain(?x, Int64)`, a test that waits for a value | **a point for the plan of S4.** The note that 077 has since today (§1, "SUPERSEDED IN PART") says that such a `fill` gives no value and leaves no test waiting. S4 is built before the rewrite is, so it writes the `fill` that today's build needs, and stage S4 of `KRBX3` changes it |

So the ticket's two notes of 2026-12-21 hold after the approval. Two things are to add.

### 3.3 What I propose for it

**The note, as it would be written:**

> 2026-12-23. REVIEWED AGAIN, AFTER THE TEXT OF PROPOSAL 060 WAS APPROVED AND WRITTEN (docs/design/060-077-ticket-review.md §3). The thirteen changes to proposal 077 that go with that text are written into 077. The two notes of 2026-12-21 hold as written. Two things are added.
>
> STAGE S5, THE TEXT. The description lists "060 section 2.3, 066 section 3, 067 section 3". 060 has no section 2.3 now: `SortDomain` is 077's, and the old text of 060 is kept in docs/design/060-before-the-rewrite.md. Proposal 067 is withdrawn. So S5 is docs/kernel-language.md §5.3 and §8.7, and 066 §3. What kernel-language says of a typed column's test and of its `fill` is written in the last stage of WI-20261221-KRBX3, as the note of 2026-12-21 says.
>
> STAGE S4, THE DOMAINS OF THE PRIMITIVE TYPES. 077 §1 writes `Int64`'s `fill` as `rule fill(?x) :- domain(?x, Int64)`, a test that waits for a value. The note that 077 §1 has since today says that such a `fill` gives no value and leaves no test waiting. S4 is built before the rewrite is, so it writes the `fill` that today's build needs, and stage S4 of WI-20261221-KRBX3 changes it. The plan of S4 says which form it writes.

**One row of 077's table of stages (§8).** It is a change to a proposal's text.

- *077 now:* "| **S5** | kernel-language §5.3 and §8.7 (with §9's `domain` paragraphs and C666A's
  admission), 060 §2.3, 066 §3, 067 §3 — the text agreed with the user first | — |"
- *New:* "| **S5** | kernel-language §5.3 and §8.7 (with §9's `domain` paragraphs and C666A's
  admission), 066 §3 — the text agreed with the user first. *(060 §2.3 and 067 §3 stood here: 060
  is rewritten and has no such section, and 067 is withdrawn. What kernel-language says of a typed
  column's test and of its `fill` is written with the build of 060's rewrite.)* | — |"
- *Why:* the two sections that the row names are gone.

**Written 2026-12-23** (the user: "yes").

**One more line of 077, found after the row was written: its "Amends" line.** The row was one of
five places in 077 that cite section 2.3 of 060. The other four are the "Amends" line and three
sentences: "060 §2.3 decided that a condition is resolved when `fill` reads it" ("The problem"),
"(060 §2.3, decided)" (§5.2), and "060 §2.3 and 060-implementation print the derived cases
body-less" (open question 1). The link of the "Amends" line opens the rewritten 060, and that
text has no §2.3. The section is in the text before the rewrite: "2.3 The domain through the
requirement channel — `SortDomain`".

- *077 now* (word for word, this part of the line): "[060](060-clause-level-requirements-and-typed-heads.md)
  §2.3 (how `fill` is threaded)"
- *New:* "[060](060-clause-level-requirements-and-typed-heads.md) §2.3 of its text before the
  rewrite of 2026-12-23 ([060-before-the-rewrite.md](../design/060-before-the-rewrite.md); how
  `fill` is threaded. "060 §2.3" below is that text)"
- *Why:* a reader who follows "060 §2.3" finds no such section. With the line changed, the three
  sentences are read against the right text, and they are not touched. The header line of
  proposal 060.1 got the same change on 2026-12-23. The other sections that 077 cites this way,
  066 §3 and 067 §3, are there (067 is withdrawn, and its file is kept).

**Answered: "yes". Written 2026-12-23.**

*Corrected after the answer.* The "why" above was said too strongly, and I asked before reading
the status line of the rewritten 060. That line already says: "a reference "060 §2.3" written
before 2026-12-23, in code, in `kernel-language.md` or in another proposal, means a section of
that text". So a reader who opens 060 is told where the section is, and the change to the
"Amends" line saves that reader one step. For the same reason every other citation of a section
of the earlier text stays as it is: "060 §2.3" in 060.1 §8.1 and "060 §1" in 060.1's list of what
is removed (both found by the same check, 2026-12-23), those in other proposals (010.1, 052, 058,
061, 067, 068, future/associated-relations), and those in `kernel-language.md` and in code, which
stage S5 of `KRBX3` goes through. The citations of 060 in the notes that 077 and 060.1 got on
2026-12-21 to 2026-12-23 are of the rewritten text (checked: 077 lines 116, 210, 401, 467 to
471, 660 to 662; 060.1 §10).

## 4. The tickets that hang on the two

| ticket | its last note (2026-12-21) | after decisions 28 to 49 |
|---|---|---|
| `50795`, waits on `KRBX3` | "The question is decided in WI-20261221-KRBX3's stage S0. This ticket is then built, or closed by the answer." | **decided**: decision 28. A variable that a goal has at an untyped column has no proof, wherever that goal is written. So both orders of the two goals are refused. A note says so |
| `BGPXB`, waits on nothing | "Where the clauses have different types at the column … the answer is the new 060's" | **the approved text decides neither case**: a goal that no clause applies to has no answer, and 060 adds no refusal at load (decision 32; §10, item 4). A note corrects the sentence |
| `DAPCN`, waits on `V69PS` and `KRBX3` | its stage S5, the text, waits: `KRBX3`'s last stage writes the text once | holds. The new description of `KRBX3` keeps it in S5 |
| `SQ17T`, waits on `V69PS` | gap 3 is `BGPXB`'s; gap 5's case is rewritten | holds |
| `MP9C8`, critical, waits on nothing | still wrong today; `KRBX3` waits on it | holds. Under the new description it comes before step S3.2 |
| `JPR49` | a walk that the load generates does not touch the native stack limit (decision 5) | holds. Under the approved text a `fill` goal walks no value, so the walk that is left is `narrow`'s. The new description of `KRBX3` says so |
| `WT8WG`, `TC54R`, `VB19N`, `WPBXQ`, `2KC3A` | | not touched by decisions 28 to 49 (read at their last note only) |

**The note for `50795`, as it would be written:**

> 2026-12-23. THE QUESTION IS DECIDED, AND THE TEXT IS APPROVED (docs/design/060-rewrite.md §2.1, decision 28; the user, 2026-12-21: "yes"; proposal 060 §3). A variable that a goal has at an untyped column has no proof, wherever that goal is written. So the order of the two goals does not change what loads: both orders are refused at load, with one message, and the program narrows the value that `carSrc` gives. This ticket asked that both orders load. It stays open until step S3.2 of WI-20261221-KRBX3 builds the rule: its two clauses are a test there, and it is delivered with that step.

**The note for `BGPXB`, as it would be written:**

> 2026-12-23. THE TEXT OF PROPOSAL 060 IS APPROVED, AND IT LEAVES THIS TICKET'S QUESTION OPEN (060 §10, item 4; docs/design/060-rewrite.md §2.1, decision 32). A goal that no clause applies to has no answer, and 060 adds no refusal at load for it. So one sentence of the note of 2026-12-21 is corrected: where the clauses have different types at the column (`p(true, ?y)` over a clause at `Int64` and a clause at `String`), the answer is not the new 060's either. Whether the load refuses such a goal is decided in this ticket, for both cases.

## 5. Proposal 060.1 is not read against the rewrite

The user asked (2026-12-23): "Are 60.1 also needs review?" **Yes.**

`docs/proposals/060.1-written-rule-requirements.md` has about 12 700 words, in two halves:

| part | what it is | built | does the approved 060 touch it? |
|---|---|---|---|
| §1 to §7 | a rule declares its requirements, and none is found in its body | yes (2026-11-05) | little: its header says "Extends: 060 — §1 … and §3", and those are sections of the old text. The new 060 says the same thing in its §7 |
| §8, points 1 to 11 | open questions of the first half | | not read |
| §8, points 12 to 25 (about 3 700 words) | open questions of §9: facts at their types, a column with no written type, a trusted citation | each is decided, and built in stages S2 to S3.5 | **yes** |
| §9, six items (about 2 600 words) | "a rule's types are known at load": the amendment whose ticket is `DAPCN` | S1 to S4 | **yes**, items 4, 5 and 6 |

Passages that state what the approved 060 takes back or changes. I read the first lines of each
point, and not the whole file, so the list is not complete, and a row may read differently once
the point is read in full:

| 060.1 | what it says | the approved 060 |
|---|---|---|
| §8.21 | a column with no written type gets the type found in the rule's body, and that type is the rule's signature | taken back: such a column has no type (§2) |
| §8.18 | a trusted citation still passes its dictionary: "trusted with no dictionary is not representable" | no call is trusted or not trusted (§3). 077 has a note on it since today, at two places |
| §9 item 4, with §8.17 and §8.22 | each fact has its type at load, "written or inferred alike" | a fact with no declared type is untyped (§5) |
| §8.13, §8.25 | a goal over facts that fixes no type is refused | a goal's argument type may be `?`, and `?` matches anything (§6) |
| §9 item 5 | "A value is checked against a type its citation fixed (a typed column's `check`, proposal 077 §9)" | only a value that nothing proves is checked, by `narrow`, before the typed variable gets it ("The rule", item 1) |
| §9 item 6 (about 1 600 words) | a typed column's `SortDomain` is implicit, and every other requirement is written | kept. What changes is what the column runs: nothing in the rule that is called, and a `fill` goal in the caller ("The rule", item 2) |
| the header | "Extends: 060 — §1 (`require[X]` …) and §3 (the annotation is an anchor)" | both are sections of the old text. In the new text they are §7 |

**What the review would be.** The same as for 077: read §8 points 12 to 25 and §9 sentence by
sentence against the approved text, and write a list of changes, each "060.1 now (word for word),
new, why". The parts that are built stay as they are, with a note that says what the rewrite
changes, as in 077. I expect ten to fifteen changes, about the size of the list for 077. The row
of 077's table of stages (section 3.3) goes into the same list. Nothing in it needs a ticket:
`DAPCN`, the ticket of §9, already waits on `KRBX3` for its text.

## 6. The questions, one at a time

1. Asked 2026-12-23: shall the description of `KRBX3` be replaced by the text of section 2.4?
   **Answered: "ok, let make changes to tickets."** Done, with the three notes of sections 3.3
   and 4.
2. Asked 2026-12-23: shall 060.1 be read against the approved 060 now, and its list of changes
   written (section 5)? **Answered: "let review 060.1".** The review is
   `docs/design/060.1-review-after-060.md`. It replaces the table of section 5, which was made
   from the first lines of each point and was incomplete.
