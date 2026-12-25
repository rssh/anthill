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

Proposal 060 rewritten: the caller proves what it passes, and a rule's clauses are chosen at load -- stages S1-S5, S1 first

(Description rewritten 2026-12-23 for the approved text. The notes below, of 2026-12-21 and 2026-12-23, speak of the description as it stood before. Nothing of them is needed besides this text.)

WHAT. docs/proposals/060-clause-level-requirements-and-typed-heads.md, rewritten and approved with the user 2026-12-23. Each decision, 1 to 49, in the user's words: docs/design/060-rewrite.md §2.1. The translation, goal by goal: docs/design/060-translation.md. The thirteen changes to proposal 077 that go with it are written into 077. Nothing of it is built. docs/kernel-language.md says what is built, and changes in the last stage.

WHY. A type in a rule head is tested today when the program runs: a test in front of the clause's body walks the whole value, and the program does not show that walk (decision 1: a walk of a value at a boundary is written in the program). A `fill` goal goes into a value that its variable already has. And a column with no written type gets a type that the load finds in the rule's body, and callers are held to it (060.1 §8.21).

THE RULES TO BUILD (the sections are the proposal's).
- The translation adds three kinds of goal, and no other ("The rule"). After a goal of a body that gives a typed variable of the rule head a value that nothing proves: `narrow[T](?v, ?x, ?open)`. It runs the check of `T` on the value of `?v`. `?x` gets the value only if the check holds, and `?open` gets the parts with no value, each with the `SortDomain` of its type. At the end of that body: `fillEach(?open)`, which gives those parts their values. At the end of the body, the side of `|` or the query that writes a typed variable `?b` which the rule head does not write: `SortDomain[B].fill(?b)`.
- A `fill` goal does nothing for a variable that has a value, and it does not go into a value (§1).
- A clause gets no `fill` goal for a typed variable of its own rule head, and a call runs no test and no `fill` goal in the rule that it calls (§3). The one exception is a cut: in front of each cut, a `fill` goal for each typed variable that a goal written before the cut has.
- A typed position is a typed column of a goal, a typed field of an entity, or a parameter or the declared result of an operation. A column with no written type has no type, and a clause that passes its own untyped column at a typed position is refused (§2). 060.1 §8.21 is taken back.
- The caller proves what it passes (§3). A value passed at a typed position is proven by the typing of the clause (kernel-language §5.3), or the clause is refused at load, and the message says to narrow the value. A written check, `SortDomain[A].check(?x)`, proves nothing: this takes back the built rule that a written check proves at a type parameter of a clause. A variable that a goal has at an untyped column has no proof, wherever that goal is written. A new variable is not passed to an operation.
- `narrow` is given for every type, as `check` and `fill` are. `fillEach` and `narrowAndFill[A](?x, ?y)` are rules of the standard library (§3).
- The choice among a rule's clauses by column type is made at load (§4). For a goal and a clause there are three cases: the clause applies; the clause does not apply; it is not known at load, and then the clause that has the goal is refused. A new variable gets its type from the column, and if the clauses that apply write different types the goal is refused. An argument whose type is a type parameter of its own clause, at a column of another type, is the third case.
- A fact with no declared type is untyped; a fact of an entity keeps its field types (§5).
- Every clause head, of a rule and of a fact, is one kernel term, `anthill.kernel.TypedHead(relation, argument types, arguments)`, and a goal is the same term (§6).
- A value the program writes at a typed position has the type's check run on it at load: it holds, it fails (a load error), or it waits on a variable (then the program narrows the value) (§8). Over a domain written by hand, an operation body that builds a value of the sort from a part the load cannot decide is refused, until proposal 072 is built.
- A host operation's result is proven at its declared type. A debug switch, off by default, tests each host result and stops the run at a wrong one (§3).

STAGES. S0, the text, is done (2026-12-23).
S1 MEASURE, nothing built. Behind a switch, kept as a patch beside its record, count in the gate, the standard library and the examples: (a) the clauses that pass their own untyped column at a typed position; (b) the goals that pass a value with no proof, and among them those where a written check proves the value today; (c) the calls of an operation with a new variable; (d) the goals where the choice of a clause is not known at load, with the two cases of 2026-12-22 and 2026-12-23 counted apart (a new variable at clauses that write different types; a type parameter of the goal's own clause); (e) the goals that no clause applies to; (f) the callers held today to a type found in another rule's body; (g) the bodies, sides of `|` and queries that get a `fill` goal, and the cuts that get one in front; (h) the types at which a value would be narrowed, to see whether `Set`, `Stream` or `Map` are among them (their check is the part of step 6c that WI-20261127-V69PS did not build). The plan is revised with the user on the counts.
S2 THE HEAD AS ONE TERM, AND THE CHOICE AT LOAD. Every clause head is stored as `TypedHead`; the discrimination tree reads it; a goal writes its argument types at load. The choice among a rule's clauses is made at load. The test when the program runs still stands, so no answer moves; what moves is the goals refused as not known at load. Decided with the user in this stage: the names of the two inner parts of `TypedHead` (060 §6), and a column at which one clause writes a type and another writes none (060 §10, item 9).
S3 THE RULE OF PROOF, in two steps. S3.1 `narrow`: `narrow[T](?v, ?x, ?open)` is given for every type, beside `check`, and `fillEach` and `narrowAndFill` are written in the standard library. Nothing is refused yet. Decided with the user first: the namespace that declares the three, and the type of the third column (060 §10, items 6 and 10). S3.2 the rule of proof at every typed position: a column with no written type has no type; a fact with no declared type is untyped; a written check proves nothing; a value the program writes is checked at load. The standard library, the examples and the tests write their types, or `narrowAndFill`.
S4 THE `fill` GOALS OF THE TRANSLATION, AND NOTHING IN THE RULE THAT IS CALLED. A `fill` goal at the end of the body, the side of `|` or the query that writes the variable, and in front of each cut. A `fill` goal does nothing for a variable that has a value. The clause's own `fill` goal and the test in front of its body are removed, and with them the mark of a trusted call and the kernel's type test (step 6f of WI-20261127-V69PS). The debug switch for host results. Decided with the user when the stage reaches them: a variable that no answer holds, and a rule that an operation reads (060 §10, items 7 and 8). This stage comes after S3.2: until the load refuses an untyped rule that passes its own column at a typed column, such a rule has no `fill` goal of its own and relies on the one in the rule that it calls.
S5 THE TEXT of docs/kernel-language.md, agreed with the user first. With it: the last stage of WI-20261127-DAPCN (060.1 §9 S5), what kernel-language says of a typed column for proposal 077, and the references to sections of the old text of 060 in code, tests and kernel-language.md (167 lines in 65 files on 2026-12-23; the old text is docs/design/060-before-the-rewrite.md).

LEFT TO THE BUILD BY THE TEXT, which says what the goals do and not how the build does it: how the clauses of a provision say "nothing for a variable that has a value" for `fill`; how the build finds the parts with no value where a block writes its `check` by hand; how the translated text passes a value that a typed variable already has; whether a rule whose translated body reads no `SortDomain` still takes one; how a stored answer of a tabled goal holds a goal that waits.

NOT IN IT. The explicit bridge from an untyped value to a typed rule, and a refined type over another sort (060 §10, items 5 and 1): later proposals. Whether a goal that no clause applies to is refused at load (060 §10, item 4): WI-20261207-BGPXB. How many programs the rules refuse (060 §10, item 3) is S1's count.

WAITS ON. WI-20261127-V69PS: this ticket builds on `SortDomain.check`, on a domain as a provision and on typed facts, which that ticket has built. Its stage S4 makes a provision the one place that a domain comes from, and `narrow` is derived there. This ticket replaces what that ticket built for a typed column: the check in front of a body, the `fill` after it, and the check at a column with no written type (its steps 3 to 5). WI-20261105-MP9C8 (critical): under §2 more variables have no type, and a dot on a variable with no type answers its own text as data today (`u(box(v: 4), ?x)` answers `?x = box(v: 4).peek`, measured 2026-12-21); that refusal comes before S3.2.

CARRIES. The case of WI-20261207-50795 (the order of two goals): both orders are refused (decision 28), and the two clauses are a test of S3.2. The case `c6` of gap 3 and the case of gap 5 of WI-20261205-SQ17T, as its note of 2026-12-21 rewrites them. Related, with no edge: WI-20261207-BGPXB and WI-20261024-TC54R, recommended before S3; WI-20261130-VB19N, smaller after S3; WI-20261208-JPR49 (a walk that the load generates does not touch the native stack limit: under this text the walk is `narrow`'s); WI-20261017-WPBXQ (072); WI-20261102-2KC3A (scaland reads `rule p(x: T)`, the form of 060 §1).

ACCEPTANCE. S1 is reported first, with its counts, and nothing is built before the plan is revised on them. Every stage's tests DRIVE the capability: the goal is resolved and its answers are asserted, or the load is refused and its message is asserted. Each test names at its site which tests fail with the change backed out, as measured. The gate: rustland/scripts/test.sh, scripts/families.sh, scaland `sbt testFull`. /code-review before each commit.

## Changes

### 2026-12-22T00:00:32Z — feedback — claude

2026-12-21. The description names decisions 1 to 27. Decided since (docs/design/060-rewrite.md §2.1):

28, a variable that a goal has at an untyped column has no proof, wherever that goal is written. 30, a variable that the rule head types is proven in the whole body. 31, `rule narrow[A](?x, ?y: A) :- ?y <=> ?x`. 32, a goal that no clause applies to is the search's matter. 33, a new variable is not passed to an operation. 34, what `<=>` joins with a variable that has no proof has no proof. 35, a written check proves nothing, and the program writes `narrow`. 36, no sign `?:`. 37, the draft's §3 points to the typing of kernel-language §5.3.

38, WHICH REPLACES THE WORDING OF 29: ONLY A VALUE THAT NOTHING PROVES IS TESTED, BEFORE THE TYPED VARIABLE GETS IT. NOTHING STANDS IN FRONT OF A BODY. So the description's line "runs `body`, then `SortDomain[T].fill(?x)` … and tests the value the body bound" no longer holds. The fill lists. The test is where an untyped value comes to a typed variable: an untyped column of a goal of the body, or `<=>` with a value that has no proof. `narrow` is such a place. Stage S4 builds that.

A FAULT OF TODAY'S BUILD THAT S4 REMOVES, and a test for it (the review of 077, docs/design/077-review-after-060.md, finding 1; docs/measurements/077-review/part.anthill). A typed rule called with a variable that is a part of the caller's own typed column is trusted and runs no test, also where its own body takes the value from an untyped rule. `viaPart(?b, ?n)` and `viaPartFirst(?b, ?n)` call the operation `len2` with "junk". After S4 neither does.

Stage S4 also takes step 6f of WI-20261127-V69PS: the kernel's type test is removed.

THE TEXT (stage S0): reading 1 of the draft is approved, with the sentences of decision 38. Readings 2 to 5 are open (060-rewrite.md §2.36).

### 2026-12-23T13:34:04Z — feedback — claude

2026-12-23. STAGE S0 IS DONE: THE TEXT IS APPROVED AND WRITTEN. All five readings are approved (docs/design/060-rewrite.md §2.36). The text is docs/proposals/060-clause-level-requirements-and-typed-heads.md, one file. The thirteen changes to proposal 077 that go with it are written into 077. docs/design/060-draft.md is kept as it was approved, and is no longer the text.

DECIDED SINCE THE NOTE OF 2026-12-21 (060-rewrite.md §2.1). 39, a `fill` goal does nothing for a variable that has a value, and does not go into a value. 40, a clause gets no `fill` goal for a typed variable of its own rule head: the goal stands at the end of the body, or the query, that writes the variable. 41 to 43, `narrow[T](?v, ?x, ?open)` has a third column for the parts with no value, `fillEach(?open)` gives them values, and the library writes `narrowAndFill[A](?x, ?y)` over the two. 45, in front of each cut, a `fill` goal for each typed variable that a goal before the cut has. 46, a new variable at clauses that write different types is refused at load. 47, a side of `|` is a scope. 49, an argument whose type is a type parameter of its own clause, at a column of another type, is refused at load.

So one sentence of the note of 2026-12-21 is corrected: "The fill lists". A `fill` goal gives values only to a variable that has none, at the end of the scope that writes the variable.

LEFT TO THIS TICKET BY THE TEXT, which says what the goals do and not how the build does it: how the clauses of a provision say "nothing for a variable that has a value" for `fill`; how the build finds the parts with no value where a block writes its `check` by hand; how the translated text passes a value that a typed variable already has; whether a rule whose translated body reads no `SortDomain` still takes one; how a stored answer of a tabled goal holds a goal that waits.

NOT DECIDED IN THE TEXT (060 §10). Item 3, how many programs the rules refuse, needs the rules built behind a switch. Items 4 and 6 to 10 are asked of the user when a stage reaches them.

WHEN THE RULES ARE BUILT: docs/kernel-language.md §5.3 is rewritten for them, with the user. 167 lines in 65 files cite a section of the old text of 060 by its number ("060 §2.3"), in code, tests, kernel-language.md, tickets and other proposals. The old text is kept in docs/design/060-before-the-rewrite.md. The references in code, tests and kernel-language.md are changed to the new text then.

### 2026-12-23T18:18:00Z — feedback — claude

PROPOSAL 060.1 REVIEWED AGAINST THE APPROVED TEXT, 2026-12-23 (docs/design/060.1-review-after-060.md). Two more decisions, 50 and 51 (docs/design/060-rewrite.md §2.1). What they add to this ticket:

- S2 REMOVES THE LOOKUP OF 060.1 §8.16. Today a goal at a type parameter of its own clause takes the facts kept under the type that the citation's `SortDomain` names (built in WI-20261127-V69PS, step S3.4): `rule tag[T](?x: Wrap[T]) :- holder(h: ?x)` loads, and `tag[T = Int64](?x)` answers `wrap(v: 1)` alone (measured 2026-12-23, docs/measurements/060.1-review/tag-over-facts-today.txt). With S2 that rule is refused at load (decision 50; the user: "Agree with way A"). It is the second case of count (d) of S1, so S1 says how many goals move. A receiver bracket at a type parameter of its own clause (060.1 §8.25) is refused in the same way.
- NOTHING IS DECIDED BY A TYPE WHEN THE PROGRAM RUNS (decision 51; the user: "we should not compare types in runtime, we should do it at compile-time"; the one case of work with types at run time is error handling, TypePatterns). 060 §6 is reworded for it, and the design is the same: the load chooses the clauses and asks there whether one sort refines another; the search finds the clauses of a goal by its term, and the types are constants in that term, written at load. So in S2 the tree's step over the types is a match of constants: it asks no subtype question, and by item 7 of the rule no later goal reads a type from it. The same lookup can be compiled into the name of the relation, if that is needed; it is not asked for.
- S5, ONE MORE SENTENCE OF kernel-language TO WRITE AGAIN. §8.3's "A clause that changes how a sealed relation's columns read" is worded for a relation's columns, read from all its clauses together. With the choice among clauses made at load, it is said for that choice (060.1 §10, row 10; the review's section 3.8). How a later load is judged does not change: a load that nothing sealed has every body typed again, and a sealed load is typed once.
- S5 ALSO CHANGES two examples of kernel-language §5.3: `tag` becomes a refusal, and `rule g[A](?a: A) :- src(?a), Summable[A]` over `fact src(7)` loads, because the fact is untyped (060.1 §10, row 11).
- TESTS THAT MOVE WITH S3.2, where a fact of no entity becomes untyped: those of 2026-12-05 for a later load, in wi_dapcn_s34_facts_by_type_test.rs. The facts of `kw` and `kv` are kept under no type then. Read from the rules, not run.
- PROPOSAL 077 has two notes reworded, for decision 50 and for the user's reading of "trusted" (typechecked): §9, and open question 9. Proposal 060 §9 lists the third way that was weighed for a type parameter of a clause: the choice made when the program runs.

### 2026-12-25T11:13:31Z — feedback — claude

NOTE (2026-12-25, from stage S4 of WI-20261127-V69PS; Question 12 of docs/design/077-s4-plan.md). A function with an effect in a rule body, the user's rule: a rule body is refused where it CALLS a function that performs an effect, and not where it gives one to another rule ("durint typing we can *know exactly*  is function is called and if effect triggered", "refuse is f is *actually called"). To build with this ticket. (1) The refusal of a function that is handed to a relation is removed. (2) A call in a rule body whose effect the clause does not know is refused, as in an operation body: an effect that is a type parameter of the rule, and a function variable with no type; the rewrite refuses the second by its own rule, an untyped variable at a parameter of an operation. (3) A call written `?f(…)` in a rule body is typechecked as a call: today it loads at any type, and the search does not run it; whether it then runs, as 068 §1 says of an application, is settled there. (4) kernel-language §5.3: the sentences from "A row the clause leaves open names no effect" to "is refused at `applies` alone" are replaced by the text of Question 12, shown to the user first. MEASURES: the 22 programs of docs/measurements/077-s4/effect-goal/ (answers.txt has what the build of 2026-12-25 answers): groups A and B load; of group C, `applies` and `appliesR` are refused; group D is refused or runs. The goal `SortDomain[B].fill(?b)` that the translation writes at a function type with an effect then loads when a program writes it.

