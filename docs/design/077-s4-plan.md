# Proposal 077, stage S4: the plan

**What this file is for.** Stage S4 of the ticket `WI-20261127-V69PS` is the next step. The user,
2026-12-23: "ok", to "shall I start stage S4 of WI-20261127-V69PS now, with its plan first?" This
file is that plan. It was written before any code was changed, and each step is recorded in it as
it was built (sections 7, 8, 11 and 13). The whole stage was committed at once, on 2026-12-25.

**What is measured, and what is read.** Section 2 is measured, on 2026-12-23, with the debug build
of 2026-12-21 (the tree of commit 05b867c04; no source file is newer than that binary). Its
programs are in `docs/measurements/077-s4/`, with the two scripts that run them (`run.sh`,
`run-lib.sh`) and what they printed (`before.txt`, `before-lib.txt`). Section 3 is read from the
code, and its numbers are counted with `grep`. Sections 4 to 6 are the plan, and nothing in them
is run.

**Words.** *A domain block*: a `provides SortDomain[…] where … end` clause in a sort, with the
rules `fill` and `check`. *The table of domains*: what the Rust code keeps for each sort beside
its provisions (`KnowledgeBase::sort_domains`), to find the clauses of its `fill` and of its
`check`. No program sees it. *An infinite primitive type*: `Int64`, `BigInt`, `Float`, `String`.
`Bool` is the fifth primitive type, and it has two values.

## RESUME (written 2026-12-25, at a session shutdown that the user asked for)

**The ticket `WI-20261127-V69PS` is delivered, 2026-12-27 (17.4).** Everything below that speaks
of open work of this ticket is done. What follows the ticket is items 4 and 5 of "What comes
next", and the two things under "Asked, and not answered" and "Open, for the proposal".

For a session that has none of the conversation. The user, 2026-12-25: "can we prepare to session
shutdowm?"

*(The same day, after the restart; the user: "restored, can continue". The machine was restarted
at 18:21. The tree was clean at 6ed351865 and the kept patch applied. The scratch folder under
`/tmp` was empty. The work on the two fixes was started again in the background, from the patch,
in a new worktree: its tests, the back-outs, the load recipes, the families and the gate. The
question of 16.1 was asked again.)*

**Where the ticket `WI-20261127-V69PS` stands.**

| what | state |
|---|---|
| stage S4, steps 2, 3, 5 and 6 | built, committed and pushed (c17f30fe6; sections 7, 8, 11, 13) |
| the cache of provider layouts | built, committed and pushed (f03836356; section 14) |
| the two fixes of step 6d that are typing at load (section 15) | BUILT, reviewed, gated and committed the same day, after the restart (15.1). Of the five cases that they do not decide, three are decided by the user's rule of 2026-12-26, and all five are on the ticket `WI-20261017-8QY61`, the last two as not decided (15.2) |
| stage S5, the text (section 16) | THE TEXT IS COMPLETE (2026-12-26): each of the eleven pieces is decided by the user. Pieces 1 and 2 are committed (c9d6c59c0). The rest is committed 2026-12-27, in the commit after the one that holds the code: piece 3 (a) in kernel-language §5.4, pieces 5 and 6 and the paragraph on the order of a `fill`'s values in §8.3 and §5.3 (16.5 to 16.7), piece 7 in proposal 077 §1 and §9 (16.8), pieces 8 and 9 in proposal 077 §6 (16.9), piece 10 in proposal 066 §3 (16.10), piece 11 in kernel-language §5.3 (16.11). Pieces 3 (b) and 4 get no sentence. A wrong answer of the build was found at piece 4; its repair is built, reviewed, through the full test run, and committed 2026-12-27 (16.4) |
| the cases that the ticket measured and did not decide (section 17) | SHOWN TO THE USER 2026-12-26, fourteen cases. Decided: the three with no ticket that gave a wrong answer or no value with no message are refused at load. BUILT, with 13 test rows, the back-outs measured and `/code-review high` run (17.1); committed 2026-12-27 with the repair. Three more with no ticket stay recorded; eight go with a ticket that exists |

**What the user has said about the open work** (word for word, 2026-12-25).

- On the two fixes: "ok,  commit and push fixes.  What's next?" So they are committed and pushed
  when they are finished: built, their tests written with the back-outs measured, `/code-review
  high` run, the gate (`rustland/scripts/test.sh`), `scripts/families.sh` and the two other load
  recipes run. The commit message is one long paragraph, with no attribution line.
- On the idea of `l.sortDomain` (question 14): "lets write to ticket then discuss before
  implementation", and "We need to have proposal. for this (060.2 ?),  write this in ticket". It
  is on the ticket WI-20261225-C0GK0. Nothing of it is built.

**Asked, and not answered.**

1. Section 16.1: "Shall the four places of kernel-language §5.3 read as the new text?" (piece 1 of
   stage S5). *Answered after the restart: "yes"; applied.*
2. Question 14, at its end: whether a typed rule over a type that provides `Additive` (`rule
   sum[A](?a: A, ?b: A, ?c: A) :- Additive[A], …`, which works today) is the case that the user
   means by "we need sort by Additive be used in typed rules".
3. Of stage S5's text nothing is asked: each of its eleven pieces is decided (2026-12-26,
   section 16).

**Not asked yet.** Cases 2 and 3 of what the two fixes of step 6d do not decide (15.2): they
are on the ticket `WI-20261017-8QY61` as not decided, with the rule that the user decided for
the other three cases. And, in proposal 077 §9, the row of the table "What each use becomes"
that names the outer-type test for a function type, a spec, an abstract sort and a tuple (16.8).
And a program that writes its domain in the way that proposal 077 removes, a rule named `domain`
in the sort's body: it loads with no message, and its rule is not read as the domain (16.9).

**Open, for the proposal that WI-20261225-C0GK0 starts with, and not to be decided by a build.**
Whether a sort like `Additive` has a `SortDomain`. Proposal 077, open question 9, decided
2026-11-27, says that every type has one. The step list of this ticket says "A spec gets none",
and the build gives it none. kernel-language §5.3 says "Other sorts with no constructors have no
domain yet." The user, 2026-12-25: "Actually,  I'm not sure - are types like additive need to
have SortDomain ?" The three texts are under question 14, "A sort like `Additive`".

**What comes next, in order** (told to the user 2026-12-25).

1. Finish the two fixes; commit and push. *(Done after the restart: 15.1.)*
2. Stage S5, piece by piece: each piece is shown as now (word for word), new, why, and is applied
   only after the user's answer. Short sentences, one idea in each.
3. Then this ticket is done. Before that, the findings that are measured and not decided (11.5
   and 13.4) are shown to the user once, for a decision on each. *(Done 2026-12-26: section 17.
   Committed 2026-12-27: the repair of 16.4, the three refusals of 17.1 and the text of stage
   S5. Merged with the remote's six commits and pushed 2026-12-27 (a96ab8f46; the merged tree is
   measured, 17.3). The ticket is delivered, 2026-12-27 (17.4).)*
4. WI-20261221-KRBX3, the build of the rewrite of 060: its stage S1 measures and builds nothing.
   It waits on this ticket and on WI-20261105-MP9C8, which is open.
5. The proposal for WI-20261225-C0GK0, discussed with the user before anything is built.

**What to read first.** This section. Section 15 and
`docs/measurements/077-s4/step6d-typing/RESUME.md`. Section 16. Questions 13 and 14 in section 6.
The notes of 2026-12-21 and 2026-12-23 on the ticket WI-20261127-V69PS. `CLAUDE.md` and
`rustland/CLAUDE.md`.

**The files.**

| what | where |
|---|---|
| the record of the two fixes | `docs/measurements/077-s4/step6d-typing/`: `RESUME.md` (the state at the shutdown, with a note of what was finished after it), the programs, `run.sh`, `answers-before.txt`, `answers-after.txt`, `backouts.py`, `backouts.txt`. The patch that was kept at the shutdown is removed: the change is committed |
| the two trees in which the fixes were made | the git worktrees `.claude/worktrees/agent-ad9ce2a04e41c81b9` (5.8 GB) and `.claude/worktrees/agent-a2f94008cb1476b03` (29 GB), if they are still there. Nothing in them is needed; both may be removed |
| the programs that the new text of the spec cites | `docs/measurements/077-s4/s5-text/` |
| the programs of questions 12, 13 and 14 | `docs/measurements/077-s4/effect-goal/`, `bare-field/` |
| the release build used for "the build of today" in questions 13 and 14 and in section 16 | `rustland/target/077-s4-cache/anthill-cache`: the code of f03836356. It is OLDER than `main`, which has two commits of 2026-12-25 from the remote (98651b626, cc57dc977). Build a new one before a new measurement |

**First steps.**

1. `git status --short` and `git log -3`. `git status --short -- rustland stdlib` must print
   nothing before the patch is applied: no product code is changed on `main`, and no temporary
   switch is in it.
2. *(Done after the restart: the fixes are finished and committed, and 16.1 is answered.)* Go on
   with the pieces of stage S5, from the question of 16.3, and ask the cases of 15.2 one at a
   time.

## 1. The result in short

1. **What the row S4 promises a program already holds.** The row S4 of the table in 077 §8 says:
   "row 4's `Box` written as a provision answers 4 / 2 / 3". It does, on today's build (2.1). It
   was built with stage S2.
2. **So S4 changes no answer of a program.** It changes where the code of a domain is kept. Two
   things are left of it:
   - The domains of the five primitive types are made in Rust. 077 §1 wants them written in the
     library.
   - The search finds the clauses of `fill` and `check` through the table of domains. Every other
     spec's rule members are found through one general table, built in stage S2.
3. **Found on the way.** A domain block written inside the library's own `Bool` or `Int64` loads,
   and is not used. There is no message (2.4).
4. **077 §6 lists what goes.** Part of that list is gone already, and part belongs to the build of
   the rewrite of 060 (section 3, section 5).
5. **The questions are yours** (section 6). Questions 1, 5, 4, 6, 7, 2, 8, 9, 10 and 11 are
   answered. By question 11 three tickets are filed, for Stages B, C and D of proposal 076.
   Question 12, a `SortDomain` goal at a function type that performs an effect, is answered by
   the user with a rule of their own: a rule body is refused where it calls a function that
   performs an effect, and not where it gives one to another rule. It is built with the rewrite
   of 060 (the user: "yes, agree"); a note on WI-20261221-KRBX3 holds it.
   Finding 1 of 11.5, a field written with no type argument: the sort has no `SortDomain`
   today; with one refusal taken out of the compiler it has one (an experiment). It is not built
   in this stage. By the note of 2026-12-21 on this ticket, not every type has a `SortDomain`
   at the end of it: `Set`, `Stream`, `Map` and the types of step 6d get theirs when a program
   needs one. Two fixes of step 6d that are typing at load are still owed by this ticket (11.5).
   By question 13 a ticket is filed for the rest of `SortDomain`, which no ticket held:
   WI-20261225-C0GK0 (the user: "ok, than file the ticket"). The user then, on its design: it
   "will need soemthing like proposal 077.1"; the three points, word for word, and what the build
   does today for each, are under question 13. Question 14: the user's idea of `l.sortDomain`,
   read as a value that keeps the `SortDomain` of a type argument that is not written. It is on
   the ticket with the user's words: it needs a proposal of its own ("060.2 ?") and is discussed
   before anything is built; and the user is not sure that a sort like `Additive` needs a
   `SortDomain` at all. The two fixes of step 6d are measured, and not built: section 15.
   Question 3 is not asked yet.
6. **Built so far:** steps 2, 3, 5 and 6 (sections 7, 8, 11 and 13). Step 6 moves one thing that a
   program sees, by the answer to question 10: a `fill` that a program writes gives its values in
   the order of their size, as a `fill` that the compiler makes does (13.3). After step 6, and not
   committed with it: a provider's layout is computed once and kept (section 14; committed
   2026-12-25, f03836356).

## 2. Measured today

### 2.1 `Box` with a written domain

`docs/measurements/077-s4/box.anthill`, the whole file:

```anthill
namespace s4box
  import anthill.prelude.{Int64, Error}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
    entity blue
  end
  sort One
    entity one
  end
  sort Box[T]
    entity nobox
    entity box(v: T)
    provides SortDomain[T = Box[T = T]] :- SortDomain[T = T] where
      rule fill(nobox) :- true
      rule fill(box(v: ?v)) :- SortDomain[T = T].fill(?v)
    end
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation atColour() -> Int64 effects {Error} = countAt[X = Box[T = Colour]]()
    operation atOne() -> Int64 effects {Error} = countAt[X = Box[T = One]]()
    operation atBoxOne() -> Int64 effects {Error} = countAt[X = Box[T = Box[T = One]]]()
  end
  rule qColour(?n) :- ?n <=> Driver.atColour()
  rule qOne(?n) :- ?n <=> Driver.atOne()
  rule qBoxOne(?n) :- ?n <=> Driver.atBoxOne()
  rule colBC(?x: Box[T = Colour]) :- true
  rule chk(?x) :- SortDomain[T = Box[T = Colour]].check(?x)
end
```

Two controls stand beside it. `box-narrow.anthill` is the same file, and its domain block leaves
the clause `rule fill(nobox) :- true` out. `box-derived.anthill` is the same file with no domain
block.

| query | `box`: as above | `box-narrow`: no clause for `nobox` | `box-derived`: no block |
|---|---|---|---|
| `qColour(?n)`, the values of `Box[Colour]` | 4 | 3 | 4 |
| `qOne(?n)`, the values of `Box[One]` | 2 | 1 | 2 |
| `qBoxOne(?n)`, the values of `Box[Box[One]]` | 3 | 1 | 3 |
| `colBC(?x)` | `nobox`, `box(v: red)`, `box(v: green)`, `box(v: blue)` | the three `box(…)` | as `box` |
| `chk(nobox)` | true | no answer | true |
| `chk(box(v: red))` | true | true | true |

So the written block is the domain that answers: with one clause left out, each count follows it.
And the block reads the domain of its element through the condition `:- SortDomain[T = T]`.

### 2.2 The primitive types

`docs/measurements/077-s4/prims.anthill`, the whole file:

```anthill
namespace s4prim
  import anthill.prelude.{Int64, Bool, String, List, Error}
  import anthill.reflect.{SortDomain}

  rule anyInt(?x: Int64) :- true
  rule anyBool(?x: Bool) :- true
  rule anyStr(?x: String) :- true
  rule fillInt(?x) :- SortDomain[T = Int64].fill(?x)
  rule fillBool(?x) :- SortDomain[T = Bool].fill(?x)
  rule chkInt(?x) :- SortDomain[T = Int64].check(?x)
  rule chkBool(?x) :- SortDomain[T = Bool].check(?x)
  rule boolList(?l: List[T = Bool]) :- true
  rule intList(?l: List[T = Int64]) :- true
  rule lateGood(?x) :- fillInt(?x), ?x <=> 3
  rule lateBad(?x) :- fillInt(?x), ?x <=> "a"
end
```

| query | answer |
|---|---|
| `anyBool(?x)`, `fillBool(?x)` | `true`, `false` |
| `chkBool(true)` | true |
| `boolList(?l)` | `nil`, `[true]`, `[false]`, `[true, true]`, `[false, true]`, `[true, false]`, `[false, false]`, `[true, true, true]`, … |
| `anyInt(?x)` | one answer. `?x` has no value, and two goals are left waiting: `__domain_guard(?_, Int64)`, `domain(?_, Int64)` |
| `anyStr(?x)` | the same, at `String` |
| `anyInt(3)`, `fillInt(3)`, `chkInt(3)` | true |
| `fillInt(?x)`, `chkInt(?x)` | one answer, and `domain(?_, Int64)` is left waiting |
| `fillInt("a")` | no answer |
| `chkInt("a")`, `chkBool(3)` | the query is refused when it is loaded: "type mismatch in chkInt._1 (rule-column): expected Int64, got String" |
| `intList(?l)` | `nil`, `[?_]`, `[?_, ?_]`, …; for each element `domain(?_, Int64)` is left waiting |
| `lateGood(?x)` | `3` |
| `lateBad(?x)` | no answer |

So the domain of `Bool` gives its two values. The domain of an infinite primitive type gives no
value. It is the kernel's goal `domain(?x, Int64)`: it waits for a value, and then it holds of an
`Int64` and of nothing else.

### 2.3 A domain block that writes both `fill` and `check`

`docs/measurements/077-s4/both-members.anthill`, its sort:

```anthill
  sort Hue
    entity hr
    entity hg
    provides SortDomain[T = Hue] where
      rule fill(?x) :- check(?x)
      rule check(?x) :- nonvar(?x), ?x <=> hr
    end
  end
  rule fillH(?x) :- SortDomain[T = Hue].fill(?x)
  rule late(?x) :- fillH(?x), ?x <=> hr
  rule lateBad(?x) :- fillH(?x), ?x <=> hg
```

| query | answer |
|---|---|
| `fillH(?x)` | one answer, and `nonvar(?_), check#SortDomain(?_)` is left waiting |
| `fillH(hr)` | true |
| `fillH(hg)` | no answer |
| `late(?x)` | `hr` |
| `lateBad(?x)` | no answer |

`host-test-as-goal.anthill` is the same file, and its `check` is `rule check(?x) :-
can_be_sort(?x)`. `can_be_sort` is a host operation of the reflect library, `operation
can_be_sort(t: Term) -> Bool`, which holds of every value but a literal. There `fillH(?x)` waits
in the same way, `fillH(hg)` is true, and `fillH(3)` has no answer.

So a library can write, today, a domain that gives no value and tests a value that comes later,
and it needs no `domain` goal for that. `fill` calls the block's own `check`, and `check` calls a
test, which may be a host operation. The waiting needs no `nonvar` written: the load puts it in
front of a written `check`. In `host-test-as-goal` the block writes no `nonvar`, and `fillH(?x)`
is left waiting with `nonvar(?_), check#SortDomain(?_)`.

### 2.4 A domain block inside the library's own `Bool` and `Int64`

`run-lib.sh` copies the library, writes a block into the copy, and loads the copy with
`prims.anthill` in one load, as the library's own files are loaded (`--no-stdlib`).

| the copy of the library | query | answer | so |
|---|---|---|---|
| as it is | `anyBool(?x)` | `true`, `false` | this way of loading answers as the built-in library does |
| `Bool` gets a block with `rule fill(true) :- true` alone | `anyBool(?x)` | `true`, `false` | the block is not used |
| | `chkBool(false)` | true | |
| `Int64` gets a block with `rule fill(?x) :- check(?x)` and `rule check(?x) :- ?x <=> 7` | `anyInt(3)`, `chkInt(3)` | true | the block is not used |
| | `fillInt(?x)` | `domain(?_, Int64)` is left waiting | the domain made in Rust answers |

Both copies load with no message. A sort of a program that writes a domain block gets that block
(2.1), so this is a hole for the five primitive types alone.

A program cannot write such a block from outside either: `prim-by-program.anthill` writes it in an
entry at `anthill.prelude.Bool`, and is refused at load, "a provision's `where` member block is
admitted only in a sort or enum body".

## 3. What 077 §6 says goes, and where each stands

| 077 §6, "What goes" | today | whose |
|---|---|---|
| the table of domains: `sort_domains`, `SortDomainEntry`, `SortDomainKind`, `fill_relations` | there. One entry for each sort. 24 lines in 10 files read it, beside the code that makes the domains and the code that copies the table (section 9; this row said 23 until step 4 counted again) | steps 4 to 6 |
| `kb::sort_domain_derive`, "its demand gate and layout check" | the demand gate is gone (stage S3). The layout check is there, 77 lines | step 6 |
| `fill_derive::FINITE_PRIMITIVES` and the primitive types' domains made in Rust | there | steps 2 and 3 |
| `__domain_sub`, and the `Written` arm of `fill_goal` with its `__unrouted` reads | there | step 5 |
| the typer's `own_fill_kind` | there, used in 2 places | step 5 |
| the table arm of `typing::sort_domain_route`, and `domain_evidence_of_type` (a provider built from a type while the program runs) | there | not S4: section 5 |
| a `domain(?x)` rule in a sort as its domain, its arity checks, its refusal with type parameters | gone, 2026-12-18 ("The old domain spellings, removed") | nothing to do |
| "both defects of the problem's row 2" | fixed in stage S3 | nothing to do |
| `anthill.kernel.domain` as a name a program writes | refused at load since stage S3b. The kernel's goal itself is there | not S4: section 5 |

Tests that name what goes (files under `rustland/*/tests`): `apply_domain` in 13, `__fill` in 7,
the text `domain(?_` of a waiting answer in 5, `FINITE_PRIMITIVES` in 2 (in comments).

## 4. The steps

Each step that changes code has tests that run the goal and assert its answers, and each test
names the tests that fail when the step is backed out, as measured. The gate of each:
`rustland/scripts/test.sh`, `scripts/families.sh`, and scaland `sbt testFull` (steps 2 and 3 change
the library's text, which scaland parses). `/code-review` before each commit.

**Step 1. Measure.** Done: section 2 and section 3.

**Step 2. `Bool` writes its domain in the library.**

- New lines in `sort anthill.prelude.Bool` (`stdlib/anthill/prelude/bool.anthill`):

  ```anthill
  import anthill.reflect.{SortDomain}
  provides SortDomain[T = Bool] where
    rule fill(true) :- true
    rule fill(false) :- true
  end
  ```

  Its `check` is made from its `fill`, as for every written domain (2.1: `chk(nobox)` follows the
  block).
- The load uses a domain block of a primitive type. Today it does not (2.4).
- `FINITE_PRIMITIVES` goes, with the Rust code that makes a clause for each literal.
- No answer of 2.2 moves. Its rows for `Bool` are the tests, with the order of `boolList`. The
  control is the row of 2.4: the copy of the library whose block leaves `false` out must answer
  `true` alone. On today's build it answers both, so that test fails when the step is backed out.
- Measured before and after: the time to check and to give lists of `Bool`. The search builds the
  goal of a written domain by another path than the goal of a domain made in Rust (read from the
  code, not measured). If the step is slower, step 5 is where it is repaired, and the plan is
  revised with you first.

**Step 3. The four infinite primitive types write their domains in the library.** Its text is
question 1. With it the Rust code that gives them the kernel's `domain` goal as their `fill` goes
(`derive_primitives`, `derive_outer_type_test`), and one of the kinds of the table
(`OuterTypeTest`). The rows of 2.2 are the tests. What a waiting answer prints changes, if the way
chosen changes it, and the five test files that pin that text change with it.

**Step 4. Measure the readers of the table.** For each of the 23 lines: what it reads, and
whether stage S4 of the build of the rewrite (`WI-20261221-KRBX3`) removes it. That stage removes
the test in front of a typed rule's body and the kernel's type test. Then question 2 is asked,
with the counts. Done 2026-12-24: section 9. The lines are 24.

**Step 5. One table of rule members.** `fill` and `check` of `SortDomain` are kept where the rule
members of every other spec are kept (`rule_members`; stage S2 left the domains out of it: "They
are filed when the `SortDomain` table goes (S4)"). A goal at `fill` or `check` finds its clauses
there. The clauses that the load makes from a sort's constructors are made as a block's clauses
are written, and are then treated by the code that treats a written block. `__domain_sub`,
`fill_relations`, `own_fill_kind` and the `Written` arm of `fill_goal` go. No answer moves.

*As built (section 11, 2026-12-25):* `fill_goal` is gone. `__domain_sub`, `fill_relations` and
`own_fill_kind` stay until step 6 (11.2). The answers that moved are in 11.4.

**Step 6. The rest of an entry, and the table itself.** The layout of a domain's provider is read
from its provision, written or made at the call. The copy of the layout in the table goes, and
with it the check that the two agree. Some providers run no clause: a tuple's, a function type's,
an effect's, the provider of a sort that is checked only at load, a provider of one value. They
stay cases of the search, as they are. Then `sort_domains`, `SortDomainEntry` and `SortDomainKind`
are deleted. No answer moves.

*As built (section 13, 2026-12-25):* the table and its three types are deleted. The check stays,
because it does not check what this paragraph says (13.2). With question 10, the order of the
values of a `fill` that a program writes moves (13.3). `__domain_sub` stays (12.3).

**Stage S5, the text**, is this ticket's last stage: `docs/kernel-language.md` §5.3 and §8.7, and
proposal 066 §3, each piece agreed with the user first. One part of it waits: what
kernel-language says of a typed column's test and of its `fill` is written once, with the last
stage of `WI-20261221-KRBX3`. The ticket's note of 2026-12-21: "Stage S5, the text, does in part:
what it says of the check in front of a body is written once, in that ticket's last stage." Its
note of 2026-12-23: "So S5 is docs/kernel-language.md §5.3 and §8.7, and 066 §3. What
kernel-language says of a typed column's test and of its `fill` is written in the last stage of
WI-20261221-KRBX3". The row S5 of 077 §8 says the same (approved by the user 2026-12-23).

*(Corrected 2026-12-25. Until then this sentence read: "is written once, with the last stage of
`WI-20261221-KRBX3`". That left "in part" out, and the commit message of c17f30fe6 repeats it:
"Left: stage S5, the text of kernel-language.md and of proposal 077, written once with the last
stage of WI-20261221-KRBX3".)*

## 5. What S4 leaves to the build of the rewrite of 060

Stage S4 changes where a domain comes from. It does not change when a test runs. These four are
about when a test runs, and they are stage S4 of `WI-20261221-KRBX3`:

- **The kernel's type test**, `domain` and `__domain_guard`. Its removal was step 6f of this
  ticket. The ticket's note: "STEP 6f, the removal of the kernel's type test, is stage S4 of
  WI-20261221-KRBX3."
- **The test in front of a typed rule's body, and the `fill` after it.** They are the forms of
  the goal `apply_domain` that carry a type.
- **A type passed where a provider goes**, with the provider then built from it while the program
  runs (`domain_evidence_of_type`). 077 §6 lists it for S4. Read from `lower_apply_domain`, not
  counted: the type comes from the goal of a typed column. Step 4 counts it. If it has no other
  source, it goes with the two points above, and nothing looks for a domain while the program
  runs (decided 2026-12-19). *Step 4 measured it (9.3), and this reading was wrong: a typed
  column hands a provider built at load, and the type comes from the clauses that the load makes
  from a sort's constructors. So this point does not go with the two above. Step 5 of this plan
  removes it.*
- **The `fill` of an infinite primitive type.** With the rewrite it gives no value and leaves no
  test waiting (the note of 2026-12-22 in 077 §1). That stage changes one line of the library.

One more thing is not S4's, and no stage holds it yet. It was recorded on 2026-12-18 and is not
changed: the head of a written `fill` is not typechecked at the type of its provision. `provides
SortDomain[T = Inside[T = T]] where rule fill(inside(v: red)) :- true end` loads, and
`inside(v: red)` is then counted as a value of `Inside[Bool]`
(`docs/measurements/077-s3b/sd/own-narrowfill.anthill`). It is named here so that it is not lost.
It is not asked now.

## 6. The questions, one at a time

### Question 1 (asked 2026-12-23): how does the library write the domain of an infinite primitive type?

**077 §1 now** (word for word): "**A primitive's provision is written in the stdlib's source**,
not in Rust: `Int64`'s body gains `provides SortDomain[T = Int64] where rule fill(?x) :-
domain(?x, Int64) end`, and `Bool`'s block its two cases (`rule fill(true) :- true`, `rule
fill(false) :- true`), in place of `fill_derive::FINITE_PRIMITIVES`."

**077 §6 now** (word for word, the last item of "What goes"): "`anthill.kernel.domain` as a name a
program writes (§9): a written goal is `SortDomain[T = T].check`, and the builtin stays only as
the outer-type test inside the primitives' provisions."

**The ticket's note of 2026-12-23** (word for word): "STAGE S4, THE DOMAINS OF THE PRIMITIVE TYPES.
077 §1 writes `Int64`'s `fill` as `rule fill(?x) :- domain(?x, Int64)`, a test that waits for a
value. The note that 077 §1 has since today says that such a `fill` gives no value and leaves no
test waiting. S4 is built before the rewrite is, so it writes the `fill` that today's build needs,
and stage S4 of WI-20261221-KRBX3 changes it. The plan of S4 says which form it writes."

So the question is which form. The form of 077 §1 writes the kernel's goal `domain`, and that
goal takes a type as its argument when the program runs. On 2026-12-14 you decided that the
kernel's type test is removed ("WE HAVE NO DOMAIN, IT SHOULD BE ELIMINATED !!!"), and a program
that writes it is refused at load since stage S3b. So the form of 077 §1 is not offered as a way,
and 077 §1 and §6 get a note for it (question 3).

**What the domain of `Int64` must do.** Today (2.2): give no value, wait for a value, and then
hold of an `Int64` and of nothing else. When the rewrite of 060 is built: `fill` gives no value
and leaves no test waiting, and `check` holds of an `Int64` and of nothing else; `narrow` runs
`check`.

**Way A. Each of the four types has a test of its own, a host operation, and its block calls
it.**

```anthill
sort anthill.prelude.Int64
  import anthill.reflect.{SortDomain, Term}
  …                                                         -- the sort's text as it is today
  operation isInt64(x: Term) -> Bool @[host_implemented]    -- is `x` a value of `Int64`

  provides SortDomain[T = Int64] where
    rule fill(?x) :- check(?x)       -- gives no value: `check` waits for one, and tests it
    rule check(?x) :- isInt64(?x)
  end
end
```

- New: four host operations, one for each type. The library has no test of this kind today: the
  reflect library has `term_as_int` and `term_as_string`, and nothing for `BigInt` and `Float`.
  The names and the place of the four are shown to you before they are written.
- Measured on today's build with another host test in the place of `isInt64` (2.3): the block
  loads, waits, and tests.
- No type is passed when the program runs: each test is its type's own.
- When the rewrite is built, one line changes, to `rule fill(?x) :- true`. `check` stays as it is,
  and it is the test that `narrow` runs at `Int64`.
- What a waiting answer prints changes: `nonvar(?_), check#SortDomain(?_)`, where it prints
  `domain(?_, Int64)` today. Five test files pin that text.

**Way B. The two members are the host's.**

```anthill
  provides SortDomain[T = Int64] where
    rule fill(?x) @[host_implemented]
    rule check(?x) @[host_implemented]
  end
```

- New in the language: a rule whose clauses the host gives. It is not built, and no ticket holds
  it (it was spoken of on 2026-11-23, as host functions that give a variable its value). This is
  the largest way.

**Way C. `Bool` now. The four infinite types stay made in Rust until stage S4 of the build of the
rewrite, which writes them once.** This is the way that keeps what is built.

- No line of the library is written twice.
- The ticket's note of 2026-12-23 says that S4 writes these domains. Way C takes that back.
- That stage then needs the same test as way A, for `check`. So way C moves the question to
  later, and does not answer it.
- Until then the library's text does not show these four domains. A block written there is
  refused with a message, where it is silently not used today (2.4).

**Recommended: way A.** Its `check` is the final text, and only the line of `fill` is written
again.

**Answered (the user, 2026-12-23): "A".** The library writes the four domains as in way A. The
names of the four host tests and their place are shown before step 3 writes them.

### Question 5 (asked 2026-12-23): what does the Scala port do with the rules of a provision's `where` block?

Found while step 2 was tested. Section 7.5 has the measurements.

**What happens now.** The Scala port (`scaland/`) reads the same library files as the Rust
build. Since stage S2 its loader refuses a rule in a provision's `where` block, on purpose:

```
a rule in a provision's `where` block is not loaded by scaland: rustland reads it as a rule of
the block's own sort (proposal 077)
```

The library's `Bool` writes such a block since step 2. So the port cannot load the library:
`sbt testFull` gives 164 failed of 820 (it was green). The Rust suite is green.

**What the port is.** It has no typer. It reads the type of a typed column past: for `rule
anyB(?x: Bool) :- true`, the goal `anyB(?x)` has one answer there, and `?x` has no value (the
Rust build answers `true`, `false`). It has no domain of any sort, made or written: the goal
`SortDomain[T = Bool].fill(?x)` loads there and has no answer. Both were so before step 2.

**Way 1. The port reads a block's rules past.** The refusal goes. The port stores nothing for
the rules of a block. It is what the port does with the type of a typed column.

- No answer of the port changes: it answers as before step 2.
- A program that writes a domain loads in the port, and its domain does nothing there, with no
  message. A typed column does nothing there either.
- Size: small. The refusal's five lines go, and its test becomes a test that the library loads
  and that a block's rules store no clause.
- A variant keeps the refusal for a program's block and reads only the library's block past.
  Then one text means two things, by the file it stands in. I do not propose it.

**Way 2. The port stores a block's rule, as the Rust loader does.** A rule of a block becomes a
clause of the block's own relation (for `Bool`: `anthill.prelude.Bool.fill#SortDomain`).

- Nothing in the port calls such a clause: it has no typed column and no call of a domain by
  name. Those are the rest of proposal 077, and of 060, in Scala.
- Size: a part of stage S2 written again in Scala (the names of a block's rules, the loader's
  storing). Not sized: I read the port's loader only around its refusal.

**Way 3. `Bool`'s domain stays made in Rust until the port can read a block.** Step 2 is taken
back, and steps 2 and 3 wait for a port of 077 to Scala.

**Recommended: way 1.** A domain acts through typed columns and through a call by name. The
port has neither, so a stored clause (way 2) changes no answer there, and it costs a port of
its own. Way 1 goes against the repository's rule "prefer a loud error over a silent skip" in
one place; the port reads the types of typed columns past in the same way, and that is where a
port of 060 and 077 to Scala would change both.

**Answered (the user, 2026-12-23): "ок, way one."**

### Question 4 (asked 2026-12-23): the names of the four host tests of step 3, and where they are declared

Question 1 is answered with way A: each of `Int64`, `BigInt`, `Float` and `String` has a host
test of its own, and its block calls it. The names and the place were left open.

**What each test must answer** (measured on today's build, `docs/measurements/077-s4/
prim-kinds.txt`): a literal is a value of exactly one primitive type, by how it is written.

| value | `Int64` | `BigInt` | `Float` | `String` |
|---|---|---|---|---|
| `3` | yes | no | no | no |
| `3n` | no | yes | no | no |
| `3.5` | no | no | yes | no |
| `"a"` | no | no | no | yes |
| `true`, or a constructed value | no | no | no | no |

**Way 1. In the reflect library, beside `nonvar` and `ground`.** `stdlib/anthill/reflect/
reflect.anthill` already declares the tests of what a term is (`nonvar`, `ground`,
`can_be_sort`) and the readers of a literal (`term_as_int`, `term_as_string`):

```anthill
-- in namespace anthill.reflect
operation is_int64(x: Term) -> Bool @[host_implemented]     -- `x` is an Int64 literal
operation is_bigint(x: Term) -> Bool @[host_implemented]
operation is_float(x: Term) -> Bool @[host_implemented]
operation is_string(x: Term) -> Bool @[host_implemented]
```

```anthill
sort anthill.prelude.Int64
  import anthill.reflect.{SortDomain, is_int64}
  …                                          -- the sort's text as it is today
  provides SortDomain[T = Int64] where
    rule fill(?x) :- check(?x)       -- gives no value: `check` waits for one, and tests it
    rule check(?x) :- is_int64(?x)
  end
end
```

- The four are in one place, with one host file (`eval/reflect_builtins.rs`), as `nonvar` is.
- The names follow that library's (`can_be_sort`, `term_as_int`).
- The sorts `Int64`, `BigInt`, `Float` and `String` get no new operation of their own.

**Way 2. In each sort.** `operation isInt64(x: Term) -> Bool @[host_implemented]` in `sort
anthill.prelude.Int64`, and the same in the other three (`isBigInt`, `isFloat`, `isString`).

- Each test stands beside the block that calls it.
- Each sort gets an operation whose argument is any value, and not a value of the sort.
- Four binding files are touched, one for each sort (`rustland/anthill-stl/anthill/int64.anthill`
  and the three beside it).

**Recommended: way 1.**

**Answered (the user, 2026-12-23): "Ok, way 1".**

### Question 6 (asked 2026-12-24): the `fill` line of the four blocks

Step 3 is built with the blocks that question 1 approved (section 8). Two things differ from
before stage S4 because of one line of each block. One changed line repairs both.

**Now (word for word, `stdlib/anthill/prelude/int64.anthill`):**

```anthill
  provides SortDomain[T = Int64] where
    rule fill(?x) :- check(?x)
    rule check(?x) :- is_int64(?x)
  end
```

**New:**

```anthill
  provides SortDomain[T = Int64] where
    rule fill(?x) :- is_int64(?x)
    rule check(?x) :- is_int64(?x)
  end
```

`BigInt`, `Float` and `String` alike, with `is_bigint`, `is_float` and `is_string`.

**Why.** The load puts `nonvar(?x)` in front of a `check` that a block writes, so that the
`check` waits for a value. With the line of today `fill` calls `check`, so `fill` runs `nonvar`
and then the test. The test waits for a value by itself: `is_int64(?x)` waits while `?x` has no
value. So `nonvar` adds nothing to this `fill`, and it costs two things.

1. **Time.** A `fill` written by name takes 8.4 µs for one value, where it took 3.7 µs before
   stage S4 (8.4).
2. **A proof at load.** `nonvar` of a parameter is undecided in a proof. So a precondition
   written over `fill` by name is refused at a call that passes a parameter. The whole program
   (`docs/measurements/077-s4/proof-fill.anthill`):

   ```anthill
   namespace s4proof
     import anthill.prelude.{Int64}
     import anthill.reflect.{SortDomain}

     rule fillInt(?x) :- SortDomain[T = Int64].fill(?x)

     operation needs(n: Int64) -> Int64 requires fillInt(n) = n
     operation calls(m: Int64) -> Int64 = needs(m)
   end
   ```

   Before stage S4 it loads. Today it is refused: "expected precondition `fillInt(m)` provable
   at the call site, got unsatisfied precondition".

**Measured** (2026-12-24, the build with step 3; the new line is in a copy of the library,
loaded in place of the embedded one; `prims-time.txt`, run 3):

| | the line of today | the new line |
|---|---|---|
| `fill` by name, one value | 8.3 to 8.8 µs | 3.6 to 3.9 µs |
| `check` by name, and a typed column | | no change |
| `proof-fill.anthill` | refused at load | loads |
| the text of a waiting answer, `fillInt(?x)` | `nonvar(?_), check#SortDomain(?_)` | `is_int64(?_)` |
| the 213 queries of 8.4 | | 195 print the same; 18 differ only in that text |

**What changes besides.** Four lines of the library, and the comment over each. Two texts that
`wi_dapcn_s35d_sort_with_no_constructors_test` holds. One more full test run. When the rewrite
of 060 is built, the same line changes the same way as question 1 said, to `rule fill(?x) :-
true`.

**Way 1: the new line.**

**Way 2: the line of today stays**, until the build of the rewrite changes it. The two
differences stay until then.

**Recommended: way 1.**

**Answered (the user, 2026-12-24): "it can be way1".** The four blocks have the new line. What
was measured on the build with it is in 8.10.

### Question 7 (asked 2026-12-24): a note on the open ticket `WI-20261024-S2HQX`

**What was found.** While step 3 was built, a proof of a contract was seen to accept a false
postcondition (8.5, row 4, and 8.6). It is older than stage S4, and wider than the four types.
These lines are from `docs/measurements/077-s4/contract-not.anthill`, which holds the whole
program and its twelve verdicts:

```anthill
  sort Colour
    entity red
    entity green
  end

  rule isRed(red) :- true
  rule notRed(?c) :- not isRed(?c)

    operation plainNotC(c: Colour) -> Colour
      ensures notRed(result)
      = c
    proof plainNotC.ensures by derivation end
```

The postcondition says that the result is not `red`. The result is `c`, and `c` may be `red`.
The proof is accepted (measured 2026-12-24, the tree with step 3).

**Why it is accepted.** Such a proof keeps the parameter `c` as a constant that stands for every
input. The head `isRed(red)` does not match the constant, so `isRed(c)` fails, and `not` of a
failed goal holds.

**The ticket.** `WI-20261024-S2HQX` is open: "SLD: preserve UNKNOWN for unproved universal goals
and through negation-as-failure" (your decision of 2026-10-24). Its first test is this case for
a `forall`. It says of itself that the hazard "has not yet been measured on every current
path". This is a measurement on one more path, the proof of a contract.

**The note, word for word:**

> Measured 2026-12-24, during stage S4 of WI-20261127-V69PS (proposal 077), on the tree with its
> step 3: `proof <operation>.ensures by derivation` accepts a false postcondition `not …` over a
> parameter. The program and its twelve verdicts are in
> `docs/measurements/077-s4/contract-not.anthill`. With `rule isRed(red) :- true` and `rule
> notRed(?c) :- not isRed(?c)`, the postcondition `ensures notRed(result)` of `operation
> plainNotC(c: Colour) -> Colour = c` is accepted, and the input `red` refutes it. The same
> holds over `SortDomain[T = Bool].check`, over `SortDomain[T = Colour].check`, and over a typed
> column of `Bool` and of `Colour`. The postconditions without `not` (`ensures isRed(result)`)
> are "not derivable". It is this ticket's test 1 on the path of a contract proof, whose
> parameter is an opaque constant. Stage S4 repaired it for the four tests `is_int64`,
> `is_bigint`, `is_float` and `is_string` alone, which are builtins of the search
> (`resolve::SearchStream::reconsider_verdict_over_skolem`);
> `wi_v69ps_s4_primitive_domains_test::a_contract_proof_does_not_decide_the_test_of_a_parameter`
> holds that. `anthill prove` does not run a contract proof: the verdicts were printed by a
> temporary test that called `kb::proof_verify::verify_proofs`.

**Way 1: the note is added to the ticket.** Nothing else of the ticket changes.

**Way 2: no note.** The finding stays in this file (8.6) and in `contract-not.anthill`.

**Recommended: way 1.** The ticket asks for the paths where the hazard is measured, and this
one has a program.

**Answered (the user, 2026-12-24): "yes, add the note".** The note is on the ticket, word for
word, as feedback of 2026-12-24.

### Question 2 (asked 2026-12-24): is the table of domains deleted now, or after the build of the rewrite?

**What the table is.** For each sort the Rust code keeps three things beside the sort's
provisions: the relations that answer its `fill` and its `check`, the layout of its provider, and
the kind of its domain. No program sees the table.

**What is decided already.** The row S4 of the table in 077 §8 says, word for word: "delete the
table (§6); primitives in stdlib source; hand-written domains as provisions, parameterised
included". The second part is steps 2 and 3, which are built. The third part is built since
stage S2 (2.1). The first part is steps 5 and 6 of this plan. The order agreed on 2026-12-21 is:
this ticket first, with its stage S4, and then the build of the rewrite of 060
(`WI-20261221-KRBX3`).

**Why it is asked.** The build of the rewrite changes code that reads the table. If it removed
most of those readers, the table would be deleted with less work after it. Step 4 counted that.

**What step 4 counted** (section 9).

- 24 lines read the table. The build of the rewrite removes 4 of them. The other 20 are moved
  whichever is built first.
- The build of the rewrite gives every type a third rule, `narrow`, beside `fill` and `check`
  (its stage S3.1). With the table there, `narrow` is one more relation in each entry of the
  table. With the table gone, it is a third rule member of `SortDomain`, kept where the rule
  members of every spec are kept.
- The `fill` clauses that the load makes from a sort's constructors hand, for most fields, the
  field's type and no provider: 179 of 194 field goals in the standard library. The search then
  builds the provider from the type while the program runs. The build of the rewrite does not
  remove that. Step 5 of this plan does.

**Way 1: now, as the row S4 says.** Steps 5 and 6 are built, and then the build of the rewrite
starts.

- Step 5: `fill` and `check` are kept where the rule members of every spec are kept, and the
  clauses that the load makes are made as a block's clauses are written. 5 of the 24 lines move.
- Step 6: the layout of a provider is read from its provision, and the table is deleted. 19 of
  the 24 lines move.
- No answer of a program moves.
- One thing is measured before the rest of step 5 is built: the time of a load. Today the load
  makes these clauses ready to run. Made as a block's clauses are written, they pass the typer
  first, 280 of them in the standard library. If the load is slower, the plan is revised with
  you before anything else is built.
- The build of the rewrite later deletes 4 of the lines that these steps moved.

**Way 2: after the build of the rewrite.** The table stays, and the build of the rewrite starts
now, with its stage S1, a measurement.

- `narrow` is added to the table.
- Steps 5 and 6 are built after stage S4 of that build, over 20 lines and one more relation.
- The provider built from a type while the program runs stays until then.
- The ticket `WI-20261127-V69PS` stays open until then. The ticket of the rewrite says that it
  waits on this one ("Its stage S4 makes a provision the one place that a domain comes from, and
  `narrow` is derived there"), so both tickets get a note, which you approve first.

**Way 3: step 5 now, step 6 after the build of the rewrite.** `fill` and `check` are rule members
as every spec's are, so `narrow` is a third rule member, and the made clauses hand a provider.
The layout and the kind stay in the table, which holds no relation any more, until after stage S4
of the build of the rewrite.

**Recommended: way 1.** The count gives no reason to wait: 20 of the 24 lines are moved in
either order. With the table deleted first, the build of the rewrite has one place for `fill`,
`check` and `narrow`. And when that build starts, the clauses that the load makes hand a
provider, as a written block's do: the two other places of 9.3 are then the only ones where a
provider is built from a type while the program runs.

**Answered (the user, 2026-12-24): "ok".** Read as way 1, the way recommended: the question named
three ways, and the answer names none. Its first part is a measurement that changes no code
(section 10), so nothing is built on this reading before the user has seen it written here.
The measurement found the load slower by about 1%, and found two more things. So the plan of
step 5 is revised with the user first, as way 1 says: question 8.

### Question 8 (asked 2026-12-24): step 5 stays as the plan has it; is about 1% of load time accepted?

**What step 5 does.** A sort may write its `SortDomain`, or write none. For a sort that writes
none, the compiler adds the `provides SortDomain[…] where … end` part that a program could
write. From there it treats the sort as one that wrote the part itself. 077 §1 says it so: "A
sort's domain is then an ordinary provision. What the loader derives is exactly what an author
could write". Step 5 of this plan says the same in other words: "The clauses that the load makes
from a sort's constructors are made as a block's clauses are written, and are then treated by
the code that treats a written block."

**The example** (`docs/measurements/077-s4/step5-fill-reading.anthill`; measured 2026-12-24 on
the build of today). `WPair` writes its `SortDomain`, and `MPair` writes none.

```anthill
namespace s5r
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort WPair[E]
    entity wpair(first: E, second: Colour)
    provides SortDomain[WPair[E]] :- SortDomain[E] where
      rule fill(wpair(?x, ?y)) :- SortDomain[E].fill(?x), SortDomain[Colour].fill(?y)
    end
  end

  sort MPair[E]
    entity mpair(first: E, second: Colour)
  end

  rule anyW(?p: WPair[Bool]) :- true
  rule anyM(?p: MPair[Bool]) :- true
end
```

How the `fill` rule of `WPair` reads:

- `wpair(?x, ?y)` is a pattern: the constructor `wpair` with a variable for each of its two
  fields, in the order in which the constructor declares them. `?x` is the value of the field
  `first`, and `?y` is the value of the field `second`. The pattern is written as `some(?x)` is
  in the example of CLAUDE.md.
- `?x` is a value, and not a type. Its type is `E`, the type that the declaration gives the
  field `first`. At `E = Bool` it is `true` or `false`, as the answers below show.
- `SortDomain[E].fill(?x)` fills the variable `?x`: it gives `?x` each value of the type `E`, one
  answer per value. No type is filled. The bracket says whose values, and the parentheses say
  which variable gets them.

| Goal | Answer of today's build |
|---|---|
| `anyW(?p)` | four answers: `wpair(first: true, second: red)`, `wpair(first: true, second: green)`, `wpair(first: false, second: red)`, `wpair(first: false, second: green)` |
| `anyW(wpair(true, red))` | `true` |
| `anyW(wpair(7, red))` | refused: "type mismatch in wpair.first (entity-field): expected Bool, got Int64" |
| `anyM(?p)` | four answers: `mpair(first: true, second: red)`, `mpair(first: true, second: green)`, `mpair(first: false, second: red)`, `mpair(first: false, second: green)` |
| `anyM(mpair(true, red))` | `true` |

With step 5 the compiler adds to `MPair` the part that `WPair` writes:

```anthill
    provides SortDomain[MPair[E]] :- SortDomain[E] where
      rule fill(mpair(?x, ?y)) :- SortDomain[E].fill(?x), SortDomain[Colour].fill(?y)
    end
```

It adds one `fill` rule for each constructor, and in it one `fill` goal for each field, at the
type of the field. Step 5 moves no answer of the table.

**No syntax is added** (the user, 2026-12-24: "why we add pattern syntax ?"). Where the syntax
of the example is described:

- The `fill` rule. `docs/kernel-language.md` §5.3: "ONE CLAUSE PER CONSTRUCTOR, the constructor
  in the clause's head and each field's own domain filled in its body", with the example
  `rule fill(cons(head: ?h, tail: ?t)) :- fill(?t), SortDomain[T].fill(?h)`.
- The pattern in a rule head. It is written by the grammar of a term, §5.3:
  `Heads ::= Goal (',' Goal)*` and `Goal ::= Cut | LetBinding | Term`. An argument is, §11:
  `FnArg ::= Term | Identifier ':' Term | VariableTerm ':' Type | LambdaExpr`. `?x` is the first
  form. The second form writes a field by its name, `first: ?x`.
- What the goal does. Proposal 060, "The rule": "the translation adds the goal
  `SortDomain[B].fill(?b)` at the end of that body", and its table: "`SortDomain[B].fill(?b)`,
  and `?b` has no value | it gives `?b` the first value of `B`. Each time one more answer is
  read, it gives `?b` the next value."
- A rule in the `where` part of a provision. §8.7: "The block — `provides X :- goals
  where … end`, or `where { … }` — holds operations and rules."

**The spellings clash** (the user, 2026-12-24: "The question - we have slashed syntax", read as
"clashed", and then: "I think that fact, that syntax for type and for pattern is the same,  is a
problem"). The clash is in the language of today, and step 5 adds nothing to it. A name before
a colon, and a name with no `?`, read differently in different places:

| Where | What is written | How it reads |
|---|---|---|
| the declaration of a constructor | `entity wpair(first: E, second: Colour)` | the field `first` has the TYPE `E` |
| the head of the rule that a clause defines (§5.3, "The parameter form") | `rule adult(name: String, age: Int64) :- …` | the VARIABLE `name` has the TYPE `String` |
| the arguments of a constructor, in a head or in a goal | `fpair(first: ?x, second: ?y)`, `fact palette(c: red())` | the field `first` has the VALUE `?x`; the field `c` has the VALUE `red()` |
| a constructor's name after the colon, in the head of the rule that a clause defines (§5.3) | `rule p(c: Colour.red)` | the VARIABLE `c` has the TYPE of the constructor `red` |
| a name with no `?` in a rule head or in a goal | `npair(first, second)` | two names, and no variable |
| a name with no `?` in a pattern of `match`, `let` or `lambda` (§4.8; proposal 018) | `case some(x) -> f(x)` | the VARIABLE `x` |

§5.3 says how a typed variable and a field's value are told apart: "The reclassification is
decided by the head's RESOLVED CATEGORY, never by case: an ENTITY-CONSTRUCTOR head keeps its named
arguments untouched", and "`rule p(c: Colour.red)` is `rule p(?c: Colour.red)` … a call builds a
value, so `c: red()` is a datum". So `c: red()` and `c: Colour.red` read differently, and which
reading a head gets depends on what its name resolves to, which the text of the head does not
show. Of a name with no `?` that resolves to nothing, §5.3 says: "a **symbolic constant**, not an
implicit variable and not an error".

Removing the clash is a change of the language. It is not designed here, and step 5 does not
depend on it: the rules that the compiler adds are written with no colon.

Measured on the same file:

- `FPair` writes the rule with the field names, `rule fill(fpair(first: ?x, second: ?y)) :- …`.
  It is the same rule as `WPair`'s: `anyF(?p)` gives the same four answers.
- `NPair` writes `rule fill(npair(first, second)) :- SortDomain[E].fill(first),
  SortDomain[Colour].fill(second)`. The file loads with no error and no warning, and `anyN(?p)`
  and `anyN(npair(true, red))` have no solutions. A head that is typechecked at the type of its
  provision would refuse it. That the head of a written `fill` is not typechecked is the open
  point of 2026-12-18. It is not asked here.

So the examples of this question, and the rules that the compiler adds in step 5, are written
with no colon: `wpair(?x, ?y)`.

**How a sort's `check` is made.** `SortDomain` has two rules. `fill(?x)` gives `?x` the values
of the type. `check(?x)` tests a value that `?x` already has. A sort has one `check`. Where a
sort writes its `fill` rules and no `check`, the compiler adds the `check` rules from them, as
077 §9 shows for `List`:

```anthill
List provides SortDomain[T = List[T = T]] :- SortDomain[T = T] where
  rule fill(nil) :- true
  rule fill(cons(head: ?h, tail: ?t)) :- fill(?t), SortDomain[T = T].fill(?h)

  rule check(?x) :- nonvar(?x), checkCase(?x)
  rule checkCase(nil) :- true
  rule checkCase(cons(head: ?h, tail: ?t)) :- check(?t), SortDomain[T = T].check(?h)
end
```

Each `fill` rule gives one `checkCase` rule with the same head, and each `fill` goal of its body
is written `check`. A `check` rule does not run `fill`.

Today the compiler has a second way of making `check`, for a sort that writes no `SortDomain`:
it makes the `check` rules beside the `fill` rules, from the constructors. The user, 2026-12-24:
"We need to remove one." With step 5 the second way goes. The compiler adds the `fill` rules as
a program could write them, and the `check` rules come from them as above.

Where the first way comes from. 077 §9 has the sentence "A written domain's `check` is derived
from its `fill`". The sentence is the proposal's, and not the user's (the user, 2026-12-24: "I
have no write thos"). It records two things. On 2026-12-10 the question "At a hand-written
domain, which `check`?" had two buttons, "Derived from its fill" and "From the constructors",
and the user's answer was the first. On 2026-12-20 the user wrote: "But actually,  we need
ability to write SortDomain. So,  maybe back previous decision,  and think,  that if we have
SortDomain then check is also derived from SortDomain ?" (decision 23, `060-rewrite.md` §2.1).

**What was measured for step 5** (section 10).

1. **The load is about 1% slower.** The typer takes 3 to 6 ms more of its 110 ms, for a program
   with as many sorts that write no `SortDomain` as the standard library has (10.1). Way 1 of
   question 2 says: "If the load is slower, the plan is revised with you before anything else is
   built." That is what is asked here.
2. **A wrong answer of today's build is repaired by step 5** (10.3). No ticket is asked for it.
3. **The language needs one rule more** (10.4). For `sort MOuter[E]` with the field
   `inner: MPair[E]`, the part that the compiler adds has the goal
   `SortDomain[MPair[E]].fill(?i)`. Written by a program, that goal is refused at load today.
   Its rule and its text for `docs/kernel-language.md` are shown to the user first, as question
   9, before anything is built.

**A second way, withdrawn 2026-12-24.** It was asked beside this one: the compiler goes on
building the rules of a sort that writes no `SortDomain` with code of its own, apart from the
typer, as it does today. It needed no rule of the language and added no time. It kept two ways
of making `check`, and its text was written in the terms of the build and not of the language:
it showed rules as the build stores them, with a kernel goal that no program writes and that
the new 060 does not have. The user's messages of that day speak against it. Nothing of it is
built. What today's build stores for a rule is in section 10.2, as a measurement.

**Asked:** is about 1% of load time accepted, so that step 5 goes on as the plan has it?

**Where it stands (2026-12-24).** The question asked next was: "Shall I write the clash up now as
a design note with the ways to remove it, or keep the note that is in Question 8 and go on with
step 5?" The second was recommended. The user's answer: "Ok". It is read as the second: the note
on the clash stays in this question, and step 5 goes on. The 1% was asked five times and has no
answer of its own. Step 5 goes on with it as a known cost, and its figure is measured again on
the built step and reported. The user then asked: "So, what is a problem in step 5?" Question 9
is the answer.

### Question 9 (asked 2026-12-24): a `fill` goal at a type that has a type parameter inside

**The problem of step 5.** Step 5 makes the compiler add, to a sort that writes no `SortDomain`,
the part that a program could write (077 §1: "What the loader derives is exactly what an author
could write"). For one kind of field a program cannot write that part today: a field whose type
has a type parameter inside, such as `inner: MPair[E]`.

The program (`docs/measurements/077-s4/step5-problem-made.anthill`; measured 2026-12-24 on the build of
today). `MOuter` writes no `SortDomain`:

```anthill
namespace s5q
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort MPair[E]
    entity mpair(first: E, second: Colour)
  end

  sort MOuter[E]
    entity mouter(inner: MPair[E])
  end

  rule anyMO(?p: MOuter[Bool]) :- true
end
```

It loads, and `anyMO(?p)` gives four answers: `mouter(inner: mpair(first: true, second: red))`,
`mouter(inner: mpair(first: true, second: green))`,
`mouter(inner: mpair(first: false, second: red))`,
`mouter(inner: mpair(first: false, second: green))`.

In step 5 the compiler adds this part to `MOuter`:

```anthill
    provides SortDomain[MOuter[E]] :- SortDomain[E] where
      rule fill(mouter(?i)) :- SortDomain[MPair[E]].fill(?i)
    end
```

When the program writes this part itself, today's build refuses the file at load
(`docs/measurements/077-s4/step5-problem-written.anthill`, the same file with the part written in a sort `WOuter`; measured). The
goal `SortDomain[MPair[E]].fill(?i)` is refused: "a sort's type bracket on
`anthill.reflect.SortDomain.fill` in a rule body is not read".

What a program may write today, measured (`docs/measurements/077-s4/step5-nested-goal-refused.txt`):

| The goal, in a rule of `sort MOuter[E]` under the condition `SortDomain[E]` | Today |
|---|---|
| `SortDomain[E].fill(?x)`: the type is the parameter | loads |
| `SortDomain[Colour].fill(?y)`, `SortDomain[List[Colour]].fill(?m)`: the type has no parameter | loads |
| `SortDomain[MPair[E]].fill(?i)`: the type has the parameter inside | refused at load |

The same holds of a `check` goal.

**Why today's build refuses it** (the user, 2026-12-24: "What not loaded: SortDomain[Mpair[E]].
?!!"). It is a gap of the build, and no decision says that the goal is refused. Read from the
code: the compiler reads a written `fill` or `check` goal in two cases, a type that has no type
variable, and the parameter itself. For a type that has the parameter inside it has no case, so
the goal gets the refusal of a bracket that nothing reads (`kb/typing/block_members.rs`,
`concrete_member_goal`: "A rule-member goal whose bracket names no variable";
`kb/typing/rule_goal_routes.rs`, the refusal). The `SortDomain` of `MPair[E]` itself is there:
a typed variable of a rule head of that type gets its values (below).

**Where the restriction comes from** (the user, 2026-12-24: "Fromwhere thisabsurd restriction is
coming ?" and "Where said, that wde can't write SortDomains for types with parameters inside?").
No proposal says it, and 077 §1 says the opposite. It is said in three places, each written by
Claude while ticket WI-20261127-V69PS was built in stages:

1. The compiler. Until 2026-12-03 no written goal `SortDomain[…].fill(?x)` loaded. Stage S3.1
   (commit `26d9adef8`, 2026-12-03) built the goal at a type with no variable, and stage S2b built
   it at the parameter itself in a `SortDomain` block. No stage built it at a type that has the
   parameter inside. What no stage built is refused by the older general refusal of a bracket that
   nothing reads (commit `177ca1ff0`, 2026-11-04).
2. `docs/design/077-s3b-check-member.md`, question 3 of 2026-12-10, "A type with a variable, or
   held in a variable". Its two programs were `domain([1, 2], List[T = ?t])`, a type with a
   variable `?t` that is no type parameter, and `domain(?v, ?t)`, a type that a variable holds when
   the program runs. Its option (A), in Claude's words: "Refused, with no repair to name: the type
   is written in the bracket, with no variable, or as the sort's parameter." The user's answer was
   the button "Refused, no repair". The question showed no type that has a type parameter of the
   sort inside, so that case was not put to the user, and the option's words left it out.
3. `docs/kernel-language.md` §5.4: "A spec's rule member is the exception (proposal 077), at a
   type with no variable." Written by Claude on 2026-12-10 (commit `e3ba66c8f`), as the correction
   of a stale sentence. It says what the build did, as if it were the rule of the language.

What the answer of 2026-12-10 does decide stays: a type with a variable that is no type parameter
(`List[T = ?t]`), and a type that a variable holds, are not known when the program is loaded, and
a goal at one is refused. `MPair[E]` is another case: `E` is a type parameter of the sort, and the
clause has `SortDomain[E]`.

A second restriction of the same kind, in `docs/design/077-s2-rule-members.md` (stage S2b, also
Claude's): the condition of a `SortDomain` block "must be `SortDomain` at one of the carrier's
parameters", so `:- SortDomain[MPair[E]]` is refused as a condition. Step 5 does not need it
changed. It is planned to go with step 6, where the code that reads the conditions of a
`SortDomain` block apart from other provisions is deleted; checked there. *(Checked, 12.3: it
cannot go with step 6. It goes with stage S4 of the build of the rewrite.)*

**Why `SortDomain` is restricted at all** (the user, 2026-12-24: "I can't understand -- WHY WE AT
ALL RESTRICT SORTDOMAIN ?!!!"). No rule of the language asks for it. Both approved texts say the
opposite. 077 §1: "A sort's domain is then an ordinary provision. What the loader derives is
exactly what an author could write". 060, "The rule", item 2: "For each variable `?b` that a
clause writes in its body and not in its rule head, and that has a type `B`, the translation adds
the goal `SortDomain[B].fill(?b)` at the end of that body": `B` is any type there. The rule as it
should be: `SortDomain[X]` is written as any other spec is, for any type `X`, and the compiler
finds its provider when the program is loaded. If it finds none, the load refuses the goal and
names what is missing. One limit stays, from the decision that nothing works with types when the
program runs. It is worded under "A known variable and an unknown one", below; the wording first
given here, "the type is known when the program is loaded", was wrong. Not checked yet: the other refusals that today's build
gives a written `SortDomain`. Each is checked the same way, a decision of the user stands behind
it or it goes, and the list is shown to the user.

**A known variable and an unknown one** (the user, 2026-12-24: "but question was for the type of
unknown variable.  Maybe the difference is - what was the meaing of the unknowm variable.   If
SortDomain[MPair[E]] :-  SortDomain[E],   then E is known variable or unknown ?"). In that
provision `E` is a known variable. "Unknown variable" had two meanings, and the question of
2026-12-10 had the other one.

The user's next message, the same day: "I have thinked known,  because we can request
SortDomain[E],   but maybe you think about it as ubknown (but have access to SortDomain of it).
If last is true,  than my answer was besed onthe wrong understanding of 'unknown'." Answered: the
two readings are one. `E` is known, because the clause can request `SortDomain[E]`. The answer of
2026-12-10 was about `?t`, for which no `SortDomain` can be requested, and it was not based on a
wrong understanding. What was wrong is Claude's: the words of the option of that question, and
the build, allow the parameter itself and leave out a type that has the parameter inside.

The terms, in the user's sense:

- A type variable is KNOWN in a clause when the clause can request its `SortDomain`: by a
  condition of the provision that the clause is written in, or by a requirement that the rule
  writes. Which type the variable is, the clause does not know and does not need to know.
- A type variable is UNKNOWN in a clause when the clause cannot request its `SortDomain`.

*(2026-12-26: by 060 §7 a typed column of the rule head at a type parameter is a requirement
too, so a type parameter is known in every rule that has one. See 16.3, part (b).)*

Measured on today's build (`docs/measurements/077-s4/step5-known-and-unknown-variable.anthill`):

| The variable | Can the clause request its `SortDomain`? | Today |
|---|---|---|
| `E` in `provides SortDomain[WithCond[E]] :- SortDomain[E] where rule fill(withcond(?x)) :- SortDomain[E].fill(?x) end` | yes, by the condition: known | loads. At `WithCond[Bool]` it gives `true` and `false`, and at `WithCond[Colour]` it gives `red` and `green` |
| `E` in the same block with the condition left out | no: unknown | refused at load |
| `?t` in `rule sameElems(?a, ?b) :- SortDomain[List[?t]].check(?a), SortDomain[List[?t]].check(?b)` | no: unknown | refused at load |
| `E` inside a type: `SortDomain[MPair[E]].fill(?i)` under the condition `:- SortDomain[E]` | yes: known | refused at load. This is the hole that step 5 closes |

The question of 2026-12-10 had the third case, a variable of a rule body that no condition names.
Its answer stands.

So the rule that step 5 needs, in these words: a `SortDomain` goal may be written at any type
whose type variables are all known in its clause. Under `:- SortDomain[E]`, the goal
`SortDomain[MPair[E]].fill(?i)` is such a goal.

**What the spec says now** (`docs/kernel-language.md` §5.4, word for word): "A spec's rule member
is the exception (proposal 077), at a type with no variable. Its bracket names the provider whose
clauses answer. `SortDomain[T = Colour].fill(?x)` answers `Colour`'s values, and
`SortDomain[T = Colour].check(?x)` checks one (§5.3)." And of the parameter, §5.3: "In a
provision's `where` block, the parameter's `check` reads the provision's condition (§8.7)."

**The rule that step 5 needs.** A `fill` goal and a `check` goal may be written at a type that
has a type parameter inside. The clause must have the `SortDomain` of that parameter: as a
condition of its provision, or as a requirement that the rule writes. If the clause does not
have it, the goal is refused at load. Nothing about it is found while the program runs: the
`SortDomain` of `MPair[E]` is built from the `SortDomain` of `E` by the provision of `MPair`, as
it is for a typed variable of a rule head of the type `MPair[E]` today. Measured 2026-12-24
(`docs/measurements/077-s4/step5-typed-head-over-parameter.anthill`): in `sort W6[E]`,
`rule innerOf(?i: MPair[E]) :- true` loads, and `W6[Bool].innerOf(?i)` gives the four pairs. So
today a program gets these values through a typed variable of a rule head, and not through the
written goal. Under the rewrite of 060 the clause of a rule gets no `fill` goal for a variable of
its own head, so the written goal is how the `fill` rule of `MOuter` gets them.

**Why.** 077 §1 says that a sort's domain is an ordinary provision, and that what the compiler
adds is what a program could write. With the rule the two are the same for every field. Without
it the compiler would write a goal that no program may write.

**The text for `docs/kernel-language.md`** is written with the other text of the stage (stage
S5), and is shown before it is applied. Proposed, in place of the first sentence quoted above:
"A spec's rule member is the exception (proposal 077). Its bracket names a type, and the provider
of that type answers. If the type has a type parameter of the clause inside, the clause must have
that parameter's provider: a condition of its provision (§8.7), or a requirement that the rule
writes. Then `SortDomain[T = MPair[E = E]].fill(?i)` gives `?i` the values of `MPair[E = E]`.
Without that provider the goal is refused at load."

**Asked:** may a program write a `fill` goal and a `check` goal at a type that has a type
parameter inside, as the rule above says, so that step 5 is built on it?

**Answered (2026-12-24).** The question as last asked, after "A known variable and an unknown
one": "Do we agree on this rule, so that I build step 5 with it?", the rule being "A `SortDomain`
goal may be written at any type whose type variables are all known." The user's answer, typed:
"yes". Step 5 is built with it.

### Question 10 (asked 2026-12-25): does a `fill` that a program writes give its values in the order of size?

**Where it comes from.** Question 8 says what the compiler does for a sort that writes no
`SortDomain`. It adds the `provides SortDomain[…] where … end` part, and "from there it treats
the sort as one that wrote the part itself". Step 5 built that for the load (section 11). The
search does not follow it yet. When the compiler wrote the `fill` rules, the search gives the
values in the order of their size. When a program wrote the same rules, the search takes the
rules in the order in which they are written.

**What the spec says.** kernel-language §5.3: "a `fill` not asked inside another's round
generates in ROUNDS, the k-th yielding every member built of k constructors with fields … so
each member comes out once, in the round of its size". The sentence is about any `fill`. It does
not say who wrote the rules.

**The program** (`docs/measurements/077-s4/step5-built/question-10.anthill`, the whole file):

```anthill
namespace q10
  import anthill.reflect.{SortDomain}

  sort MTree
    entity mleaf
    entity mnode(left: MTree, right: MTree)
  end

  sort WTree
    entity wleaf
    entity wnode(left: WTree, right: WTree)
    provides SortDomain[WTree] where
      rule fill(wleaf) :- true
      rule fill(wnode(?x, ?y)) :- SortDomain[WTree].fill(?x), SortDomain[WTree].fill(?y)
    end
  end

  rule anyMTree(?t: MTree) :- true
  rule anyWTree(?t: WTree) :- true
end
```

`MTree` writes no `SortDomain`. The compiler adds for it the part that `WTree` writes, with
`MTree` in the place of `WTree`. So the two sorts have the same `fill` rules.

**The answers.** Measured on the build with step 5 (`question-10.txt`). The build before the
step answers the same.

| answer | `anyMTree(?t)` | `anyWTree(?t)` |
|---|---|---|
| 1 | `mleaf` | `wleaf` |
| 2 | `mnode(mleaf, mleaf)` | `wnode(wleaf, wleaf)` |
| 3 | `mnode(mleaf, mnode(mleaf, mleaf))` | `wnode(wleaf, wnode(wleaf, wleaf))` |
| 4 | `mnode(mnode(mleaf, mleaf), mleaf)` | `wnode(wleaf, wnode(wleaf, wnode(wleaf, wleaf)))` |
| 100 | a tree of 6 nodes | a tree of 99 nodes; the left branch of every node is a leaf |
| 400 | a tree of 7 nodes | a tree of 103 nodes |

`wnode(wnode(wleaf, wleaf), wleaf)` is a value of `WTree`: the query
`anyWTree(wnode(wnode(wleaf, wleaf), wleaf))` is true. It is not among the first 400 answers of
`anyWTree(?t)`. After about 100 answers the search reaches its limit of depth, and says that
the answers it did not reach are not decided.

A sort that does not hold itself gives the same values in the same order either way (`MMix` and
`WMix` in `order-of-values.anthill`).

**The ways.**

- **Way 1. One order.** Every `fill` gives its values in the order of size, whoever wrote its
  rules. `anyWTree(?t)` then answers as `anyMTree(?t)` does. This changes the order of the
  answers of a program that writes the `fill` of a sort that holds itself. It changes no answer
  of a sort that writes no `SortDomain`.
- **Way 2. As it is.** The values come in the order of size for the rules that the compiler
  wrote, and in the order of the rules for the rules that a program wrote. Then the sentence of
  question 8 does not hold when the program runs, and the sentence of the spec is true of the
  compiler's rules only.

**Recommended: way 1, built in step 6.** It is what the two texts say. And step 6 removes the
table that tells the search today which rules the compiler wrote; with way 2 that mark has to
be kept in another place.

**Answered 2026-12-25: way 1.** The user: "Yes, id we can build this. I remember 076 propose an
annotarion for order".

**The question was decided before it was asked.** Proposal 076, Stage D ("a fair region"), has
it, in its open questions 11 and 12, both decided with the user on 2026-11-28. Proposal 077
points there from its own open question 2. I asked without reading them. What they decide:

1. **The annotation.** `SortDomain` declares its rule as `@[fair] rule fill(?x)`. It is written
   once, in the library. The `fill` of every sort has it, whoever wrote the rules: "A provision's
   `fill` is fair because the member it implements is; a provider does not write the attribute
   and cannot remove it." `check` is not declared so: it gives no values.
2. **What counts for the size.** "A clause of a fair relation spends one unit when its head
   binds an unbound variable of the goal to a constructor of a sort that has at least one field."
   A constructor with no field, a tuple, a value of a primitive type and a part that has a value
   already count nothing. "A derived fill and a written one are treated alike."
3. **A rule whose head is a variable.** "A written fill that binds its value in its BODY (`rule
   fill(?x) :- ?x <=> box(v: ?v), …`) spends nothing and is not generated fairly. That is the
   author's to write otherwise …; it is documented, not detected."
4. **When.** Stage D of 076 is built after its stages B and C (076, open question 10, decided
   the same day). Stage A is built; B and C are not approved yet. Until Stage D the values come
   by size through today's mechanism.

So this text of the question is withdrawn:

- **Before:** "Way 1 leaves one thing to design: how the size is counted for a rule that a
  program writes with a head that is not a constructor pattern (`rule fill(?x) :- other(?x)`).
  It is shown with the plan of step 6, before step 6 is built."
- **Now:** nothing is left to design. Point 3 above is the rule.
- **Why:** it was decided on 2026-11-28.

**What step 6 builds of it** (read from the code, not built yet). The search has one test of
"does this clause count for the size". Today the test holds for a clause that the compiler made,
whose head is a constructor with fields. Step 6 makes it point 2: a clause of any sort's `fill`
whose head is a constructor with fields. The annotation of point 1 and the new mechanism stay
with Stage D of 076, as point 4 says.

**What it costs** (the user, 2026-12-25: "How geneeation seq I ence based on size xan be ceeated,
withoit slowdown?"). Today's mechanism is not without a slowdown. For each size it runs the
`fill` from the start and keeps the values of exactly that size, so it builds every smaller
value again and drops it. Proposal 076 measured it on 2026-11-27 for `Nat`: 10 answers take 305
steps where the same relation written depth-first takes 58, and 40 answers take 4 220 where
depth-first takes 238. For a sort like a tree, where each size has many more values than the
size before, 076 reasons that the cost is a constant factor (not measured). Stage D of 076 is
the way without the slowdown: a branch that needs one more constructor than the current size
allows is set aside with its state, and continued when the values of the current size are all
given. Every step then runs once, and the price is the memory for the branches set aside.

So with way 1 in step 6 a program's `fill` of a sort that holds itself pays what the compiler's
`fill` pays today. Where such a sort has one value of each size (a program's own `Nat`), the
order of its values does not change and only the cost does, until Stage D is built.

### Question 11 (asked 2026-12-25): which tickets are filed for the cost of a `fill` by size?

**What you said** (2026-12-25, after step 6 was reported): "question 10 -- size-based fi;ll is
inefficient.  We should file ticket to fix it (depends from continueation)", and then "or
width-based explore search".

**What is measured.** The cost is in steps of the search.

```anthill
sort Nat
  entity zero
  entity succ(n: Nat)
end

rule nats(?x: Nat) :- true
```

| answers of `nats(?x)` | steps, by size (today) | steps, the same relation written depth-first |
|---|---|---|
| 5 | 90 | 28 |
| 10 | 305 | 58 |
| 20 | 1 110 | 118 |
| 40 | 4 220 | 238 |

(Proposal 076, Stage D, measured 2026-11-27.) For a tree with two branches, step 6 measured the
first 40 trees at 836 steps, where the order of the rules took 282 (13.3). Since step 6 a `fill`
that a program writes costs the same as one that the compiler makes.

**Why it costs.** The search runs a `fill` in rounds, one size of value after another. Each round
starts the `fill` again from its beginning. To give `succ(succ(zero))` it builds `zero` and
`succ(zero)` again, and drops them. Where a type has one value of each size, that is the square
of the number of answers.

**The fix is written already: proposal 076, Stage D**, "a fair region: a branch deferred to the
next level". When a rule needs one more unit of size than the level has, the search puts that
branch aside, with everything that the branch still has to do, and goes on with it when the next
level starts. Nothing is built twice. 076: "So `Nat` is linear where rounds are quadratic", and
"The order is the rounds' order". The branch that is put aside and taken up again is your
continuation. The search that goes one level after another is your search by width.

**What stands before it.** 076, open question 10: "DECIDED (user, 2026-11-28): after Stage A, and
after Stages B and C." Its reasons: Stage B keeps a goal that waits inside the level, and Stage C
gives a cut the place that Stage D's rule for a cut reads.

| stage of 076 | what it is | ticket |
|---|---|---|
| A | the continuation is linked, not copied | `WI-20261127-AGR9S`, delivered 2026-11-28 |
| B | a goal waits in the body it was written in | none |
| C | choice points by height | none. `WI-20261122-P6G1P` and `WI-20261122-VT9S7` wait for it |
| D | a branch deferred to the next level: this fix | none |

076 says of its tickets: "Stages B, C and D are filed as their predecessors are delivered". By
that sentence the ticket of Stage B is due since 2026-11-28, and the ticket of Stage D would
come last. You ask for it now.

**The ways.**

| way | what is filed | what the list of tickets then shows |
|---|---|---|
| 1 | three tickets: Stage B, Stage C and Stage D. C waits for B, D waits for C. `P6G1P` and `VT9S7` wait for C, as 076 says they do once C has a ticket | Stage D is there, and is shown as waiting. One new ticket can be started, Stage B. 259 tickets are open today |
| 2 | one ticket, Stage D. Its text says that it is built after Stages B and C, which have no tickets | Stage D is there, and is shown as a ticket that can be started, which it is not |

Not a way: to build Stage D before B and C. That is the decision of 2026-11-28, and nothing
measured since speaks against its reasons.

**The three tickets of way 1, as they would be filed.** Each takes its text from its stage in
076 §6. 076's status says that Stages B, C and D are "not approved yet", so each ticket starts
with your approval of its stage.

| ticket | waits for | done when (076's own measures) |
|---|---|---|
| 076 Stage B: a goal that waits stays in the body it was written in | nothing: Stage A is delivered, and stage S3b of 077 is built | a goal that waits under a hypothesis is handed to the caller of its body, and is still proved under that hypothesis; the control gives it the caller's hypotheses, and fails |
| 076 Stage C: choice points by height | Stage B | a recursion whose last goal is the recursive call runs in a bounded number of live scopes and choice points |
| 076 Stage D: a branch deferred to the next level (the cost of a `fill` by size) | Stage C | the table of `nats(?x)` above is linear, and its control, with the branch dropped where it is put aside, is quadratic again; every answer and its order stay as they are |

**My recommendation: way 1.** The dependencies then say what was decided.

**The question.** Shall I file three tickets, for Stages B, C and D of proposal 076 (way 1), or
one, for Stage D (way 2)?

**Answered 2026-12-25.** The user: "ok,  so we can do not ticket,  if we have stage in another
ticket."

Checked the same day: Stage D is in no ticket. It is written in proposal 076. Of the open and
claimed tickets, one names it, in one line, and that line is not the work: the ticket of 077,
WI-20261127-V69PS, says "076 Stage D's @[fair] on Fillable.fill needs this ticket's S2". Proposal
076 says when the ticket of a stage is filed, in its header: "Stages B, C and D are filed as
their predecessors are delivered".

Nothing is filed: the condition of the answer does not hold as it is written.

**Then, the same day.** The user: "Or file all three tickets,  also possible.  What is better?"

**My answer: all three.**

| | no ticket | three tickets |
|---|---|---|
| where the cost of a `fill` by size is recorded as work to do | in the text of proposal 076, and in one line of the ticket of 077, which is closed when 077 is done | in a ticket of its own, for Stage D |
| `WI-20261122-P6G1P` and `WI-20261122-VT9S7`, which are built at Stage C | wait for the ticket of Stage A only, which is delivered: the list shows them as tickets that can be started | wait for the ticket of Stage C, as 076 says they do once it has one |
| tickets that the list shows as ready to start | as today | one more, Stage B; two fewer, the two above |
| the line of 076, "Stages B, C and D are filed as their predecessors are delivered" | stands, and by it the ticket of Stage B is due since 2026-11-28 | is replaced by the names of the three tickets |

Stages B, C and D are not approved to build (076's status: "the other stages are not approved
yet"). Each ticket says so, and starts with the user's approval of its stage.

What "yes" to three tickets does, each a change of the ticket list or of a header line of 076
and nothing else:

1. Three tickets are filed, Open, tagged `proposal-076`, with the text of the table above
   ("The three tickets of way 1"): Stage B waits for nothing, Stage C waits for Stage B, Stage D
   waits for Stage C. The ticket of Stage D holds the two messages of the user that open this
   question, and the measurements of this section.
2. `WI-20261122-P6G1P` and `WI-20261122-VT9S7` wait for the ticket of Stage C, where they wait for
   `WI-20261127-AGR9S`.
3. The "Tracked by" line of proposal 076 names the three tickets, where it says that they are
   filed as their predecessors are delivered.

Nothing is filed before the answer, and nothing while a test run of the whole workspace is going.

**Answered 2026-12-25.** The question asked: "Shall I file the three tickets, for Stage B, Stage C
and Stage D of proposal 076, make WI-20261122-P6G1P and WI-20261122-VT9S7 wait for the Stage C
ticket, and name the three tickets in the "Tracked by" line of proposal 076?" The user: "yes".

**Done the same day**, after the test runs had ended.

| stage of 076 | ticket | waits for |
|---|---|---|
| B: a goal that waits stays in the body it was written in | `WI-20261225-ZDG12` | nothing |
| C: choice points by height | `WI-20261225-QB9P5` | `WI-20261225-ZDG12` |
| D: a branch deferred to the next level | `WI-20261225-H2K2R` | `WI-20261225-QB9P5` |

- Each ticket is Open, is tagged `proposal-076`, and says in its first paragraph that its stage is
  not approved to build.
- `WI-20261122-P6G1P` and `WI-20261122-VT9S7` wait for `WI-20261225-QB9P5`. Their dependency on the
  ticket of Stage A, which is delivered, stays beside it: one line changed in each ticket.
- The "Tracked by" line of proposal 076 names the three tickets.
- The list of tickets: 262 are open, where 259 were. The tool lists 267 as ready to start, where
  it listed 268: Stage B is new in that list, and `P6G1P` and `VT9S7` left it.

### Question 12 (asked 2026-12-25, answered the same day with a rule of the user's): may a program write a `SortDomain` goal at a function type that performs an effect?

It is finding 2 of 11.5. The programs and what the build answers:
`docs/measurements/077-s4/effect-goal/` (`run.sh`, `answers.txt`), measured 2026-12-25.

**The program** (`program-writes-the-goal.anthill`):

```anthill
namespace s5e2
  import anthill.prelude.{String}
  import anthill.prelude.Time.{now, Clock}
  import anthill.reflect.{SortDomain}

  sort MBox
    entity mbox(f: () -> String @ {Clock})
  end

  rule anyMBox(?b: MBox) :- true
  rule byHand(mbox(?f)) :- SortDomain[() -> String @ {Clock}].fill(?f)
end
```

**What the build of today answers.**

| program | answer |
|---|---|
| the program above | The load refuses `byHand`: "expected a function that performs no effect, got a function handed to `anthill.reflect.SortDomain.fill`, which performs `Clock`, and a rule body performs no effect" |
| the same file with the rule `byHand` left out (`compiler-writes-the-goal.anthill`) | It loads. `anyMBox(?b)` gives one answer, `mbox(f: ?_)`: the function is not decided |

For `MBox` the compiler generates the rule
`rule fill(mbox(?f)) :- SortDomain[() -> String @ {Clock}].fill(?f)`. Its body is the body of
`byHand`. So the compiler writes a goal that a program may not write. Step 5 was built on the
opposite: for a sort that writes no `SortDomain`, the compiler makes what a program could write
(question 8).

**The rule that refuses it** (kernel-language §5.3; decided with the user 2026-10-23, as
`docs/design/068-implementation.md` records): "A function a rule hands over is held to its own
row, since what receives it applies it where nothing says whose it is: handed to a relation, and
to an operation whose row parameter it does not fix, a function whose row holds an effect other
than `Error` is refused." It has one exception: "a relation whose column already holds such a
function is not handed it, since it can apply none".

The build compares the function with the column of `fill` as `SortDomain` declares it. That
column is the type parameter `T`, which names no effect. So the goal is refused, whatever type
the goal writes for `T`.

**What receives the function here.** The goal writes the type itself:
`SortDomain[() -> String @ {Clock}]`. The rules that answer it are the rules of that type's
domain.

- For a function type, no rule answers. 077 (open questions 4 and 9, decided): its `check` tests
  the type of the value, and its `fill` waits. Neither calls the function.
- For a sort that holds such a function in a field, the rules are the compiler's, or the rules of
  a `where` block. Three blocks over `sort Box[E]`, each with a `fill` rule that tries to call
  the element of the box, with `Box[() -> String @ {Clock}]` as the type of a field:

| the `fill` rule of the block | answer of the build of today |
|---|---|
| passes the element to a rule that calls it (`block-applies-its-element.anthill`) | refused at load: "expected E, got () -> String" |
| passes it to a rule that gives its argument back, and then to a rule that calls it (`block-passes-its-element-on.anthill`) | refused at load, with the same message |
| calls it, `?r <=> ?x()` (`block-calls-its-element.anthill`) | It loads. The search does not run the call: `run(?n)` answers `?n = 1`, not decided, with the call left as a condition of the answer. No effect is performed |

**Why it is asked now.** The translation of proposal 060 adds the goal `SortDomain[B].fill(?b)`
for a typed variable. Where `B` is a function type that performs an effect, the translated
clause holds the goal of `byHand`: a clause that the load refuses when a program writes it.
`narrow` at such a type is refused for the same reason (read from the rule, not run: `narrow` is
not built).

**The ways.**

| way | the rule | `byHand` | what else moves |
|---|---|---|---|
| 1 | Where a goal writes the type of a column, the column is read at that type. The column of `SortDomain[() -> String @ {Clock}].fill(?f)` then already holds such a function, and the function is not handed over | loads | A program's own rule with a type parameter: over `rule keep[A](?x: A) :- true`, the goal `keep[() -> String @ {Clock}](?f)` loads. Today it is refused, written with the type and without it (`rule-with-a-type-parameter-written.anthill`, `rule-with-a-type-parameter.anthill`) |
| 2 | As today: the column is read as it is declared | refused | Nothing. The compiler's rules stay the one place that writes such a goal, and the translation of 060 has a clause that cannot be written by hand |

A third way, which I do not recommend: way 1 for the goals of `SortDomain` alone. It names one
spec in a rule about effects, and it leaves `narrow` refused.

**What way 1 rests on, and what is not checked.** The spec's reason for its exception is "it can
apply none". For a column that is a type parameter, the reason holds if no clause can call a
value whose type is a type parameter. The three blocks above are the evidence: two are refused at
load, and in the third the call is not run. That every way to such a call is closed is not
checked. It is checked where way 1 is built, with a test and its back-out for each way found.
(The third block is no evidence: see the correction under the answer.)

**My recommendation: way 1**, built with the rewrite of 060 (WI-20261221-KRBX3), where the
translation first writes these goals.

**The question.** May a program write a `SortDomain` goal at a function type that performs an
effect, with the column read at the type that the goal writes (way 1), or does the goal stay
refused (way 2)?

**Answered 2026-12-25, with a third rule.** The user:

> 1  - the spec says that a rule which receives a function may call it, and a rule body performs no effect.     But durint typing we can *know exactly*  is function is called and if effect triggered.   Typing for rules work in the same way as operations (see 068).   So,  instead *maybe called*,  we can check this during typing and refuse is f is *actually called"

**The rule, in my words.** A rule body is refused where it calls a function that performs an
effect. A goal that gives a function to another rule, or builds a value with it, calls nothing:
it is not refused for what the function performs. Its argument is compared with the type of the
column, as every argument is.

By it the program of this question loads: nothing calls `?f`. Ways 1 and 2 are withdrawn. Way 1
also has a hole that this rule does not have. Over
`rule appliesR[Rho](?f: () -> String @ {Rho}, ?r) :- applyThunk(?f, ?r)`, a goal that gives
`appliesR` a function that performs `Clock` reads the column at `{Clock}`, so way 1 lets it
load; and `appliesR` calls the function. (Read from the rule of way 1, not run: way 1 is not
built. `appliesR` itself loads today, group C below.)

**What the build of today does, by this rule.** Measured 2026-12-25; the groups are those of
`docs/measurements/077-s4/effect-goal/answers.txt`, and each program is one file there. All use
`operation applyThunk[Rho](f: () -> String @ {Rho}) -> String effects {Rho} = f()`.

Built already:

| group | program | answer of the build of today |
|---|---|---|
| C | `rule callVia(?f: () -> String @ {Clock}, ?r) :- applyThunk(?f, ?r)`: the rule body calls, through an operation, a function that performs `Clock` | refused at the call: "expected a call that performs no effect, got the call `eg14.applyThunk`, which performs `Clock`, and a rule body performs no effect" |
| E | a function that performs `Clock`, given to `rule isPure(?f: () -> String) :- true` | refused by the comparison of the argument with the column: "expected () -> String @ {}, got () -> String @ {Clock}". (It is refused a second time, as a function that is handed over.) |
| E | the same function reaching `isPure` through a rule with an untyped column | The value is tested when the program runs, and the test compares what the function performs: `pureOnes(?n)` answers 3 alone, the function that performs no effect |

Refused today, and loading by the rule, because nothing calls the function:

| group | program |
|---|---|
| A | `SortDomain[() -> String @ {Clock}].fill(?f)`, the program of this question |
| B | the function given to `rule same(?x, ?y) :- ?y <=> ?x` |
| B | `mixed(?n, ?v), isClock(?v)`, where the function is what `mixed` gives back: the load refuses it as "handed to `eg18.mixed`" |
| B | the function given to `rule keep[A](?x: A) :- true`, with the type written at the goal and without it |

Loading today, and refused by the rule. These are the two places where the load does not know
today what a rule body calls:

| group | program | answer of the build of today |
|---|---|---|
| C | A call whose effect the clause does not know. In `rule applies(?f, ?r) :- applyThunk(?f, ?r)` the variable `?f` has no type. In `rule appliesR[Rho](?f: () -> String @ {Rho}, ?r) :- applyThunk(?f, ?r)` the effect is a type parameter | Both load. The spec says so: "A row the clause leaves open names no effect". An operation that makes the same call and declares no effect is refused: "expected declared: [], got undeclared effect: ?Rho". Given a function that performs no effect, `applies` calls it: `usePureVia(?r)` answers "a" |
| D | A call written `?f()` or `?f(1)` in a rule body | It is not typechecked as a call. It loads at a function type that performs `Clock`, and at a type parameter, where an operation body is refused ("expected known operation or arrow-typed variable"). The search does not run it, for a function that performs no effect too: `usePure(?r)` and `useId(?r)` are not decided |

The rule of today about a function that is handed over is there for the first of the two.
`applies` loads, so the load refuses whoever gives it a function with an effect.

**A correction of this question's own text.** Under "What way 1 rests on" the third block was
given as evidence: its call, `?r <=> ?x()`, "is not run". It is no evidence. The search runs no
call written so, with an effect or without one (group D).

**What the rule changes in the text of the spec.** Shown here and applied nowhere: the text is
stage S5's, and it is shown to the user before it is applied.

Now, word for word (kernel-language §5.3; "[…]" is where examples are left out):

> A row the clause leaves open names no effect: `applyThunk(?f, ?r)` over `applyThunk[Rho](f: () -> String @ {Rho})` loads. A function a rule hands over is held to its own row, since what receives it applies it where nothing says whose it is: handed to a relation, and to an operation whose row parameter it does not fix, a function whose row holds an effect other than `Error` is refused. Over `rule applies(?f, ?r) :- applyThunk(?f, ?r)`, the clause `applies(lambda () -> now(), ?r)` is refused, […] and a relation whose column already holds such a function is not handed it, since it can apply none: `giveF(?f), applies(?f, ?r)` is refused at `applies` alone.

New:

> A call whose effects the clause does not know is refused, as it is in an operation body. Over `applyThunk[Rho](f: () -> String @ {Rho})`, the clause `rule applies(?f, ?r) :- applyThunk(?f, ?r)` is refused: nothing in it says what `?f` performs. The clause `rule applies(?f: () -> String, ?r) :- applyThunk(?f, ?r)` loads: its function performs no effect. A goal that gives a function to a rule calls nothing. It is not refused for what the function performs. Its argument is compared with the type of the column, as every argument is: `applies(lambda () -> now(), ?r)` is refused, because the column of `applies` is a function that performs no effect.

The sentence about an operation whose row parameter the function does not fix stays as it is
(`useVia(?c, lambda (x) -> Cell.set(x, 9), ?u)`): an operation body is held to the same.

Why: the load typechecks every clause, so it knows each place where a function is called. It
needs no rule for the places where one may be called.

**Where it is built: two ways.**

| | with the rewrite of 060 (WI-20261221-KRBX3) | now, as the next step of this ticket |
|---|---|---|
| the clause `applies`, where `?f` has no type | The rewrite refuses it by its own rule: an untyped variable is given to a parameter of an operation, which is a typed position (decision 9 of `docs/design/060-rewrite.md` §2.1). Nothing more is built for it | It needs a refusal of its own now. Every clause of the library, the examples and the tests that makes such a call gets a typed rule head. They are not counted |
| the program of this question | stays refused until then | loads now |
| who needs the goal | the translation of 060, which is built there | no program of today writes it by hand |

My recommendation: with the rewrite. A note on WI-20261221-KRBX3 then holds it (the user's
"yes" is asked for the note):

> NOTE (2026-12-25, from stage S4 of WI-20261127-V69PS; Question 12 of docs/design/077-s4-plan.md). A function with an effect in a rule body, the user's rule: a rule body is refused where it CALLS a function that performs an effect, and not where it gives one to another rule ("durint typing we can *know exactly*  is function is called and if effect triggered", "refuse is f is *actually called"). To build with this ticket. (1) The refusal of a function that is handed to a relation is removed. (2) A call in a rule body whose effect the clause does not know is refused, as in an operation body: an effect that is a type parameter of the rule, and a function variable with no type; the rewrite refuses the second by its own rule, an untyped variable at a parameter of an operation. (3) A call written `?f(…)` in a rule body is typechecked as a call: today it loads at any type, and the search does not run it; whether it then runs, as 068 §1 says of an application, is settled there. (4) kernel-language §5.3: the sentences from "A row the clause leaves open names no effect" to "is refused at `applies` alone" are replaced by the text of Question 12, shown to the user first. MEASURES: the 22 programs of docs/measurements/077-s4/effect-goal/ (answers.txt has what the build of 2026-12-25 answers): groups A and B load; of group C, `applies` and `appliesR` are refused; group D is refused or runs. The goal `SortDomain[B].fill(?b)` that the translation writes at a function type with an effect then loads when a program writes it.

**The question (asked 2026-12-25).** Is the user's rule built with the rewrite of 060, with the
note above on WI-20261221-KRBX3, or now, as the next step of this ticket?

As it was asked: "Shall I add that note to the ticket WI-20261221-KRBX3, so that your rule is
built with the rewrite of 060, or do you want it built now, as the next step of this ticket?",
with the first recommended. **Answered 2026-12-25.** The user: "yes, agree". Read as the first:
the rule is built with the rewrite of 060.

Done the same day: the note is on WI-20261221-KRBX3, word for word as above. Nothing of the rule
is built in stage S4: the program of this question stays refused until the rewrite, and finding
2 of 11.5 is closed by this answer. The paragraph of kernel-language §5.3 is not changed; its new
text goes to the user with the text of stage S5.

### Question 13 (asked and answered 2026-12-25): a ticket for the rest of `SortDomain`?

**Where it comes from.** The user, 2026-12-25, after "Are we will have SortDomain-s for all
types at the end of the ticket?" was answered "no" (11.5, finding 1): "are we have ticket for
the rest of sort-domain ?"

**The answer: no.** Searched 2026-12-25 in the open, pre-opened and claimed tickets:

- One ticket has the tag `proposal-077`: WI-20261127-V69PS, this one.
- The rest is written in two places, and neither is a ticket of its own. The note of 2026-12-21
  on WI-20261127-V69PS says what is not built in it: "the rest of step 6c (`Set`, `Stream`,
  `Map` checked through the value's provider) and the domains of step 6d", and "They are built
  when a program needs one." Stage S1 of WI-20261221-KRBX3 has one item for it, (h): it counts
  "the types at which a value would be narrowed, to see whether `Set`, `Stream` or `Map` are
  among them", and "the plan is revised with the user on the counts".
- No ticket holds: the domains of step 6d; the sort with a field written with no type argument
  (finding 1 of 11.5); the goal `__has_domain` and the call that passes the type itself
  (section 9).

When WI-20261127-V69PS is delivered, its note is the note of a delivered ticket. What it leaves
then needs an open ticket.

**The ticket, as it would be filed** (Open, tag `proposal-077`, waiting for WI-20261127-V69PS;
acceptance by the tests of rustland and scaland). Its first line is its title:

> 077, the rest of `SortDomain`: the types that have none when WI-20261127-V69PS ends
> NOT APPROVED TO BUILD YET. By the note of 2026-12-21 on WI-20261127-V69PS these domains "are built when a program needs one". The ticket starts with the user's approval: when a program needs one of them, or when stage S1 of WI-20261221-KRBX3 counts a type among them at which a value would be narrowed (its item (h)).
> WHAT IS LEFT. Proposal 077, open question 9 (decided 2026-11-27): every type has a `SortDomain` provision. WI-20261127-V69PS built it for a sort with constructors, the primitive types, a function type, an effect, and a sort with no constructors that is checked only at load (stage S3b, steps 6a, 6b and 6c.1). It did not build what follows.
> (1) THE REST OF STEP 6c: an interface type (`Set`, `Stream`, `Map`). Decided with the user 2026-12-05: its `check` is deep and its `fill` waits. `check` at `Set[X]` holds for a value whose sort provides `Set`; the value is checked by that sort's own domain at the type the provision maps `Set[X]` to (`HashSet[X]`), built from the passed `SortDomain[X]`, so the elements are checked too; `fill` on a variable with no value gives nothing. With it a value that the host makes (a map, a stream, a cell) is read at its sort and at the types that its contents show.
> (2) THE DOMAINS OF STEP 6d: an opaque sort, a constructor written as a type, a projection. A spec gets none: a value typed at one is refused at load (the step list of docs/design/077-s3b-check-member.md).
> (3) A SORT WITH A FIELD WRITTEN WITH NO TYPE ARGUMENT, `entity bag(l: List)` (found 2026-12-25 in stage S4: finding 1 of 11.5 of docs/design/077-s4-plan.md). The compiler makes no domain for it, for a reason of a design that is gone (WI-743). With that one refusal taken out (`bare_parameterised_sort_in` in kb/fill_derive.rs) the sort has a domain and answers as the goal `SortDomain[List].fill(?l)` written by hand: an experiment, measured 2026-12-25 and built nowhere (docs/measurements/077-s4/bare-field/experiment.txt). Two tests use this sort as their type with no domain and move with it (wi_dapcn_s33_column_domain_test: a_concrete_type_with_no_domain_passes_the_type_itself, an_operations_ground_part_with_no_domain_passes_the_type_itself).
> (4) WHAT GOES WHEN NO TYPE IS LEFT WITHOUT ONE (the user, 2026-12-19: "We should not have runtime check for existence of SortDomain"): the goal `__has_domain`, which asks while the program runs whether a type has a domain, and the call by name that passes the type itself where a `SortDomain` goes (section 9 of the plan; both read from the code). The kernel's test of a value is not here: its removal is stage S4 of WI-20261221-KRBX3.
> TODAY, MEASURED 2026-12-25 (docs/measurements/077-s4/bare-field/answers.txt). A `SortDomain` goal written at such a type is refused at load, and the refusal names the kind: `PartialEq[Int64]`, `Map[String, Int64]` and `sort Pickable rule pick(?x) end` as "a sort with no constructors has no domain when it declares a rule"; `Concat[A = (x: Int64), B = (y: Int64)]` as "a type constructor"; a sort with a field of one of them; and `Bag`. A typed column at such a type loads with no message, keeps the kernel's test of the value, and gives no value (measured for `Bag`).
> NOT IN THIS TICKET: the two fixes of step 6d that are typing at load. A column whose type is written with a type constructor (`Concat`, `Without`) is read as the type it reduces to, and a column at a type with a higher-kinded parameter keeps the constructor written there bare. They stay in WI-20261127-V69PS.
> DONE WHEN. For each kind that is built: a typed column and a `SortDomain` goal at it answer by its domain; the programs of docs/measurements/077-s4/bare-field/ that are refused today load and answer; each test says which back-out fails it. For (4): no goal `__has_domain` is made, and no call passes a type where a `SortDomain` goes; the tests that hold those two are moved or removed. The gate (rustland/scripts/test.sh), scripts/families.sh, and scaland `sbt testFull`.

**The question.** Shall I file this ticket?

**Two questions of the user before the answer, 2026-12-25.**

"About what 077 itself ?" Proposal 077 is about three things. A spec may declare a rule, and a
provision implements it, in its `where` block. A sort's domain is then an ordinary provision of
`SortDomain`: what the compiler makes for a sort is what a program could write, the primitive
types write theirs in the library, and the table of domains is deleted. And the test of a
value's type moves into `SortDomain`, as its second rule, `check` (its §9). "Every type has a
provision" is the decided answer to its open question 9.

"I can't understand - proposal 077 saya that SortDomain will be for all types or not?" Yes. Its
text, open question 9: "A function type, a spec, an abstract sort: a `SortDomain` provision
each", and "DECIDED (user, 2026-11-27): a provision each"; restated with the rewrite of 060:
"With a provision at every type, such a goal has one whatever the type is, and nothing asks,
while the program runs, whether a type has a domain." The "no" of 11.5 answered another
question, what this ticket builds. The proposal says how the language should be: every type has
one. The ticket does not build all of them: by its note of 2026-12-21, `Set`, `Stream`, `Map`
and the types of step 6d "are built when a program needs one". So when this ticket ends, the
build is behind the proposal for those types.

**Asked then, with two ways:** a ticket of its own for the rest (the draft above), or the rest
goes back into this ticket, so that it ends with a `SortDomain` for every type. "Which of the two
do you want?" **Answered 2026-12-25.** The user: "ok, than file the ticket".

**Done the same day.** WI-20261225-C0GK0 is filed with the text above, word for word: Open, tag
`proposal-077`, waiting for WI-20261127-V69PS, acceptance by the tests of rustland and scaland.
263 tickets are open, where 262 were; the list of tickets ready to start has 267, as before (the
new one waits). `list --tag proposal-077` shows two tickets. Not changed, and not asked: the
"Tracked by" line of proposal 077, which names WI-20261127-V69PS alone.

**The user's thoughts on the design of the rest, 2026-12-25, after the ticket was filed.** Word for
word:

> Approach, whcih I should think -
>
> 1. we have up approximatin (any sort-domain) which check always true and fill do nothing.   We can use it for cases,  where type-variable is not set and type for T is not threaded.  But exists a subtlre question - when we do a load error, when we have no SortDomain for some T, and where - substitute AnySortDomain.   In such way we should handle l: List.   But note,  that List[T] should thread T,  but List - subsitute AnyDomain and this is contradict principle of the same inferred and written part. Need think. Need new ideas for this.
> 2. For interface types, we should think about custom - maybe if we have abstract type, that having its dictionary maybe be sufficient for check.   But maybe the subdomain dictionary of subtypes should live in the each abstract type dictionary.  Btw, are relations are in dictionaries.
> 3. Fill for interface types -- maybe if we have default provider for interface type,  than we can use it fill.
>
> Overall,  this means that SortDomain extending is hightly untrivial and will need soemthing like proposal 077.1

So the rest of `SortDomain` needs a proposal of its own before it is built. What follows is what
the spec and the build of today say for each point. It is context for that proposal, and decides
nothing.

*Point 1, the approximation.* The build has it today, for one kind of place. Where a type argument
is not written, the build does one of four things, by where the type is written (measured
2026-12-25, `docs/measurements/077-s4/bare-field/answers.txt`; the programs of the first two rows
are `rule-head-with-no-type-argument.anthill` and
`rule-head-with-no-type-argument-value-not-known.anthill`):

| where the type is written | what the build does with the argument that is not written |
|---|---|
| a rule head, `rule anyL(?l: List) :- true` | it is a type variable of the clause. The goal `anyL([1, 2])` gives it and holds. A goal that does not give it is refused at load, `anyL(?l)` and `src(?n, ?v), anyL(?v)` over untyped facts: "the type of `anyL`'s column `_1` is left open at this goal: it is `List[T = ?T]`, and nothing fixes its `T`" |
| a typed variable of a query, `src(?n, ?v: List)` | refused: "the query's typed variable `?v: List` leaves a type parameter unwritten: its domain is a requirement at an open type, and a query has no caller to pass it; write the type in full" |
| a `SortDomain` goal that the program writes, `SortDomain[List].check(?l)`, and a field with one of two arguments written, `d: Duo[A = Bool]` | the approximation: `check` holds whatever the elements are; `fill` gives the shape of the value and no value for the part that is not written, and the answer says that it is not decided there |
| a field with no argument written, `l: List` | the sort gets no `SortDomain` at all (finding 1 of 11.5; with one refusal taken out it does as the row above) |

The spec has one sentence for the third row (kernel-language §5.3): "A condition at a type nothing
fixes holds for a bound value, at some type, and binds nothing". One difference from the user's
words: the build's `fill` leaves a goal waiting, so the answer is marked as not decided; "fill do
nothing" would leave the variable with no value and nothing waiting.

The table shows the contradiction that the user names: `List` in a rule head is a type that every
goal gives, and `List` in a field or in a `SortDomain` goal is the approximation.

Two ideas for the question "where a load error, and where the approximation" (mine; read from the
rules, nothing run; for the proposal to weigh):

- *By the place.* An argument that is not written is a type that the caller gives wherever there
  is a caller: a rule head, a parameter of an operation. There an argument that no goal fixes is a
  load error, as today. It is the approximation only where no caller exists: a field of a sort
  that has no type parameter for it, the type written at `narrow` or at a `SortDomain` goal, a
  typed variable of a query or of a body. The place is known from the text. The cost: the one
  spelling `List` is read in two ways.
- *Written.* The approximation is the `SortDomain` of a type of the library, the type of every
  value, and the program writes that type: `l: List[Any]`. An argument that is neither written nor
  fixed by a goal is then a load error in every place, and `List` has one reading. The cost: the
  language needs the rule that a `List[Int64]` is accepted where a `List[Any]` is expected. Types
  are compared by unification today. Read from the code, not run: a rule head may write `Term`,
  "which every value converts to", and such a column says nothing of its value.

*Point 2, interface types.* The spec (kernel-language, "A value typed at an abstract sort"): "A
value typed at an abstract sort is an instance of it: of a sort with values of its own, the value
with its dictionary". So a value that is typechecked at `Set[Int64]` has its provider with it, and
under the rewrite of 060 such a value is not tested. A test is left for one case: an untyped value
that comes to a variable of the type (decision 38). That value has no provider with it, so the
test has to find the value's sort and that sort's provision of `Set`. The user's second sentence,
that the `SortDomain` of the providing sort lives in the provider of the abstract type, can be
written with what the language has: the interface requires the `SortDomain` of its carrier, and a
provider holds the providers that its requirements reach (the same paragraph: "A dictionary holds
operations — a provider's, with the dictionaries its chain reaches — and no types"). Not tried.

*"Btw, are relations are in dictionaries."* Yes. The spec (§5.3): "A rule is an operation, one
that returns a `Relation`. Its members run through its provider's dictionary." Since step 5 of
this stage a goal at `fill` or `check` finds its clauses that way, as a goal at a rule of any
other spec does (section 11).

*Point 3, `fill` at an interface type.* The language has a default provider: `default provides
Spec[…]`, and "A spec has at most one default provider for a given carrier" (kernel-language,
"Instance coherence"). That default chooses among the providers of one carrier. It does not say
which sort's values a `fill` at `Set[Int64]` gives. So the idea needs a new mark, or a new reading
of that one. The decision of 2026-12-05 stands until then: `fill` at an interface type gives
nothing.

**Asked then:** "Shall I add a note to the ticket WI-20261225-C0GK0 that it starts with a proposal
077.1, with your three points word for word?" **Answered 2026-12-25.** The user: "yes". Done: the
note is on the ticket (`2026-12-25T12:22:34Z`). It says that the ticket starts with proposal
077.1, quotes the three points and the sentence that names the proposal, and points here for the
context. It holds none of the ideas of this section.

**The user on the two ideas, 2026-12-25:** "I can't understand point 2.   l: List,  is typed
variant" and "for untyped values we don't need SortDomain at all". Read as: about the second
idea, "Written". **That idea is withdrawn.** It gave the elements of `l: List` a type "of every
value", which is the same as no type, and so it mixed two cases that the user keeps apart:

- An untyped value has no type. It needs no `SortDomain` at all.
- `l: List` is typed. The elements of the list have one type: `bag([true, 3])` is refused at
  load, "expected Bool, got Int64", while `bag([true])` and `bag([3])` both load (measured
  2026-12-25, `docs/measurements/077-s4/bare-field/`). Which type it is, is not written, and
  nothing gives it where a `Bag` is used. That is the user's "type-variable is not set", and the
  approximation is for this case alone.

The same holds for the sentence on interface types above, "a test is left for one case: an
untyped value": the `SortDomain` that is read there is the one of the type `Set[Int64]`, by
`narrow`, when an untyped value is tested against that type. A value that stays untyped needs
none.

What is open in point 1 is the user's own question: where a type variable that is not set is a
load error, and where it gets the approximation. The first idea, "by the place", is one answer.

### Question 14 (asked 2026-12-25; on the ticket, to be discussed before it is built): the `SortDomain` of a type argument that is not written, kept in the value

**Where it comes from.** The user, 2026-12-25, on point 1 of the thoughts under question 13:
"Maybe we should have something like l.sortDomain,  than this will close point 1 (it will become
not needed)."

**What the language has for a rule head.** The spec (kernel-language §5.3, "A bound's variables
are the rule's parameters too"): "A slot the bound does not write is named by its column: `?x:
List` is `?x: List[T = x.T]`." And ("Each variable of a typed column's bound is a domain
parameter"): "The clause takes one `SortDomain` dictionary per variable", "Each citation passes
the dictionary." So over `rule anyL(?l: List) :- true` every goal passes the `SortDomain` of
`l.T`: the goal `anyL([1, 2])` passes `Int64`'s. An argument that is not written is threaded
there, as a written one is.

**The reading of the idea (mine): the same rule for a field.** The program
(`docs/measurements/077-s4/bare-field/field-value-passed-to-a-rule-head.anthill`), whole:

```anthill
namespace q13p
  import anthill.prelude.{Bool, Int64, List}

  sort Bag
    entity bag(l: List)
  end

  rule anyL(?l: List) :- true

  fact cand(1, bag([true]))
  fact cand(2, bag([3]))
  rule viaBag(?n) :- cand(?n, bag(?l)), anyL(?l)
end
```

What the compiler adds, and what happens when the program runs:

1. The field `l: List` leaves the argument of `List` unwritten. It gets the name that a rule
   head's column gets: `l.T`.
2. A rule head's `l.T` is fixed by each goal. A field's `l.T` is fixed by each construction: at
   `bag([true])` the load knows that it is `Bool`, and at `bag([3])` that it is `Int64`. (That
   knowledge is why `bag([true, 3])` is refused: "expected Bool, got Int64".)
3. So the construction passes the `SortDomain` of `l.T`, as a goal does. A value lives longer
   than its construction, so the value keeps what was passed: the compiler adds a second, hidden
   field to a `bag` value for it. `bag([true])` holds `Bool`'s, `bag([3])` holds `Int64`'s.
4. Where the value is used, the `SortDomain` is read from it. The pattern `bag(?l)` gives `?l`
   and the `SortDomain` of its elements. The goal `anyL(?l)` has to pass the `SortDomain` of
   `anyL`'s `l.T`, and passes that one. `l.sortDomain` is a spelling for it: the `SortDomain` of
   the list, built from the one that the value keeps.
5. `SortDomain[Bag].check(?b)` tests that `?b` is `bag(?l)`, and tests `?l` with the kept
   `SortDomain`: every element at that one type.

Who passes which `SortDomain`: the construction to the value, and the value to the goal. Nested:
over `entity shelf(bags: List[Bag])` nothing is added to `shelf`, since each `bag` keeps its own;
over `entity grid(m: List[List])` the argument is `m.T.T`, one for the whole value, and `grid`
keeps one.

**What it closes.** On the build of today `viaBag` is refused at load: "the type of `anyL`'s
column `_1` is left open at this goal: it is `List[T = ?T]`, and nothing fixes its `T`" (measured
2026-12-25, `answers.txt` of that folder). With the idea it loads and answers 1 and 2. `List` and
`List[T]` are then both threaded, which is the user's principle of the same inferred and written
part, and no approximation is needed for a value that exists.

**What it does not reach.**

1. `fill` for a variable that has no value: over `rule anyBag(?b: Bag) :- true`, the goal
   `anyBag(?b)`. No construction built the value, so nothing was passed. `fill` would have to
   choose the type of the elements. Either the approximation stays for this one case (the
   elements get no value, which is what the build does today with one refusal taken out, 11.5),
   or `fill` at such a sort gives nothing, as decided for an interface type on 2026-12-05.
2. A bag built with no element. `fact cand(3, bag(nil))` and `fact cand(4, bag([]))` load today
   (measured, `field-value-built-with-no-element.anthill`), and the load knows no element type
   there. What the value keeps then is open.

**A cost.** The program declares `bag` with one field, `l`. To keep the `SortDomain` in the value,
the compiler adds a second, hidden field. So what is stored for `bag([true])` has two fields: the
list, and the `SortDomain` of `Bool`. Two things follow for that hidden field:

- *Matching.* The program writes the patterns `bag(?l)` and `bag(nil)`, with one field. The stored
  value has two. A match has to skip the hidden field, or the pattern matches nothing.
- *Comparing.* Two values `bag([3])`, built in two places of the program, are equal for the
  program. They stay equal only if a comparison reads `l` alone. If it read the hidden field too,
  a list of `3` kept at `Int64` and the same list kept at a refined type would be two values.

So every part of the build that matches or compares values has to know that `bag` has a field
that the program did not write.

(This paragraph first read: "A `bag` value has one more place than the program writes. It must
not take part when two values are compared or matched". The user, 2026-12-25: "I can't understand
phrase". "Place" was my word for a field, and the sentence gave no example.)

**Against the decisions.** Nothing compares two types when the program runs (decision 51 of
`docs/design/060-rewrite.md`): what the value keeps is a provider, which a `check` or a `fill`
runs, and no goal compares it with another. No goal asks whether a `SortDomain` exists (the user,
2026-12-19): the hidden field always holds one, but for case 2 above.

**Another reading, which closes nothing new:** `l.sortDomain` is computed at load from the type of
`l`. In `viaBag` the load does not know the type of the elements, which is why the goal is
refused today.

**The question.** Is the reading above the one that the user means: a value built at a field with
a type argument that is not written keeps the `SortDomain` of that argument, and a goal that
needs it reads it from the value?

**The user's messages after the question, 2026-12-25, in order.**

1. "I can't understand phrase: 'a bag value gets one place more than the program writes, and that place must not take part when two values are compared or matched.'" The paragraph "A cost" is rewritten above.
2. "is l.T give us hidden field with type T ?" Answered: no. `l.T` is a name for the type argument that is not
   written; the load uses the name, and no value holds a type when the program runs. The hidden
   field holds the `SortDomain` of `l.T`; its type is `SortDomain[l.T]`.

   | | what `l.T` names | what is hidden | who passes it |
   |---|---|---|---|
   | a rule head, `rule anyL(?l: List)` (the spec) | the type of the elements of `l` | an argument of the clause, which holds the `SortDomain` of `l.T` | each goal |
   | a field, `entity bag(l: List)` (the idea) | the same | a field of the value, which holds the `SortDomain` of `l.T` | each construction |

3. "If each type become carry SortDomain .. ok,  lets write to ticket then discuss before implementation", and then
   "We need to have proposal. for this (060.2 ?),  write this in ticket". Done: a note on
   WI-20261225-C0GK0 (`2026-12-25T12:40:45Z`) with these messages word for word, the reading
   above (marked as not confirmed in its details), the program, the two cases that it does not
   reach and the cost. On the number: no proposal file is numbered 060.2; in the records of the
   rewrite of 060 "060.2" is the working name of a second file that was not written (its text is
   in 060 since 2026-12-23). The same ticket's earlier note has the user's "soemthing like
   proposal 077.1" for the rest of `SortDomain`. Whether the idea and the rest are one proposal or
   two is not decided.
4. "Actually,  I'm not sure - are types like additive need to have SortDomain ?  Not sure,  so we need distinguish sorts, which keep SortDomain from those who not." What the spec, the record of this
   ticket and the build of today say is next.

**A sort like `Additive`.** The spec tells such a sort apart already (kernel-language §8.2):
"Which of three a sort is, is read off its declaration alone — its secondary entries included —
and never off who provides it".

| the sort, in the spec's words | its values | examples |
|---|---|---|
| a "data sort": it has constructors | "its own, built by its constructors" | `Bag`, `List` |
| an abstract sort (no constructors) with "values of its own" | it is declared opaque; or an operation of it returns or receives one; or nothing in its chain declares an operation, and "its values are its providers'" | `Handle`, `Set`, `Stream`, `KVStore` |
| an abstract "sort with a dictionary" | "it has no values of its own"; a value typed at it is "the dictionary", its provider | `Additive`, `Convert`, `Ord`, `Default` |

For the third kind there is no value to test and none to generate: a value typed at
`Additive[Int64]` is the provider itself, with the operations `add`, `sub` and `zero`.

The record of this ticket found the same (docs/design/077-s3b-check-member.md, under "The
workspace under A", and its step list at 6d): "A spec gets no domain: a value typed at one is
refused at load (074 stage 3)", "So the plan's "a spec … gets a provision" has nothing to give one
to", and "A spec gets none: a value typed at one is refused at load." Proposal 077, open question
9, still reads "A function type, a spec, an abstract sort: a `SortDomain` provision each" (decided
2026-11-27, before that was found). Its refinement of 2026-12-05 is about `Set`, a sort of the
second kind.

Today, measured 2026-12-25 (`docs/measurements/077-s4/bare-field/`, `answers.txt`):

| the program writes | the load |
|---|---|
| `rule colA(?x: Additive[Int64]) :- true` (`column-at-a-sort-with-a-dictionary.anthill`) | refuses the rule: "a rule variable is typed `anthill.prelude.Additive`, a spec over its parameter `T`: a value whose sort provides it is the `T` of a `anthill.prelude.Additive`, not a `anthill.prelude.Additive`, so nothing matches." |
| `rule chk(?x) :- SortDomain[Additive[Int64]].check(?x)` (`goal-at-a-sort-with-a-dictionary.anthill`) | refuses the goal: "`anthill.prelude.Additive` has no domain, so no provider answers `anthill.reflect.SortDomain` at it" |

**My answer (not decided by the user).** A sort of the third kind needs no `SortDomain`. The line
that the user asks for is the spec's line between the second kind and the third: it is read from
the sort's declaration alone, so the load can draw it for every sort. What stays for the proposal
is the second kind (`Set`, `Stream`, `Handle`), where a value exists and its type is not written
in it: the user's points 2 and 3 under question 13.

Not looked at: a field of an entity that is written at a sort of the third kind.

**The user, then, 2026-12-25:** "But you just said me, that in 077 written that any sort will have
SortDomain" and "and now you saying that Additive will have no SortDomain". The user is right:
the two do not agree, and the answer above did not say so plainly.

| where | what it says of a sort like `Additive` |
|---|---|
| proposal 077, open question 9, decided by the user 2026-11-27 | "A function type, a spec, an abstract sort: a `SortDomain` provision each": it gets one, as every type does |
| the step list of this ticket, step 6d, as split on 2026-12-11 (docs/design/077-s3b-check-member.md) | "A spec gets none: a value typed at one is refused at load." |
| the build of today | it has none |
| the answer above | "needs no `SortDomain`": an opinion of mine, given to the user's doubt |

The decided text is 077's, and its sentence was not changed when the step list was split. The
build does not follow it for a sort with a dictionary. The answer above, and the message that
gave it to the user, called 077's sentence "out of date"; that was the wrong word, since no
decision of the user replaced the sentence. Which of the two holds is open by the user's doubt of
the same day, and is for the proposal that the ticket WI-20261225-C0GK0 starts with:

- 077 stays as decided: every sort has a `SortDomain`, a sort with a dictionary too. Then the
  proposal says what `check` and `fill` do at a type whose value is a provider.
- 077 changes: a sort with a dictionary has none, by the spec's line between the kinds of sort.

Nothing is built either way, and no text of 077 is changed.

**The user, then:** "Problem that we need sort by Additive be used in typed rules." Read as: a
typed rule over a type that provides `Additive`. That is another place than a column written at
`Additive` itself, and it works on the build of today (measured 2026-12-25,
`docs/measurements/077-s4/bare-field/typed-rule-over-a-type-that-provides-additive.anthill`):

```anthill
namespace q14s
  import anthill.prelude.{Int64, Float, Additive}

  rule sum[A](?a: A, ?b: A, ?c: A) :- Additive[A], Additive.add(?a, ?b, ?c)

  rule viaInt(?c) :- sum(1, 2, ?c)
  rule viaFloat(?c) :- sum(1.5, 2.0, ?c)
end
```

`viaInt(?c)` answers 3, and `viaFloat(?c)` answers 3.5.

| the rule head writes | the value in the column | the `SortDomain` that the column needs | today |
|---|---|---|---|
| `?a: A`, with `Additive[A]` in the body | an `A`: `1`, `1.5` | `SortDomain[A]`: `Int64`'s, `Float`'s, which each goal passes | loads and answers |
| `?x: Additive[Int64]` | the provider of `Additive[Int64]` | `SortDomain[Additive[Int64]]` | the rule is refused at load |

The doubt is about the second row alone. Asked: whether the first row is the case that the user
means.

### Question 3 (not asked yet): two notes in the text of 077

- 077 §1 and the last item of 077 §6, both quoted in question 1: a note that says how the library
  writes these domains, as question 1 is answered.
- The row S4 of the table in 077 §8. What its last column promises, "row 4's `Box` written as a
  provision answers 4 / 2 / 3", holds since stage S2: a note with the date of the measurement.

## 7. Step 2 as built: `Bool` writes its domain in the library

Built 2026-12-23, after the answer to question 1. This section is measured on the build that has
the step (the debug build of 2026-12-23): `after-step2.txt` and `after-step2-lib.txt` in
`docs/measurements/077-s4/`, written by `run.sh` and `run-lib-step2.sh`.

### 7.1 What changed

| file | change |
|---|---|
| `stdlib/anthill/prelude/bool.anthill` | the block: `provides SortDomain[T = Bool] where rule fill(true) :- true; rule fill(false) :- true end` (two lines in the file), and the import of `SortDomain` |
| `kb/load.rs` | a primitive type gets a domain job, as every other sort does, so the block that its declaration writes is read. Until now none was queued, and that is why a block there was not used (2.4) |
| `kb/fill_derive.rs` | the table of `Bool`'s literals and the code that made a clause for each are removed. A primitive type that writes its domain keeps it; `Bool` with no block has no domain |
| `kb/typing/trusted_columns.rs` | the finding of 7.2 |

### 7.2 A finding: on today's build a written domain is tested again when the program runs

**What today's build does.** A call passes a value to a typed column. If the load has typechecked
the value, the column runs no test of it. The load allows itself that only where the domain of
the column's type holds every value of the type. A domain that the load makes from a sort's
constructors does. A written domain may leave a value out: over `rule fill(hr) :- true`, `rule
fill(hg) :- true` in `Hue`, the value `hb` is a `Hue` to the typer and is not in the domain. So
where a type has a sort with a written domain in it, the column tests every value again.

**What that does to this step.** `Bool`'s domain is a written one now. Read by that rule, every
type with `Bool` in it would lose the saving: each typechecked `Bool` passed to a typed column
would be tested again when the program runs. No answer would move, and each such call would cost
more.

**What is built.** The typer takes the library's domain of a primitive type to hold every value
of the type. This is what it took of the domain made in Rust, so nothing moves. The library's
text keeps the two in step: `true` and `false` are typechecked as `Bool` by their kind, and the
block gives both. A test holds it there (7.4).

**What the rule does not check.** Nothing compares the block with the type. A copy of the
library whose `Bool` block leaves `false` out shows it (measured 2026-12-23): `rule viaFalse(1)
:- b(false)` holds, because the typechecked `false` passes at the typed column with no test;
the query `b(false)` has no answer, because a query's value is tested. Only a wrong library
text gives this. A test holds the measured answers, and it changes when the rewrite of 060 is
built. Found by `/code-review`.

**When it goes.** With the build of the rewrite of 060 (`WI-20261221-KRBX3`, S3.2 and S4). 060 §8:
"The load runs the check on each value the program writes at a typed position." Then a written
domain's `check` runs once, at load, on a value that a program writes, and the mark of a
typechecked call goes. Nothing asks whether a domain holds every value.

**Step 3 meets the same rule.** The domains of `Int64`, `BigInt`, `Float` and `String` become
written ones there, and are covered by the same sentence.

### 7.3 Measured

**No answer of section 2 moved.** `run.sh` on the new build prints what it printed before: 206
lines, no difference (`diff before.txt after-step2.txt`).

**The block is the domain that answers.** `run-lib-step2.sh` changes the block in a copy of the
library:

| the copy of the library | query | answer |
|---|---|---|
| as it is | `anyBool(?x)` | `true`, `false` |
| | `boolList(?l)` | `nil`, `[true]`, `[false]`, `[true, true]`, `[false, true]`, `[true, false]`, … as before |
| the block leaves `rule fill(false) :- true` out | `anyBool(?x)`, `fillBool(?x)` | `true` |
| | `chkBool(true)` / `chkBool(false)` | true / no answer |
| | `boolList(?l)` | `nil`, `[true]`, `[true, true]`, … |
| the block writes `false` first | `anyBool(?x)` | `false`, `true` |
| | `boolList(?l)` | `nil`, `[false]`, `[true]`, `[false, false]`, `[true, false]`, `[false, true]`, … |
| `Bool` writes no block | `prims.anthill` | refused at load, at `fillBool` and `chkBool`: "`anthill.prelude.Bool` has no domain, so no provider answers `anthill.reflect.SortDomain` at it: a primitive type has the domain that its declaration writes, … and `anthill.prelude.Bool` writes none here" |
| `Int64` writes a block whose `check` holds of 7 alone | `chkInt(7)` / `chkInt(3)` | true / no answer |
| | `fillInt(?x)` | one answer, and `nonvar(?_), check#SortDomain(?_)` is left waiting |

Before the step (2.4) the first two changed copies answered as the library unchanged, and the
`Int64` block was not used. So the loader now reads a block of every primitive type, which is
what step 3 needs.

### 7.4 Tests

New: `rustland/anthill-core/tests/include/wi_v69ps_s4_primitive_domains_test.rs`, six tests.
Four of them load a copy of the library with one file changed, in memory.

| test | what it drives |
|---|---|
| `the_librarys_bool_answers_as_before` | the library as it is: `true`, `false`; `check`; inside `Option` |
| `a_block_that_leaves_false_out_answers_true_alone` | the control: the block is the domain that answers. Its last rows hold the gap of 7.2 |
| `the_values_come_in_the_blocks_order` | `false` written first gives `false`, `true` |
| `a_bool_that_writes_no_domain_has_none` | no block: a goal at `SortDomain[T = Bool]` is refused at load, with the reason |
| `a_block_in_int64_is_read_too` | the loader reads a block of any primitive type (step 3 needs it) |
| `a_typechecked_bool_is_trusted_at_a_typed_column` | the rule of 7.2: four calls, each with one column that runs no test |

**Back-outs, each measured 2026-12-23** over 51 tests (this file and the three older files with
rows at `Bool`). Each is one site of the change switched off for one build.

| switched off | tests that fail |
|---|---|
| a primitive type gets a domain job (`load.rs`) | 12: every row over a `Bool` that has a domain |
| the loader leaves a written primitive domain alone (`fill_derive.rs`) | 2: the library's `Bool` has a reason for no domain beside its domain; `Int64` has two tests |
| the typer's rule of 7.2 (`trusted_columns.rs`) | 3: the trust rows, and the rows that hold the gap |
| `Bool` with no block gets the loader's own test | 1: `a_bool_that_writes_no_domain_has_none` |

The step as a whole has no switch, because the table of literals is removed. It is measured
before the step (`before.txt`, `before-lib.txt`): a changed block answered as the library
unchanged.

The new file passes under the three load recipes (54 of 54 with the related tests, each).
`scripts/families.sh`: green.

The full Rust run on the final tree of step 2 (`scripts/test.sh`, measured 2026-12-23): 13 776
passed, 0 failed, 26 ignored, 36 binaries. It was 13 770 on the same code before the six new
tests were added.

### 7.5 The Scala port

`docs/measurements/077-s4/scaland.txt`. `sbt testFull` with the library of step 2: 820 tests,
164 failed, each with the load error quoted in question 5. A probe, run with the port's refusal
switched off for the probe only (the port's tree is unchanged):

| program | goal | the port | the Rust build |
|---|---|---|---|
| `rule anyB(?x: Bool) :- true` | `anyB(?x)` | one answer, `?x` has no value | `true`, `false` |
| `rule fillB(?x) :- SortDomain[T = Bool].fill(?x)` | `fillB(?x)` | loads; no answer | `true`, `false` |
| `Hue` with `hr`, `hg`, and a block `rule fill(hr) :- true`; `rule anyH(?x: Hue) :- true` | `anyH(?x)` | one answer, `?x` has no value | `hr` |

**Built after the answer to question 5 (way 1, 2026-12-23).** The port's loader reads the rules
of a block past: the refusal's five lines are removed (`Loader.scala`, `ImportPass.atItem`), and
the comment there says what the port does and why. The refusal's test is replaced
(`LoaderTest`, "proposal 077: scaland reads past the rules of a provision's `where` block"): the
library and a program with a block load with no error; a rule of the sort's own body answers
(the control); the block's rule made no relation; a column typed at the sort has one answer, and
its variable has no value.

- `sbt testFull`: 820 passed, 0 failed in the core (and 1 of 1, 49 of 51 with 2 skipped, in the
  two other parts).
- Back-out (the refusal put back for one run): the new test fails, with the library's load
  error.

With this, step 2 is finished.

### 7.6 Time

`docs/measurements/077-s4/bool-time.anthill`: sixteen typed `Bool` columns, 65 536 answers
pulled, a `Bool` given about 131 000 times. Both builds optimized alike (the test run's build),
five runs each, in seconds:

| goal | before step 2 | after step 2 |
|---|---|---|
| `none(?n)` (the load alone) | 0.58 to 0.87 | 0.58 to 0.60 |
| `last(?n)` (the search) | 1.38 to 1.41 | 1.40 to 1.44 |

No difference that the measurement can show.

### 7.7 Left for stage S5 (the text)

`docs/kernel-language.md` says of `Bool`'s domain "derived" (the listing with `Bool provides
SortDomain[T = Bool]`, and the paragraph after it). After step 2 it is written in the library,
and a `Bool` whose declaration writes none has none. The two sentences are shown to the user
with the text of S5.

## 8. Step 3 as built: `Int64`, `BigInt`, `Float` and `String` write their domains in the library

Built 2026-12-23 and 2026-12-24, after the answers to questions 1, 4 and 6. This section is
measured on the build that has the step, unless a sentence says otherwise. Its files are in
`docs/measurements/077-s4/`: `prims-step3.anthill` and `run-step3.sh` (213 queries),
`before-step3.txt`, `after-step3.txt`, `q6-fill-line.diff`, `prims-time.sh`, `prims-time.txt`,
`proof-column.anthill`, `proof-fill.anthill`.

The `fill` line of the four blocks changed once after the step was built, by question 6. 8.2 to
8.4 say what was measured with the first line, and 8.10 what changed with the second. 8.5 to
8.9 are of the step as it stands.

### 8.1 What changed

| file | change |
|---|---|
| `stdlib/anthill/prelude/int64.anthill`, `bigint.anthill`, `float.anthill`, `string.anthill` | each has its block. For `Int64`: `provides SortDomain[T = Int64] where rule fill(?x) :- is_int64(?x); rule check(?x) :- is_int64(?x) end` (two lines in the file). The `fill` line was `rule fill(?x) :- check(?x)` until question 6 |
| `stdlib/anthill/reflect/reflect.anthill` | the four tests, beside `nonvar` and `ground`: `operation is_int64(x: Term) -> Bool @[host_implemented]`, and `is_bigint`, `is_float`, `is_string` alike |
| `eval/reflect_builtins.rs`, `eval/builtins.rs`, `anthill-stl/anthill/reflect.anthill` | the host function of each test, for an operation body |
| `kb/fill_derive.rs` | the Rust code that gave each of the four types the kernel's type test as its `fill` is removed, with its kind of the table (`OuterTypeTest`). A primitive type that writes no domain has none, and the load says why |
| `kb/resolve.rs`, `kb/mod.rs` | what 8.3 builds: each test is also a builtin of the search, and the load has a rule for it in a proof |

Nothing in the loader knows the values of a primitive type now.

### 8.2 The full run on the step as first built

As first built, a test was a host operation only, and a goal `is_int64(?x)` called it through
the interpreter. `scripts/test.sh` on that tree (2026-12-23): 13 798 passed, **6 failed**, 26
ignored, 36 binaries. The six:

| test | what failed |
|---|---|
| `wi_dapcn_s35e_no_type_off_a_value_test`: `a_law_a_proof_uses_is_at_the_typers_types`, `a_laws_guard_passes_its_typed_relation_the_laws_type`, `a_generic_callees_law_is_at_the_callers_types` | finding B of 8.3 |
| `wi_dapcn_s35d_sort_with_no_constructors_test::its_fill_generates_nothing_and_tests_nothing` | the text of a waiting answer, which question 1 said would change (8.5, row 1) |
| `wi_v69ps_s3b6a_function_values_test::a_type_that_names_a_variable_waits` | a function value at an `Int64` column (8.5, row 3) |
| `wi_v69ps_s4_primitive_domains_test::a_block_in_int64_is_read_too` | step 2's own test of an `Int64` block, written when the library had none |

### 8.3 Two findings, and what is built for them

**Finding A, time.** One test of one value, called as a host operation from a goal, took about
30 µs. The kernel's test took about 4 µs. The table is in 8.4.

**Finding B, a proof at load.** The whole program (`proof-column.anthill`):

```anthill
namespace s4proof
  import anthill.prelude.{Int64}

  rule anyInt(?x: Int64) :- true

  operation needs(n: Int64) -> Int64 requires anyInt(n) = n
  operation calls(m: Int64) -> Int64 = needs(m)
end
```

Before stage S4 it loads. On the step as first built the same two operations, in a larger file,
were refused at load (2026-12-23): "expected precondition `anyInt(m)` provable at the call site,
got unsatisfied precondition". The back-outs [H] and [P] of 8.7 give that refusal again.

Why. `needs` requires `anyInt(n)`. At the call `needs(m)` the load proves `anyInt(m)`. `m` is a
parameter of `calls`: at load it has no value. The column of `anyInt` is typed `Int64`, so the
proof runs the test of `Int64` on `m`. For the kernel's test the load had a rule: a parameter
typechecked at `Int64` passes the test of `Int64`. For the library's test it had none, and the
test of a parameter is undecided in a proof.

**What is built.** Each of the four tests is also a builtin of the search, as `nonvar` and
`ground` are. A goal `is_int64(?x)` in a rule body is run by the search itself. The host
operation stays, for an operation body. With that:

- A test of a value does not call the interpreter. The time is back (8.4). A `fill` written by
  name stayed slower until question 6 changed its line (8.10).
- The load has the rule for the library's test that it had for the kernel's: in a proof made at
  load, an operand typechecked at `Int64` passes `is_int64`. The three tests of
  `wi_dapcn_s35e…` pass again, and `proof-column.anthill` loads. The rule answers for the test
  of one argument alone. The review of the code found that it also held of `is_int64(m,
  false)`, a goal that is a fault where it runs; it is repaired (back-out [A] of 8.7).

This stays inside way A of question 1 and way 1 of question 4. The library's text is as
approved (the `fill` line as question 6 has it), and the four tests are declared where question
4 put them. No type is passed when the
program runs: the builtin reads which kind of literal a value is, and the rule of the proof
compares types at load.

**What it costs.** The load checks the arguments of a goal on a plain operation against the
operation's parameter list. It leaves a goal on a builtin of the search to the builtin. So:

| goal | the test as a plain host operation (back-out [H] of 8.7) | the test as a builtin (as built) |
|---|---|---|
| `is_int64(3)` | holds | holds |
| `is_int64()` | refused at load: "expected 1 argument — the parameter list `anthill.reflect.is_int64` declares, got 0 arguments" | loads. Where the goal runs, the test names the fault ("`anthill.reflect.is_int64` takes one argument, the value it tests") and the goal is left waiting |

`nonvar` and `ground` are builtins of the search too, and the load does not check their goals
either, on the build before stage S4 too: `nonvar(1, 2)` loads and holds, and `nonvar()` loads
and fails. The four tests say the fault. Held by
`a_goal_that_gives_the_test_another_count_of_arguments_is_said`.

**Not taken.**

| way | why not |
|---|---|
| way C of question 1: take the four blocks back out until the rewrite of 060 is built | it has no finding at all. But the loader's own test for the four types stays in Rust until then, and question 1 was answered "A" |
| one rule for every domain: in a proof, `check` of a domain holds of an operand typechecked at the domain's type | it is the rule of the rewrite of 060 (a typechecked argument at a typed column runs no test), which `WI-20261221-KRBX3` builds |
| `nonvar` holds of a parameter in a proof | it is not true of a parameter typed `Term`, whose value may be a variable with no value |

### 8.4 Measured: answers and time

**Answers.** `run-step3.sh`, 213 queries, the build before stage S4 against the build with step
3 (`before-step3.txt`, `after-step3.txt`). 165 answer the same. 24 differ only in the text of
the waiting goal (8.5, row 1). 24 that waited have no answer now (8.5, row 2). The step as first
built and the step as built print the same, byte for byte.

**Time.** `prims-time.sh`: each query tests 100 000 values. Seconds of `anthill query`. All
builds are optimized alike (the test run's build). "Before S4" and "as built" are three runs on
a quiet machine (`prims-time.txt`, run 2, round 2). "As first built" is five runs of 2026-12-23.
"Step 3 as built" has `fill` written over `check`, the line before question 6. The times with
the line of today are in 8.10.

| query | what it tests | before S4 | step 3 as first built | step 3 as built |
|---|---|---|---|---|
| `lastNone(?n)` | nothing: the control | 0.89 to 0.91 | 0.87 to 0.89 | 0.91 to 0.92 |
| `lastCol(?n)` | a column typed `Int64` | 1.70 to 1.71 | 3.94 to 4.02 | 1.64 to 1.65 |
| `lastChk(?n)` | `SortDomain[T = Int64].check`, by name | 1.26 to 1.28 | 3.41 to 3.61 | 1.21 to 1.23 |
| `lastFill(?n)` | `SortDomain[T = Int64].fill`, by name | 1.26 to 1.29 | 4.08 to 4.12 | 1.74 to 1.76 |
| `lastWordNone(?n)` | nothing: the control for strings | 0.89 to 0.94 | 0.89 to 1.47 | 0.90 to 0.93 |
| `lastStr(?n)` | a column typed `String` | 1.74 to 1.78 | 4.04 to 5.30 | 1.72 to 1.74 |
| `lastListNone(?n)` | nothing: the control for lists | 0.74 to 0.75 | 0.72 to 0.74 | 0.77 to 0.79 |
| `lastList(?n)` | a column typed `List[Int64]`, lists of 40 numbers | 2.91 to 2.96 | 5.04 to 5.14 | 2.94 to 2.97 |

The time of one test of one value is the query's time less its control's, over 100 000:

| | before S4 | step 3 as first built | step 3 as built |
|---|---|---|---|
| a column typed `Int64` | 8.0 µs | 31 µs | 7.3 µs |
| `check` by name | 3.7 µs | 26 µs | 3.1 µs |
| `fill` by name | 3.7 µs | 32 µs | 8.4 µs |

### 8.5 What differs from before stage S4

| # | what | before S4 | now | held by |
|---|---|---|---|---|
| 1 | the text of a waiting answer, `fillInt(?x)` | `domain(?_, Int64)` | `is_int64(?_)` | `wi_dapcn_s35d…::its_fill_generates_nothing_and_tests_nothing`. Questions 1 and 6 said so |
| 2 | a value that is no literal and has a variable in it, at one of the four types: `fillInt(some(?y))`, `fillInt([?y])` | waits | no answer | `a_value_that_is_no_literal_is_refused_at_once` |
| 3 | a function value whose type has a variable in it, at a column typed `Int64` | waits | no answer | `wi_v69ps_s3b6a…::a_type_that_names_a_variable_waits` |
| 4 | a postcondition `not …` over the test of a parameter, in `proof … by derivation` | proved, and it is false | undecided | `a_contract_proof_does_not_decide_the_test_of_a_parameter` |

Two more rows stood here while `fill` was written over `check`: a `fill` by name took 8.4 µs
for one value where it took 3.7, and a precondition written over `fill` by name was refused at
load. Question 6 took both away (8.10).

**Rows 2 and 3 have one cause.** The kernel's test compared types, and waited on a value whose
type has a variable in it. The library's test reads which kind of literal a value is.
`some(?y)` is no literal, whatever `?y` becomes. So "no answer" is the answer that the wait
came to in the end.

**Row 4.** From the tests' program `CONTRACTS`:

```anthill
  rule chkInt(?x) :- SortDomain[T = Int64].check(?x)
  rule notChk(?x) :- not chkInt(?x)

  sort Box
    entity box(value: Int64)

    operation chkNot(x: Int64) -> Int64
      ensures notChk(result)
      = x
    proof chkNot.ensures by derivation end
  end
```

The postcondition says that the result is no `Int64`. The result is `x`, an `Int64`. On the
tree before stage S4 the proof was accepted (measured 2026-12-24, the same lines in a test
binary built from that tree). Such a proof keeps the parameter `x` as a constant that stands
for every input. The constant is no number, so the kernel's test failed of it, and `not` of a
failed goal holds. Now the failure of a test of that constant is undecided, and the proof is
not accepted. With that rule switched off (back-out [S] of 8.7) it is accepted again.

### 8.6 Measured, and not this step's

- **The load checks no goal on a builtin of the search against its parameter list.** It is
  so for `nonvar` and `ground` before stage S4 (8.3, "What it costs"). One rule for every
  builtin that is declared as an operation would refuse `is_int64()` and `nonvar(1, 2)` at
  load alike. It is not built in this step.
- **A test written as a value in a rule body is left waiting.** `rule r(1) :- is_int64(3) =
  true` leaves `eq(is_int64(3), true)` waiting. `nonvar(3) = true` does the same, on both
  builds. The goals `is_int64(3)` and `not is_int64("a")` answer. In an operation body the
  value form works: `operation intIn(x: Term) -> Bool = is_int64(x)`.
- **A true postcondition over a parameter is not proved.** `ensures rawInt(result)` over the
  body `x`, with `x: Int64` and `rule rawInt(?x) :- is_int64(?x)`: undecided. On the tree before
  stage S4 the same postcondition through `check` was not proved either ("not derivable").
- **A contract proof accepts `not …` over a parameter, for any relation of facts.** It is row
  4 of 8.5, and it is wider than the four types. Measured 2026-12-24
  (`docs/measurements/077-s4/contract-not.anthill`, with its table of verdicts): with `rule
  isRed(red) :- true` and `rule notRed(?c) :- not isRed(?c)`, the postcondition `ensures
  notRed(result)` of `operation plainNotC(c: Colour) -> Colour = c` is accepted, and the input
  `red` refutes it. The same holds over the domain of `Bool` and of a sort with constructors,
  by `check` and by a typed column. The open ticket `WI-20261024-S2HQX` is about it. Step 3
  repairs it for the four tests alone, because they are builtins of the search.

### 8.7 The tests, and what each back-out fails

`rustland/anthill-core/tests/include/wi_v69ps_s4_primitive_domains_test.rs` has 15 tests: five
of step 2 and ten of step 3. Each drives the search or the load and compares the answers.

A back-out takes one change out of one build and runs 85 tests: that file and seven files of
older tests of domains. With nothing taken out the 85 pass. After each run the changed file was
restored, and compared with its copy by sha256. There are fourteen: [A] was added with the
repair of the review (8.8), and [F] with question 6. All fourteen were run again on the tree
with the new `fill` line (measured 2026-12-24), and the table has those numbers.

| back-out | what is taken out | tests that fail, of 85 |
|---|---|---|
| [J] | the load reads the block of a primitive type | 26 |
| [T] | the typer takes a primitive type's written domain to hold every value of the type | 4 |
| [D] | the reason that is recorded for a primitive type that writes no domain | 2 |
| [H] | the four tests as builtins of the search: a goal runs the host operation | 8 |
| [P] | in a proof, a parameter typechecked at the type passes the type's test | 5 |
| [F] | the `fill` line of question 6: with it out, `Int64`'s block has `rule fill(?x) :- check(?x)` again | 4 |
| [Y] | that rule reads the parameter's type: without it, a parameter of any type passes | 2 |
| [A] | that rule reads the goal's count of arguments: without it, `is_int64(m, false)` holds of a parameter `m: Int64` | 1 |
| [U] | the test waits on a variable with no value: without it, the test fails there | 8 |
| [C] | the fault for another count of arguments: without it, the goal fails | 1 |
| [E] | the test evaluates an operand that is a call | 1 |
| [V] | the test refuses a value that is no literal at once: without it, it waits as the kernel's did | 1 |
| [K] | the four host operations | 1 |
| [S] | in a contract proof, the test's failure over a parameter is undecided | 1 |

Every back-out fails a test. The names of the tests are in the header of the test file, and
each test says at its place which back-outs fail it and what it answered.

Under [H] every answer is the same as built. What the builtins change is the time (8.4), the
proofs made at load (8.3), the refusal of 8.3, "What it costs", and the text of a waiting
`fill` (`eq(is_int64(?), true)` for `is_int64(?)`).

[U] failed one test while `fill` was written over `check`: a `fill` reached the test only after
`check` had waited for a value. With the line of today the test's own wait is what makes a
`fill` wait, and eight tests hold it.

### 8.8 The checks on the step as it stands

Measured 2026-12-24, on the tree with the repair of the review and the `fill` line of question
6 in it.

| check | result |
|---|---|
| the full run, `scripts/test.sh` | 13 813 passed, 0 failed, 26 ignored, 36 binaries |
| the 85 tests of 8.7, the load as the product makes it | 85 passed |
| the 85 tests, the library and the program in one load (`ANTHILL_TEST_FRESH_LOAD=1`) | 85 passed |
| the 85 tests, two loads with no copy (`ANTHILL_TEST_TWO_STEP_LOAD=1`) | 85 passed |
| the generated programs, `scripts/families.sh` | passed; no verdict file changed |
| the Scala port, `sbt testFull` | 820 passed, 0 failed |

The full run before stage S4 was 13 798 passed. The 15 more are the tests of 8.7. Two earlier
full runs of the step, before the review's repair and after it, were 13 812 passed and 0 failed
each, with `fill` written over `check`.

The review of the code (`/code-review`, high) found one defect to repair. The rule of 8.3 for
a proof made at load did not read how many arguments the goal has, so it held of
`is_int64(m, false)` over a parameter `m: Int64`, a goal that is a fault where it runs. It is
repaired: the rule answers for the test of one argument alone. A test has the case (`rawTwo`),
and back-out [A] of 8.7 fails it. With the repair [P] refuses twelve calls of that test's
program and [H] eleven. A second review, of the change that question 6 made, found nothing
important.

### 8.9 Left for stage S5 (the text)

Six places say that the kernel builds the domain of an infinite primitive type, or that its
`check` is the clause its `fill` is. After step 3 the library writes the domain, and after
question 6 each member has its own line. They are shown to the user with the text of S5.

| file | line | text of today |
|---|---|---|
| `docs/kernel-language.md` | 3315 | "(`Int64`, `BigInt`, `Float`, `String`) is infinite, and its `fill` is the conformance check, waiting while its value is unbound." |
| `docs/kernel-language.md` | 3387 | "An infinite primitive's `check` is the conformance check its `fill` is." |
| `docs/kernel-language.md` | 3459 | "The kernel builds them: a typed column's guard, a query's typed variable's, and the `fill` of an infinite primitive." |
| `docs/proposals/077-rule-members-and-domain-provisions.md` | 127 | "`Int64`'s body gains `provides SortDomain[T = Int64] where rule fill(?x) :- domain(?x, Int64) end`" |
| `docs/proposals/077-rule-members-and-domain-provisions.md` | 442 | "an infinite primitive's `fill` … the same clause, through the provision written in stdlib source (§1); `check` is the same clause" |
| `docs/proposals/077-rule-members-and-domain-provisions.md` | 444 | "the residual `domain(?_, Int64)` … the waiting clause's body (`nonvar(?_), checkCase(?_)`, as measured above), or a primitive's outer-type test" |

### 8.10 After question 6: `fill` is written over the type's test

Question 6 is answered with way 1 (the user, 2026-12-24). In each of the four blocks the `fill`
line calls the type's test, where it called `check`:

```anthill
  provides SortDomain[T = Int64] where
    rule fill(?x) :- is_int64(?x)
    rule check(?x) :- is_int64(?x)
  end
```

Measured 2026-12-24. "With `fill` over `check`" is the build of step 3 before the answer, and
"as it stands" is a build of the tree with the new line. Both are optimized alike.

| | with `fill` over `check` | as it stands |
|---|---|---|
| the 213 queries of 8.4 | | 195 print the same; 18 differ only in the text of a waiting answer (`q6-fill-line.diff`) |
| the text of a waiting answer, `fillInt(?x)` | `nonvar(?_), check#SortDomain(?_)` | `is_int64(?_)` |
| `proof-fill.anthill`, a precondition written over `fill` by name | refused at load | loads |
| `fill` by name, one value that is there | 8.4 µs | 3.3 to 3.5 µs |
| `fill` by name, written before its value comes | 11.1 µs | 4.1 µs |
| `check` by name, one value | 3.1 µs | 2.9 to 3.0 µs |
| a column typed `Int64`, one value | 7.3 µs | 7.0 µs |

Before stage S4 a `fill` by name took 3.7 to 3.8 µs for one value (`prims-time.txt`, runs 2 and
4). The times of the new line are in runs 4 and 5 of that file.

**Places the 213 queries do not reach.** `q6-contexts.anthill` has 21 more queries: a `fill`
under `not`, the same variable filled twice, a `fill` through another variable, in
alternatives, in a quantifier, and inside a value that comes later. The two builds answer all
21 the same. Six print the other text for a waiting answer.

**What changed besides the four lines.**

- `int64s_block_is_the_test_that_answers` edits the two lines of the block apart. With `check`
  written over `?x <=> 7`, `fill` still takes `3`: each member is its own line now.
- A new test, `a_precondition_over_fill_by_name_is_proved_of_a_typed_parameter`, loads the
  program of `proof-fill.anthill`. Its control is a library with the line before question 6,
  which refuses the call.
- `wi_dapcn_s35d…::its_fill_generates_nothing_and_tests_nothing` holds the new text of a waiting
  answer.
- Back-out [F] of 8.7 puts the line before question 6 back into `int64.anthill`. Four tests
  fail.

When the rewrite of 060 is built, the same line becomes `rule fill(?x) :- true`, as question 1
said.

## 9. Step 4 as measured: who reads the table of domains

Read 2026-12-24 from the code of the tree with step 3 in it, and counted with `grep`. One claim
is measured by a run (9.3). No code is changed. The files of 9.3 are in
`docs/measurements/077-s4/`: `step4-evidence.anthill`, `step4-made-clauses.txt`.

"The build of the rewrite" is the ticket `WI-20261221-KRBX3`, and a stage named in this section
is a stage of that ticket.

### 9.1 The count

24 lines in 10 files read the table. Section 3 said 23. Counted again on the tree before stage
S4, the lines are 24 there too. Each line asks one of seven things.

| what the line asks of the table | lines | where | when it is asked | with the build of the rewrite |
|---|---|---|---|---|
| which relation answers `fill` or `check` at a provider, and how its goal is built | 1 | `resolve.rs`: `lower_apply_domain` | while the program runs | stays. A `fill` goal and the check of `narrow` are answered there |
| is this relation a `fill`, or a case of a `check`, that the load made from constructors | 2 | `kb/mod.rs`: `is_derived_fill_relation`, `is_derived_check_case_relation` | while the program runs | stay. Three places of the search ask: for the order of the clauses, for the size of a round, and for the clause's own read of its provider |
| is this clause one of a domain's own | 1 | `typing/rules.rs`: `own_fill_kind` | at load | goes. It has two callers. One is the pass that puts a test and a `fill` at a typed column (stage S4). The other is the pass that gives a column with no written type the type found in the body (stage S3.2) |
| the relations of a block that has conditions | 1 | `typing/block_members.rs`: `conditional_blocks` | at load | stays |
| has the sort a domain | 5 | `typing/rules.rs`: `domain_made_at_the_call`, `bound_is_fillable`, a debug assertion in `ground_domain_dictionary`. `typing/provides_index.rs`: `spec_has_any_providers`. `typing/relation.rs`: `sort_domain_route` | at load. `bound_is_fillable` is asked while the program runs too, by the goal `__has_domain` | stay |
| the layout of the sort's provider: its parameters, its conditions and where they start, the sort's own type | 9 | `resolve.rs`: `provider_type`, `domain_evidence_of_type`. `typing/fact_goals.rs`: `dictionary_named_type`. `typing/rules.rs`: `made_domain_view`, `made_domain_conditions`, `domain_dictionary_over`, `bound_is_fillable`. `typing/requires.rs`: `provision_layout_key`. `typing/relation.rs`: `sort_domain_route` | the first three while the program runs, the other six at load | `dictionary_named_type` goes (stage S2). It reads a type off the provider that a citation passed, for a goal over typed facts and for a clause's type variable, and 060 §4 decides both at load. The other eight stay |
| of which kind the domain is | 5 | `resolve.rs`: `reads_whole_type`. `typing/rules.rs`: `type_test_type`. `typing/effects.rs`: `effect_leaves_a_parameter_open`. `typing/trusted_columns.rs`: `construction_conforms`, `domain_holds_every_value` | `reads_whole_type` while the program runs, the other four at load | the two of `trusted_columns.rs` go, with the mark of a trusted call (stages S3.2 and S4). The other three stay |

So the build of the rewrite removes 4 of the 24 lines. The other 20 are moved whichever is built
first.

By the steps of this plan: step 5 moves the first four rows of the table, 5 lines. Step 6 moves
its last three rows, 19 lines.

### 9.2 Beside the 24 lines

- Two functions in the file that makes the domains answer other code. `is_typer_only_sort` is
  asked in twelve places, three of the search and nine of the typer. `tests_the_whole_type` is
  asked in one place of the typer. Both ask of which kind a domain is. Two of the three places
  of the search are in the goals of a typed column, which go in stage S4. The others stay.
- The table has a second map, `fill_relations`, from a relation back to its sort. Its three
  readers are counted above: `own_fill_kind` and the two `is_derived_…`.
- The code that makes the domains reads the table in nine lines (`fill_derive.rs`; the two
  functions above are among them), the load in one (`load.rs`), and the check of the layout in
  one (`sort_domain_derive.rs`, 77 lines, which step 6 deletes). Two lines copy the table
  (`deep_clone.rs`, `layer.rs`).
- Six test files ask the table itself, through `has_sort_domain` or
  `sort_domain_decline_reason`.

### 9.3 Measured: where a type is handed in place of a provider

Section 5 left this count to step 4, and its sentence was wrong.

- **Section 5 says (word for word):** "Read from `lower_apply_domain`, not counted: the type
  comes from the goal of a typed column."
- **Measured:** the goals of a typed column hand a provider that the load built. A type is handed
  by the `fill` and the `check` that the load makes from a sort's constructors, at each field
  whose type has no parameter of the sort in it.
- **Why it matters:** stage S4 of the build of the rewrite removes the goals of a typed column.
  It does not remove the clauses that the load makes. So a provider is still built from a type
  while the program runs after that stage, unless step 5 of this plan is built.

`step4-evidence.anthill`, its sorts and its one rule that is read here:

```anthill
  sort Colour
    entity red
    entity green
  end
  sort Box
    entity box(value: Int64)
  end
  sort Pair[A]
    entity pair(a: A, b: Colour)
  end
  sort Chain
    entity stop
    entity link(c: Colour, rest: Chain)
  end
  sort Outer[A]
    entity outer(inner: Pair[A = A], many: List[T = Colour])
  end
  sort WBox
    entity wbox(value: Int64)
    provides SortDomain[T = WBox] where
      rule fill(wbox(value: ?v)) :- SortDomain[T = Int64].fill(?v)
    end
  end

  rule anyBox(?b: Box) :- true
```

What each clause hands to the `fill` of a field, read off the clauses that the CLI prints
(`query --mode functor`; the build of this tree, 2026-12-24):

| clause | field | what it hands |
|---|---|---|
| the `fill` that the load makes for `Box` | `value: Int64` | the type `Int64` |
| the `fill` that the load makes for `Pair[A]` | `a: A` | a part of the provider that the clause was handed |
| | `b: Colour` | the type `Colour` |
| the `fill` that the load makes for `Chain` | `c: Colour` | the type `Colour` |
| | `rest: Chain` | the type `Chain` |
| the `fill` that the load makes for `Outer[A]` | `inner: Pair[A]` | a provider built at load, over a part of the provider that the clause was handed |
| | `many: List[Colour]` | the type `List[Colour]` |
| the `fill` that `WBox` writes in its block | `value: Int64` | a provider of `Int64` built at load |
| the typed column of `anyBox` | | a provider of `Box` built at load |

The `check` of each sort hands what its `fill` hands (printed for `Box` and for `WBox`).

`Box` and `WBox` differ in one thing: `WBox` writes its domain. So a clause written in a block
gets its provider at load, and the same clause made by the load gets the type. Step 5 makes the
second as the first is written.

Counted over the standard library (`step4-made-clauses.txt`; a temporary test binary, removed
after the run):

| | `fill` | `check` |
|---|---|---|
| clauses that the load makes from constructors | 139 | 141 |
| field goals that hand the field's type | 179 | 179 |
| field goals that hand a part of the provider that the clause was handed | 9 | 9 |
| field goals that hand a provider built at load | 3 | 3 |
| field goals that hand the provider that the clause was handed, at the sort's own type | 3 | 3 |

The 141 are the 139 and the two cases copied from the `fill` that `Bool` writes. So 179 of 194
field goals hand a type. For each of them the search builds the provider from the type while the
program runs, one level of the type at a time, and reads the table for the layout
(`domain_evidence_of_type`).

Two more places hand a type in place of a provider. They are read from the code, and not counted
by a run:

- A goal of a typed column for which no provider was passed and none was built: the search takes
  the column's type. It goes with the goals of a typed column, in stage S4.
- A call by name at a type that has no domain passes the type itself (the record of 2026-12-19:
  "A call by name at a type with no domain still passes the type itself"). And a goal
  `SortDomain[T = T]` written in a rule of a sort, at the sort's own parameter `T`, asks while
  the program runs whether what the call passed has a domain (the goal `__has_domain`). No stage
  of either ticket names these two. They are named here so that they are not lost, and they are
  not asked now.

## 10. Step 5 as measured, before it is built

Measured 2026-12-24 on the tree with step 3 in it (`rustland/target/077-s4-anthill-q6`,
optimized). No code is changed. The files are in `docs/measurements/077-s4/`:
`step5-load-gen.py`, `step5-load-time.txt`, `step5-shapes.anthill`,
`step5-typed-rule-in-block.anthill`, `step5-nested-goal-refused.txt`.

### 10.1 The time of a load

Two programs with the same 78 sorts. In `made` no sort writes a domain, so the load makes 139
`fill` clauses with 190 field goals: about what it makes for the standard library (139 clauses,
194 field goals). In `written` each sort writes the same `fill` in a `SortDomain` block. The
control: four goals answer the same on both, and a fifth is refused the same on both.

| | `made` | `written` | difference |
|---|---|---|---|
| the whole command `anthill load`, by the clock (30 runs: least, quartile, median) | 756, 766, 776 ms | 768, 789, 803 ms | 13 to 26 ms |
| the typer (`type_check_sorts`; 30 runs) | 105.5, 108.4, 110.8 ms | 109.4, 111.8, 114.7 ms | 3.5 to 3.9 ms |
| the typer, the lower half of 50 more runs | 112.5 to 118.3 ms | 115.7 to 124.3 ms | 3.2 to 6.0 ms |
| reading the items of the program, and the scan of its names | 4.0 to 4.3 ms | 11.5 to 11.8 ms | 7.5 to 7.6 ms |
| the phase that makes the domains (`derive_sort_domains`) | 1.9 to 2.2 ms | 1.0 to 1.2 ms | 0.9 to 1.0 ms faster |

The machine was not quiet: one run in five was far slower than the others, so each number is
taken from many runs made in turn, and two earlier runs of 15 and of 40 gave the typer -2.5 ms
and +11.7 ms. The 7.5 ms are for the 295 more lines of text, which a load that writes the
clauses itself does not read. What is left for step 5 as the plan has it is the typer's 3 to 6
ms: about 1% of the load of the library with an empty program (550 to 570 ms for the whole
command).

Not measured: a block with conditions, which 15 of the library's 194 field goals need, and the
time that the compiler takes to generate the rules itself, as it does today.

### 10.2 A made clause beside a block's clause, as the typer leaves it

`step5-shapes.anthill`: `MPair[A]` writes no domain, and `WPair[A]` writes the same domain in
a block (`rule fill(wpair(a: ?a, b: ?b)) :- SortDomain[T = A].fill(?a), SortDomain[T =
Colour].fill(?b)`). Printed by the CLI (`query --mode functor`):

```text
__fill(mpair(a: ?#2, b: ?#1)) :-
    find_dictionary(SortDomain, SortDomain, mpair(a: ?#2, b: ?#1), out: ?#0),
    apply_domain(__domain_sub(?#0, 0), ?#2),
    apply_domain(Colour, ?#1)
fill#SortDomain(wpair(a: ?#1, b: ?#0)) :-
    find_dictionary(SortDomain, SortDomain, wpair(a: ?#1, b: ?#0), out: ?#2),
    apply_domain(__domain_sub(?#2, 0), ?#1),
    apply_domain(Dictionary(impl: Colour), ?#0)
```

The two differ in the last goal: the type `Colour`, and a provider of `Colour` built at load.
At the field `a: A` both hand the same part of the provider that the clause was handed. The
two clauses of a list (`MList[A]`, `WList[A]`) hand the same at both fields. The `check`
clauses follow their `fill`. So the typer's pass over a block (`typing/block_members.rs`)
writes what the load makes: its own text says so ("this pass writes the block's clause the same
way").

One thing follows for the plan. Section 3 and step 5 say that `__domain_sub` goes in step 5. It
is not a second way beside a block's: both clauses use it for a part of the provider that the
clause was handed. So step 5 does not remove it. 077 §6 lists it among what goes. When and how
it goes is planned with step 6, and asked then.

### 10.3 A wrong answer on today's build

`step5-typed-rule-in-block.anthill`. Three sorts hold the same value, a pair over the sort's
parameter and a list of colours. `MOuter[A]` writes no domain. `WOuter[A]` writes its domain in
a `SortDomain` block, and fills the pair through a typed rule of the sort. `POuter[A]` writes
the same body in the block of another spec, `Pick`:

```anthill
  sort WOuter[A]
    entity wouter(inner: MPair[A = A], many: List[T = Colour])
    rule anyInner(?x: MPair[A = A]) :- true
    provides SortDomain[T = WOuter[A = A]] :- SortDomain[T = A] where
      rule fill(wouter(inner: ?i, many: ?m)) :- anyInner(?i), SortDomain[T = List[T = Colour]].fill(?m)
    end
  end

  rule anyMO(?x: MOuter[A = Bool]) :- true
  rule anyWO(?x: WOuter[A = Bool]) :- true
  rule pickB(?x) :- Pick[T = POuter[A = Bool]].pick(?x)
```

The file loads with no error.

| goal | answers |
|---|---|
| `anyMO(mouter(inner: mpair(a: true, b: red), many: []))` | `true` |
| `anyWO(wouter(inner: mpair(a: true, b: red), many: []))` | no solutions. **Wrong** |
| `pickB(pouter(inner: mpair(a: true, b: red), many: []))` | `true` |
| `anyMO(mouter(inner: ?i, many: []))` | 4 answers |
| `anyWO(wouter(inner: ?i, many: []))` | no solutions, "search truncated at --max-depth". **Wrong** |
| `pickB(pouter(inner: ?i, many: []))` | the same 4 answers |
| `WOuter[A = Bool].anyInner(?i)` | the same 4 answers |

So `anyInner` answers when it is called by name, and when another spec's block calls it. It
answers nothing when the `SortDomain` block of its own sort calls it. The build made before
stage S4 answers the same, so this stage did not bring it.

**The cause** is read from the code, and not measured by a run. A goal at `fill` reaches a
block through `resolve.rs` `fill_goal`. Its arm for a written domain hands the whole provider
of `WOuter[Bool]` to every `SortDomain` read of the clause. The read of this clause is the one
that `anyInner` needs, at `A`: it must get the part of that provider held for `A`. The block of
another spec is reached through `apply_member`, which hands each read what the load laid out
for it (`typing::route_member_reads`). 077 §6 lists this arm among what goes, and step 5
removes it. The file is the test of that part of step 5: it fails when the step is backed out.

No ticket is asked for it: the repair is inside step 5.

### 10.4 What a program cannot write today

`step5-nested-goal-refused.txt`, each program with its refusal word for word.

| what the program writes, in `sort W[A]` with the field `inner: MPair[A]` | the load |
|---|---|
| in the block: `rule fill(w1(inner: ?i)) :- SortDomain[T = MPair[A = A]].fill(?i)` | refused: "a sort's type bracket on `anthill.reflect.SortDomain.fill` in a rule body is not read" |
| the block's condition at that type: `:- SortDomain[T = MPair[A = A]]` | refused: "is not `SortDomain` at one of `W2`'s parameters" |
| in a rule of the sort: `SortDomain[T = MPair[A = A]].check(?x)` | refused, as the first |
| in a rule of the sort: `SortDomain[T = MPair[A = A]].fill(?x)` | refused, as the first |
| the control: a block with `SortDomain[T = A].fill(?a)` and `SortDomain[T = List[T = Colour]].fill(?m)` | loads |

So a `fill` or a `check` goal is read at a parameter of its sort and at a type with no
parameter, and at no other type. The one way left to fill such a field in a block is a typed
rule of the sort, and that is the program of 10.3.

Section 2.1 and question 2 say that a domain written as a provision, "parameterised included",
is built since stage S2. That holds for a field at a parameter and for a field at a type with
no parameter. It does not hold for a field at a type over a parameter.

### 10.5 What follows for step 5

Question 8 (section 6) keeps step 5 as the plan has it; its second way is withdrawn
(2026-12-24). Parts of step 5 in the build, read from the code:

1. **A goal at `fill` or `check` is answered as a goal at any spec's rule member is.** `fill`
   and `check` are filed in the table of rule members for every sort whose domain runs clauses,
   and the search hands each read of a clause what the load laid out for it. `fill_goal` and its
   two arms go. The test is the program of 10.3.
2. **A made clause hands a provider built at load at each field whose type has no parameter.**
   After it, no clause that the load makes hands a type, and the count of 9.3 (179 of 194) is 0.
3. **The three questions that the search asks of the second map** (9.1, row 2: the order of the
   clauses, the size of a round, the clause's own read) are answered from the table of rule
   members and the clauses. `fill_relations` goes, and `own_fill_kind` reads the table of rule
   members.

Points 1 and 2 are built (section 11). Point 3 is moved to step 6 (11.2). The load is not
slower (11.7).

## 11. Step 5 as built

Built 2026-12-24 and 2026-12-25, after the answers to questions 8 and 9. This section is
measured on the build that has the step, unless a sentence says otherwise. "Before the step" is
the build with step 3 in it. The files are in `docs/measurements/077-s4/step5-built/`: twelve
programs, `run.sh` with `before.txt` and `after.txt` (the answers of the two builds),
`made-clauses.txt`, `load-time.py` with `load-time.txt`.

### 11.1 What is built

| part | what it does | where |
|---|---|---|
| 1. The rule of question 9 | In the `where` block of a provision, a `SortDomain` goal may be written at a type that has a type parameter of the sort inside: `SortDomain[MPair[E]].fill(?i)`. The provision must have the condition `SortDomain[E]`. The provider of `MPair[E]` is put together in the clause, from the provider that the condition gives for `E` | `kb/typing/block_members.rs` |
| 2. One way from a goal to its rules | A goal at `fill` or `check` of `SortDomain` finds its rules as a goal at a rule of any other spec does. `fill` and `check` of every sort that has rules for them are kept in the table of rule members. Each clause is handed what the load laid out for it. The search's own way for `SortDomain` is removed | `kb/mod.rs`, `kb/typing/block_members.rs`, `kb/resolve.rs` |
| 3. The compiler writes what a program could write | For a sort that writes no `SortDomain`, the compiler makes one `fill` rule for each constructor. Its body has one goal for each field: `SortDomain[F].fill(?v)`, at the field's type `F`. The typer then reads these rules as it reads the rules of a `where` block. The code that built them in another form, apart from the typer, is removed | `kb/fill_derive.rs` |
| 4. One way to make `check` | The `check` rules of such a sort are copies of its `fill` rules, as they are for a sort that writes its `fill`. The code that made them from the constructors a second time is removed | `kb/fill_derive.rs` |

The example of question 8. For

```anthill
sort MPair[E]
  entity mpair(first: E, second: Colour)
end
```

the compiler adds what this part says:

```anthill
provides SortDomain[MPair[E]] :- SortDomain[E] where
  rule fill(mpair(?x, ?y)) :- SortDomain[E].fill(?x), SortDomain[Colour].fill(?y)
end
```

### 11.2 Not built in step 5

| what | why | where it goes |
|---|---|---|
| The second map of the table of domains (`fill_relations`) and the typer's `own_fill_kind`. Section 4 and 10.5 (point 3) said that step 5 removes them | Both answer one question: is this rule one of a domain's own, and did the compiler make it. Step 5 keeps the table of domains, so the question is still answered from it. A program that is loaded with no standard library has domains too, for a sort whose constructors have no field, and there is no `SortDomain` there to keep the rules under | step 6, with the table |
| The search still knows which `fill` rules the compiler made. It treats them in its own way in two things: the order of the clauses, and what counts for the size of a value | It keeps every answer of a sort that writes no `SortDomain` where it was. It is question 10 | step 6: question 10 is answered, way 1, by the rule that proposal 076 decided |
| `__domain_sub` | 10.2: a clause of a block uses it too | step 6 |
| The goal of question 9 in a rule that is not in a `where` block | Step 5 does not need it: what the compiler adds is always a `where` block. Question 9 decided its rule too ("or by a requirement that the rule writes"). The load refuses the goal and says where such a goal is read | 11.8 |

### 11.3 No rule that the compiler makes hands a type

The count of 9.3 again, over the standard library (`made-clauses.txt`; a temporary test binary,
removed after the run):

| what a field goal is handed | before the step | with the step |
|---|---|---|
| the field's type | 179 | 0 |
| a provider that is built once, when the program is loaded | 0 | 179 |
| a provider put together in the clause, over a part of the provider that the clause was handed | 3 | 3 |
| a part of the provider that the clause was handed | 9 | 9 |
| the provider that the clause was handed, at the sort's own type | 3 | 3 |

The numbers are of the `fill` rules, 139 of them. The `check` rules, 141, have the same numbers.
So for these rules the search builds no provider from a type while the program runs. The two
other places that hand a type (the end of 9.3) are not changed.

### 11.4 The answers

**No answer of a sort that writes no `SortDomain` moves.**

- The 213 queries of step 3 (`run-step3.sh`). One line differs: the text of the goals that are
  left over in the one answer of `chkList(?l)` that is not decided.
- `made.anthill`, seven goals over five sorts: one with no parameter, one that holds itself, one
  with a parameter, one that holds itself over its parameter, one whose field is a pair over its
  parameter.
- `fields-over-a-parameter.anthill`, eleven goals over eight sorts: a field that is a tuple over
  the parameter, a function over it, a function with an effect over it, a list of tuples, and
  two sorts that hold each other.
- `function-with-effect.anthill` and `no-standard-library.anthill`.

**What moves**, each in a program that writes its `SortDomain`:

| program | what it writes | before the step | with the step |
|---|---|---|---|
| `typed-rule-in-block` (the program of 10.3) | the `fill` rule of a `where` block calls a typed rule of its sort, `anyInner(?i)` | loads. `writtenInner(?i)` and `isWO(?n)` have no answer: wrong | `writtenInner(?i)` gives the four pairs, and `isWO(?n)` gives 1 and 3 |
| `line-with-condition` | `rule fill(lbox(?v)) :- anyE(?v)` in the sort, and the line `provides SortDomain[LBox[E]] :- SortDomain[E]` | loads. `anyLB(?x)` gives one answer that is not decided | `anyLB(?x)` gives `lbox(v: red)` and `lbox(v: green)` |
| `block-with-check` | a `where` block that writes `fill` and `check`, each over `anyE` | loads. `anyWB(?x)` has no answer | `anyWB(?x)` gives the two boxes |
| `line-no-condition` | the line of `line-with-condition` with the condition left out | loads. The answers are not decided | refused at load, once: "expected a condition `SortDomain[T = E]` on `LBox`'s provision of `SortDomain` … write `:- SortDomain[T = E]` on the provision" |
| `block-no-condition` | the block with the condition left out | loads. No answer | refused at load, once, in the same words |
| `unwritten-parameter` | a goal at `Duo[A = Bool]`, where `Duo` has a second parameter that the type does not write | refused at load | loads (11.5, finding 1) |

The first three are one fault, the cause of 10.3: a clause of a written `SortDomain` was handed
the provider of its own sort where it needed the provider of the sort's parameter. The two
programs with the condition left out could never answer: `anyE` needs the `SortDomain` of `E`,
and the provision does not ask for it. They now get the refusal that the block of any other
spec gets.

### 11.5 Findings

**Finding 1. A goal at a type that leaves a parameter unwritten.** `unwritten-parameter.anthill`:

```anthill
sort Duo
  sort A = ?
  sort B = ?
  entity duo(first: A, second: B)
end

sort Holder
  entity holder(d: Duo[A = Bool])
end
```

The compiler's `fill` rule for `Holder` has the goal `SortDomain[Duo[A = Bool]].fill(?d)`.
Before the step a program could not write that goal: it was refused as "a sort's type bracket …
is not read". No decision stands behind that refusal. It is a limit of the build, of the kind
that question 9 found. With the step the goal is read, in the compiler's rule and in a
program's. It answers what the field answered before (kernel-language §5.3: "A condition at a
type nothing fixes holds for a bound value, at some type, and binds nothing"): `duo(true, 3)` is
a value of it, `duo(3, 3)` is not, and a variable with no value gets `duo(first: true, …)` and
`duo(first: false, …)`, each not decided in its second field.

The same reading covers a type written with no type argument at all, where every parameter is
unwritten: `SortDomain[List].check(?v)` holds of a list of any elements, and
`SortDomain[List].fill(?l)` gives the empty list and then lists whose elements are not decided.
Before the step the load refused these goals too. The review of the step found that they load
now, and a test holds their answers. One difference is left, and is not decided: a FIELD of such
a type (`entity bad(l: List)`) still gives its sort no domain ("names a parameterised sort with
no type arguments", from WI-743), so the compiler writes no such goal.

**The difference that is left, looked at 2026-12-25.** The files are in
`docs/measurements/077-s4/bare-field/` (`run.sh`; `answers.txt` is the build of today).
`field-with-no-type-argument.anthill`, whole:

```anthill
namespace q13
  import anthill.prelude.{Bool, Int64, List}
  import anthill.reflect.{SortDomain}

  sort Bag
    entity bag(l: List)
  end

  rule anyBag(?b: Bag) :- true

  fact cand(1, bag([true]))
  fact cand(2, bag([3]))
  fact cand(3, 7)
  rule isBag(?n) :- cand(?n, ?v), anyBag(?v)
end
```

| | the build of today | the experiment (below) |
|---|---|---|
| the load | loads, with no message | the same |
| `anyBag(?b)` | one answer: `?b` has no value, and the answer is not decided | `bag(l: nil)`, then `bag(l: [?_])`, `bag(l: [?_, ?_])`, …, each not decided in its elements |
| `isBag(?n)` | 1 and 2: a `bag` of a list passes, 7 does not | the same |
| the goal `SortDomain[List].fill(?l)` written by a program, `rule byHand(bag(?l)) :- SortDomain[List].fill(?l)` (`goal-with-no-type-argument.anthill`) | `bag(l: nil)`, then `bag(l: [?_])`, …, each not decided in its elements | the same |
| `entity one(d: Duo[A = Bool])` over `sort Duo[A, B]`: one of two written | `one(d: duo(first: true, second: ?_))` and the same with `false`, each not decided in `second` | the same |
| `entity none(d: Duo)`: none written | one answer, no value, not decided | `none(d: duo(first: ?_, second: ?_))`, not decided in both |

So `Bag` has no `SortDomain` today. The compiler makes none for a sort with a field written with
no type argument. The reason it gives is from a design that is gone: WI-743 kept one relation for
every type, and a type with a part not written made a goal there give types in place of values.

**It needs no question about the language.** (Corrected the same day, under "The user's two
questions" below: the record of 2026-12-21 says when a type gets its provision.) Proposal 077,
open question 9, decided 2026-11-27
and restated with the rewrite of 060: every type has a `SortDomain` provision. "What needs a
provision at every type is this: the goals that the translation adds read a `SortDomain`", and
"nothing asks, while the program runs, whether a type has a domain". So `Bag` gets one. Its
field goal is the goal that a program may write since step 5, `SortDomain[List].fill(?l)`.

**The experiment** (`experiment.txt`; measured 2026-12-25, built nowhere). With that one refusal
taken out of the compiler, `Bag` has a domain, and it answers as the goal written by hand does:
the third column of the table. The edit was behind a temporary switch in an unoptimized build of
the command line, and is taken out again: the source is as committed.

**Why it is not built in stage S4.** `Bag` is one of several kinds of type that have no
`SortDomain` today, and two tests of stage S3 use this very sort as their type with no domain
(`wi_dapcn_s33_column_domain_test`: `a_concrete_type_with_no_domain_passes_the_type_itself` and
`an_operations_ground_part_with_no_domain_passes_the_type_itself`). What those two tests hold, a
call that passes the type itself, is removed by the same decision (the user, 2026-12-19: "We
should not have runtime check for existence of SortDomain"). To give `Bag` a domain now would
mean to move the two tests to another type with no domain, for a path that is to be deleted.

The kinds, each measured 2026-12-25 with a `SortDomain` goal written at it, which the load
refuses with the kind as its reason (`no-domain-*.anthill`, in `answers.txt`):

| kind, as the refusal names it | measured at |
|---|---|
| a field that "names a parameterised sort with no type arguments" | `Bag`, over `entity bag(l: List)` |
| "a sort with no constructors has no domain when it declares a rule" | `PartialEq[Int64]`; `Map[String, Int64]`; `Pickable`, over `sort Pickable rule pick(?x) end` |
| "a sort with no constructors has no domain when it is a type constructor" | `Concat[A = (x: Int64), B = (y: Int64)]` |
| a field that "has a type with no `SortDomain`" | `Shelf`, over `entity shelf(m: Map[String, Int64])` |

Two more kinds are read from the code and not measured
(`fill_derive::why_no_domain_with_no_constructors`): a spec that declares no rule, and a sort
with no constructors whose own operations make its values.

A goal written at such a type is refused at load, as above. A typed column at it loads with no
message, keeps the kernel's test of the value, and gives no value (measured for `Bag`: the table
above). Section 9 names two things that go with it, read from the code: a call by name at such a
type passes the type itself, and the goal `__has_domain` asks while the program runs whether a
type has a domain. (This paragraph said "No ticket names the work". That was wrong: the record
of this ticket names it, see below.)

**A note for the ticket of the rewrite, drafted 2026-12-25 and WITHDRAWN the same day.** It was
asked for, not answered, and is not on the ticket. Its text, kept as it was asked:

> NOTE (2026-12-25, from stage S4 of WI-20261127-V69PS; finding 1 of 11.5 of docs/design/077-s4-plan.md). Types that have no `SortDomain` today. Proposal 077, open question 9 (decided 2026-11-27, restated with the rewrite): every type has a provision, because the goals that the translation adds read one, and nothing asks while the program runs whether a type has a domain (the user, 2026-12-19). Today these have none, each measured with a `SortDomain` goal written at it, which the load refuses naming the kind (docs/measurements/077-s4/bare-field/, `no-domain-*.anthill`): (a) a sort with a field written with no type argument, `entity bag(l: List)`; (b) a sort with no constructors that declares a rule (`PartialEq[Int64]`, `Map[String, Int64]`, `sort Pickable rule pick(?x) end`); (c) a type constructor (`Concat`); (d) a sort with a field of one of these; and, read from the code and not measured (`fill_derive::why_no_domain_with_no_constructors`), a spec that declares no rule and a sort with no constructors whose own operations make its values. A typed column at one of them loads with no message, keeps the kernel's test of the value and gives no value (measured for `Bag`). Two more things go with them, read from the code (section 9 of the plan): a call by name at such a type passes the type itself, and the goal `__has_domain` asks while the program runs whether a type has a domain. FOR THIS TICKET: each kind gets its provision before the stage that adds the translation's goals. Question 9 says what the provision of a sort with no constructors is: a test of the value's type, which waits for a value and gives none; a type constructor is not named there. When every type has a provision, three things of today's build are not needed, and are deleted: the kernel's test of a value at a typed column, the call that passes the type itself, and the goal `__has_domain`. Kind (a) is the smallest: with the one refusal taken out of the compiler (`bare_parameterised_sort_in` in `fill_derive`) the sort has a domain and answers as the goal `SortDomain[List].fill(?l)` written by hand (an experiment, measured 2026-12-25: docs/measurements/077-s4/bare-field/experiment.txt); two tests use this sort as their type with no domain (`wi_dapcn_s33_column_domain_test`: `a_concrete_type_with_no_domain_passes_the_type_itself`, `an_operations_ground_part_with_no_domain_passes_the_type_itself`) and move with it.

**The user's two questions, 2026-12-25, and a correction of this section.**

"One moment -- but if all types will have SortDomain than check will be not needed?" Yes.
Nothing then has to ask whether a type has a `SortDomain`. Three things of today's build are for
a type that has none: the goal that asks, while the program runs, whether a type has a domain
(`__has_domain`); the call that passes the type itself where a `SortDomain` goes; and the
kernel's test of a value, which a typed column at such a type keeps. The `check` rule of a
`SortDomain` is another thing, and stays: `narrow` calls it to test a value that nothing proves
(060, "The rule").

"Are we will have SortDomain-s for all types at the end of the ticket?" No. The record of this
ticket says so already, and I had not read it again before I wrote this section. The note of
2026-12-21 on WI-20261127-V69PS, written with the user after the rewrite of 060
(`docs/design/077-review-after-060.md`, 7.1):

> NOT BUILT IN THIS TICKET: the rest of step 6c (`Set`, `Stream`, `Map` checked through the value's provider) and the domains of step 6d. Under the rewrite a type needs a `check` that runs only where an untyped value comes to a variable of that type (060-rewrite.md, decision 38). They are built when a program needs one.

> STEP 6e GOES: a column with no written type has no type (decision 8). STEP 6f, the removal of the kernel's type test, is stage S4 of WI-20261221-KRBX3.

> THE TWO FIXES OF STEP 6d THAT ARE TYPING AT LOAD STAY HERE: a column whose type is written with a type constructor (`Concat`, `Without`) is read as the type it reduces to, and a column at a type with a higher-kinded parameter keeps the constructor written there bare.

At the end of this ticket, by that record:

| | at the end of this ticket |
|---|---|
| `Set`, `Stream`, `Map` (the rest of step 6c) | no `SortDomain`; "built when a program needs one" |
| an opaque sort, a constructor written as a type, a projection (step 6d) | the same |
| a spec | none (the step list of `docs/design/077-s3b-check-member.md`, 6d: "A spec gets none: a value typed at one is refused at load"; whether that refusal is built is not measured today) |
| a sort with a field written with no type argument (finding 1) | not in the record; none today |
| the kernel's test of a value, the call that passes the type itself, the goal `__has_domain` | still in the build; the kernel's test is removed in stage S4 of WI-20261221-KRBX3 |

What was wrong in this section, once:

| now | new | why |
|---|---|---|
| "No ticket names the work." | The note of 2026-12-21 on this ticket names it: the rest of step 6c and the domains of step 6d, "built when a program needs one"; step 6f in WI-20261221-KRBX3 | I searched the tickets' text for my own words, and not the record of stage S3b |
| the draft note: "each kind gets its provision before the stage that adds the translation's goals" | withdrawn | It says the opposite of "They are built when a program needs one" |
| "It needs no question about the language … So `Bag` gets one." | `Bag`'s kind is not in the record. By the record's rule for the other kinds, it is built when a program needs one. The experiment stands as measured: one refusal taken out | Question 9 says that every type has a provision; the record of 2026-12-21 says when the ones not built get theirs |

**Owed by this ticket, and not in this plan until now:** the two fixes of step 6d that are typing
at load (the third quotation above). Not measured today.

**Finding 2. A field that holds a function with an effect.** `function-with-effect.anthill`:

```anthill
sort MBox
  entity mbox(f: () -> String @ {Clock})
end
```

The compiler's rule is `rule fill(mbox(?f)) :- SortDomain[() -> String @ {Clock}].fill(?f)`. A
rule body may hand no function that performs an effect to a relation (kernel-language §5: "A
function a rule hands over is held to its own row"; `docs/design/068-implementation.md` records
it as decided with the user on 2026-10-23). A program that writes this goal is refused by that
check, before the step and with it (`function-with-effect-by-hand.anthill`): "expected a
function that performs no effect, got a function handed to `anthill.reflect.SortDomain.fill`,
which performs `Clock`". Before the step the compiler's rule did not pass that check, because
it was not made as a goal of a relation. With the step it is one, and the check is not asked of
a rule that the compiler makes. So for this one kind of field the compiler writes a rule that a
program may not write. `anyMBox(?b)` answers as before. Whether a program may write the goal is
not decided: it is a question for the user, not asked yet.

Where the refusal comes from (read in the code 2026-12-25, nothing run): the check compares the
effects of the function with the effects that the relation's column holds as it is DECLARED
(`typing/rule_dispatch.rs`, `refuse_handed_functions`). The column of `fill` is declared at the
type parameter of `SortDomain`, which holds no effect, so the goal is refused whatever type the
goal writes. To read the column with the goal's type written in would admit this goal. The
question also meets the rewrite of 060, whose translation adds `SortDomain[B].fill(?b)` for a
typed variable: with a function type that performs an effect for `B`, that is this goal. It is
Question 12 (section 6).

A correction, the same day. This note first said that such a reading "would not hold" for a
relation with a type parameter, because its clauses are typechecked without knowing that the
column is a function. That was an inference, and the programs run for Question 12 do not bear it
out: a clause that passes such a value on to a rule that calls it is refused at load, and a
clause that calls it is not run.

**Finding 3. A program loaded with no standard library.** `SortDomain` is not declared there, so
the compiler cannot write a goal of it. A sort with a field has no domain there now. Before the
step it had rules that no goal reached. `no-standard-library.anthill` answers the same on both
builds.

**Finding 4. The same `fill` rules give other values when a program writes them.**
`order-of-values.anthill` has a tree that writes no `SortDomain`, `MTree`, and a tree that
writes the rules that the compiler adds, `WTree`. `anyMT(?x)` gives every tree, in the order of
its size. `anyWT(?x)` gives trees whose left branch is a leaf, each one node larger than the
one before, until the search reaches its limit of depth, at about the hundredth answer. Both
builds answer so. It is question 10.

**Finding 5, from part 1.** A `fill` rule of a block whose head writes a type with the parameter
(`rule fill(?x: Typed[E]) :- …`) lost the `check` that the compiler copies from it. Repaired
with part 1.

**Finding 6, from the review. A load that is made without the typer.** The Rust library can load
a program and stop before the typer (`LoadOptions { run_typer: false }`); the tests use it, the
command line and `anthill-todo` do not. The rules that the compiler writes in part 3 run only
after the typer has read them. In such a load they are not read. The first build of the step
then gave a typed variable at a sort with a field no value, and said nothing: the query
`open(?b: Box)` over `entity box(c: Colour, n: Bool)` answered with no solutions. Repaired: the
search now records an error that names the sort, and the answer is not a definite "no". A sort
whose constructors have no field answers there as before.

### 11.6 The tests, and what each back-out fails

Two new files, `wi_v69ps_s4_goal_over_parameter_test.rs` (part 1, twelve tests) and
`wi_v69ps_s4_one_table_test.rs` (parts 2 to 4, twelve tests, two of them added after the
review). Each back-out is one change of the code taken out, in one build, and run over the tests
of the three files of stage S4: 37 of them, and 39 with the two that the review added.

| back-out | tests that fail |
|---|---|
| [O] part 1: the goal at a type that has a parameter inside is not read | 8 of part 1: the load is refused |
| [G] part 1: a part of the type with no variable gets no provider | 8 of part 1 |
| [K] part 1: every parameter is given the first condition | 3 of part 1 |
| [S] part 1: the place of a condition is counted from the wrong start | 1 of part 1 |
| [C] part 1: the copy of a `fill` rule loses its type parameter | 8 of part 1 |
| [H] part 1: the refusal names no variable | 4 of part 1 |
| [W] part 2: a clause is handed the provider of its own sort where it needs the parameter's | 4: the three tests over a typed rule that a block or a line calls, and the test of a `check` that the block writes |
| [J] part 2: the copies are refused too | 1: three refusals for one fault |
| [P] part 3: a goal of the compiler's rule is handed the type | 1: the test that reads what each rule hands. Every answer stays, so only that test sees it |
| [U] part 3: a type that leaves a parameter unwritten is not read | 2: the load is refused, in the test of `Duo[A = Bool]` and in the test of `SortDomain[List]` |
| [E] part 3: the compiler's rule is asked the check of finding 2 | 1: the load is refused |
| [D] part 3: a sort with a field is given a domain where `SortDomain` is not declared | 1: the load stops |
| [X] part 4: the `check` is not copied from the `fill` | 36 of 37: the load of the standard library stops |
| [Y] part 4: the `check` lacks the copy of the second `fill` rule | 6: each tests a value of a sort that writes no `SortDomain` |
| [N] the review: the search does not say that a rule was not read by the typer | 1: the test of finding 6. Both queries have no answer and no error |

The first six were measured over the twelve tests of part 1 alone (2026-12-24), the next eight
over all 37, and [N] and [U] again over all 39 (2026-12-25).

### 11.7 Time

`load-time.txt`: 30 runs of each build in turn, on an empty program and on the two programs of
10.1.

| | before the step | with the step |
|---|---|---|
| the typer in the load of the standard library, least of 30 runs, three samples | 256.3, 257.5, 254.3 ms | 257.5, 254.3, 251.3 ms |
| the same, the quartile | 273.2, 272.9, 273.6 ms | 273.2, 273.9, 272.1 ms |
| the typer in the load of `made` (78 sorts that write no `SortDomain`), least and quartile | 108.4, 118.0 ms | 108.6, 119.3 ms |

So the step costs nothing that the measurement can see. Question 8 named 3 to 6 ms, about 1%.
That number compared a block that a program writes with the rules that the compiler makes. A
block that a program writes also costs what the compiler's rules do not: its text is read, and
its provision and its rule heads are checked as written ones.

The time of a query was not measured. By the count of 11.3, a query builds fewer providers
with the step than before it.

### 11.8 The refusals of a written `SortDomain` goal that are left

Question 9 promised the list: for each refusal, a decision of the user stands behind it, or it
goes. Measured on the build with the step.

| what the program writes | the load | what stands behind it |
|---|---|---|
| in a `where` block, a goal at a type that has the parameter inside, with the condition written | loads | built in step 5 (question 9) |
| a goal at a type that leaves a parameter unwritten, `SortDomain[Duo[A = Bool]]` | loads | built in step 5 (finding 1) |
| the goal at a type that has the parameter inside, in a rule of the sort that is not in a `where` block | refused | nothing. Question 9 allows it where the rule writes the requirement. Not built |
| a goal at a type that holds a variable which is no type parameter, `SortDomain[List[?t]]` | refused | the user's answer of 2026-12-10 |
| a goal at a type with no type argument, `SortDomain[List]` | loads | came with step 5 (finding 1). A FIELD of that type still gives its sort no domain (WI-743): not decided |
| a goal that hands a function with an effect (finding 2) | refused | the decision of 2026-10-23 for any relation. For a `SortDomain` goal, nothing |
| a condition of a `SortDomain` block at a type that is no parameter, `:- SortDomain[MPair[E]]` | refused | nothing. It does not go with step 6, as this row said first: it goes with stage S4 of the build of the rewrite (12.3) |
| a second `SortDomain` for one sort | refused | the user, 2026-12-16: "One domain per sort" (this row said 2026-12-19 first). For a clause that a later load writes, see 13.4, finding 4 |
| a rule in a `SortDomain` block that is no rule of `SortDomain` | refused | decided 2026-12-19 |

### 11.9 The checks on the step as it stands

All of 2026-12-25.

| check | result |
|---|---|
| the tests of `anthill-core` that are kept in one binary, optimized, before the review | 11 050 passed, 0 failed, 7 ignored |
| the full run of every crate, before the two repairs of the review | 13 835 passed, 0 failed, 26 ignored, 36 binaries |
| the review (`/code-review high`) | two findings, both repaired: findings 1 and 6 of 11.5, each with a test and a back-out (11.6) |
| the 39 tests of the three files of stage S4, after the repairs | pass |
| the full run of every crate, after the repairs | 13 837 passed, 0 failed, 26 ignored, 36 binaries |
| the generated families (`scripts/families.sh`), after the repairs | pass: seven families, 8 465 programs; no verdict file changed |
| the two other ways to load (`ANTHILL_TEST_FRESH_LOAD=1`, `ANTHILL_TEST_TWO_STEP_LOAD=1`), after the repairs, over the 301 tests of the domains (the files `wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`, `wi_yfd7f`, `wi_rah0z`) | 301 passed, 0 failed, under each |
| the programs of `step5-built/` and the program of question 10, on the build of the tree after the repairs | every answer as recorded in `after.txt` and `question-10.txt` |
| the Scala port | not run: step 5 changes no text of the standard library |

Not committed by itself: step 5 is committed with step 6 (13.7).

### 11.10 Left for stage S5 (the text)

- kernel-language §5.4: the sentence that question 9 corrects, shown before it is applied.
- kernel-language §5.3, where it says how the compiler makes a sort's `fill` and `check`: one
  `fill` rule for each constructor, written as a program would write it, and `check` copied
  from it.
- kernel-language §8.7, the `where` block: a `SortDomain` block whose rule calls a typed rule of
  its sort needs the condition, and the refusal where it is left out.

## 12. Step 6 as planned, before it is built

Read 2026-12-25 from the code of the tree with step 5 in it. Two programs are measured on that
build (12.2). No code is changed yet. The files are in `docs/measurements/077-s4/step6/`.

### 12.1 What the table of domains holds, and where each thing is read from afterwards

The table has one entry for each sort that has a domain. 68 functions read it (counted with a
script, by the names of the table, of its fields and of its kinds). The entry has nine fields.

| field of an entry | what it says | where it is read from when the table is gone |
|---|---|---|
| `fill`, `check`, `check_cases` | the relations whose rules answer `fill` and `check` | the table of rule members, where step 5 put them. The rules that a `check` waits in front of get one fixed name there |
| `kind`: made by the compiler, or written by the program | who wrote the rules | the same table: it says for each rule member where it is written (in a `where` block, in the sort's own body, or made by the compiler) |
| `kind`: a function type, an effect, a sort checked only at load | the three domains that no rule answers. The search answers a goal at one of them by itself | the same table: it says for these three that the search answers. So one lookup says who answers `fill` at a sort, and a sort cannot have both rules and such a kind |
| `params` | the sort's type parameters | the load's record of a sort's parameters, which is kept apart from the table already |
| `conditions`, `sub_offset` | the layout of the sort's provider: which parameter's provider it holds, and where | the sort's provision of `SortDomain`: the one a program writes, or the one made where a goal needs it. The typer lays out the provider of every spec from its provision; `SortDomain` is laid out by the same code. The check that the table and the typer agree is deleted with the table (`kb/sort_domain_derive.rs`) |
| `own_type` | the sort at its own parameters, `List[T]` | built from the sort's parameters where it is needed |
| `fielded` | whether a `fill` goal needs rounds by size | not kept. Question 10: every `fill` is treated alike |

The second map of the table (`fill_relations`, from a relation back to its sort) becomes the
way back from a relation to its rule member, for every spec.

### 12.2 What question 10 changes in the search

The search asks "is this a `fill` that the compiler made" in three places. With way 1 it asks
"is this the `fill` of a sort" in each.

| place | today | with way 1 |
|---|---|---|
| what counts for the size of a value | a rule that the compiler made, whose head is a constructor with fields | a rule of any sort's `fill`, whose head is a constructor with fields (proposal 076, open question 12) |
| the order in which the rules are tried | the compiler's `fill` rules: in the order written. Every other relation: the rules with no body first, then the others (kernel-language §8.3) | the rules of any sort's `fill`: in the order written |
| the rule's own read of its provider | a rule that the compiler made does not run the read when the provider was handed to it | the same for a rule that a program writes in a `where` block (12.4, to be measured when it is built) |

The second row follows from the answer to question 10. Way 1 says that `anyWTree(?t)` answers
as `anyMTree(?t)` does, and that no answer of a sort that writes no `SortDomain` moves. Both
hold only if a program's `fill` rules are tried as the compiler's are. The sentence of
kernel-language §8.3 that says this of "a sort's derived domain" is corrected in stage S5, and
is shown first.

Measured on the build with step 5 (`rule-order.anthill`): for a sort that does not hold itself,
the compiler's `fill`, a program's copy of the same rules and an ordinary relation with the
same two clauses give the same values in the same order (`mnone`, `mdot(c: red)`, `mdot(c:
green)`). The order of the rules shows only inside one size, in a sort that holds such a sort
twice. It is measured with the tests of the part.

### 12.3 What does not go in step 6

| what | why it stays | until |
|---|---|---|
| The typer's own form of "the provider of the k-th condition of this block" (`__domain_sub`) | 10.2 said that when and how it goes is planned with step 6. Read again: since step 5 no code makes it apart from the typer. It is the form in which the typer writes a call through a condition of a `where` block, for a block of any spec. 077 §6 lists it as "a call through the condition" that was made by hand; that hand-made use is gone. So nothing is left to remove, and no program sees it | it stays |
| The refusal of a condition of a `SortDomain` block that is not `SortDomain` at a parameter of the sort (11.8) | Question 9 and 11.8 said that it is planned to go with step 6. Checked: it cannot. One place still builds a provider from a type while the program runs (the end of 9.3), and it can fill a condition only when the condition is the `SortDomain` of a parameter | stage S4 of the build of the rewrite, which removes that place |
| Question 9's goal in a rule that is not in a `where` block | not a part of the table. Its rule is decided (question 9). It is built with the rewrite, where a rule's written requirements are read | the build of the rewrite |
| A sort's domain where no standard library is loaded | `SortDomain` is not declared there, so there is no spec to keep the rules under. Measured: nothing reaches such rules today (`anyC(?x)` over two colours is left not decided there). The compiler then makes no rules there, and says why | it goes with the table |

### 12.4 The parts, in the order built

1. The way back from a relation to its rule member, for every spec. `fill_relations` is
   deleted. No answer moves.
2. Question 10, way 1: the three places of 12.2. The order of the values of a program's own
   `fill` moves, for a sort that holds itself.
3. The relations are read from the table of rule members. No answer moves.
4. The three domains that no rule answers are kept in the table of rule members.
   `SortDomainKind` is deleted. No answer moves.
5. The layout is read from the provision. `SortDomainEntry`, `sort_domains` and
   `kb/sort_domain_derive.rs` are deleted. No answer moves.

Each part has tests that run goals, and each test names what fails when the part is backed out,
as measured. After part 5: the full run of every crate, the generated families, the two other
ways to load, and `/code-review`.

## 13. Step 6 as built

Built 2026-12-25, after the answers to questions 2 and 10. This section is measured on the build
that has the step, unless a sentence says otherwise. "Before the step" is the build with step 5
in it. "The committed tree" is `0b3f8a076`, which has no step of stage S4. The files are in
`docs/measurements/077-s4/step6/`: the three programs of question 10; seven programs of parts 3
to 5, with `run-parts-3-5.sh`, `parts-3-5-before.txt` and `parts-3-5-after.txt`; and the folder
`probes/`, seven test files of 46 programs that no test of the suite held, with what the committed
tree and this build answer to each (`answers-committed-0b3f8a076.txt` and `answers-step6.txt`
for the first five files, `answers-params-committed-0b3f8a076.txt` and `answers-params-step6.txt`
for the sixth, and for the seventh `answers-redecl-committed-0b3f8a076.txt`,
`answers-redecl-step6-before-the-review.txt` and `answers-redecl-step6.txt`). The files of the
time are named in 13.6, and `value-in-a-field-type.anthill` is the program of finding 11.

### 13.1 What is built

| part | what it does | where |
|---|---|---|
| 1. The way back from a relation to its rule member | For a relation that holds the rules of a rule member, the KB says which member it is, of which spec, at which sort. It is kept for every spec. The second map of the table of domains (`fill_relations`) is deleted | `kb/mod.rs` |
| 2. Question 10, way 1 | The search asked "is this a `fill` that the compiler made" in four places. It asks "is this the `fill` of a sort" in each (13.3) | `kb/resolve.rs`, `kb/mod.rs` |
| 3. The relations | A goal at `fill` or `check` of a sort finds its rules in the table of rule members, and nowhere else. A sort's `check` has one rule that waits until its argument has a value, and the rules that then test the value. The second group is kept in the same table, under one fixed name that no program can write (13.4, finding 3) | `kb/mod.rs`, `kb/resolve.rs`, `kb/typing/` |
| 4. Who answers | Where rules answer, the table of rule members says who wrote them. For a sort that writes no `SortDomain`, one record says that the compiler made its provision: the sort at its own parameters, and whether rules answer or the search answers by itself (a function type, an effect, a sort that is checked only at load). `SortDomainKind` is deleted | `kb/mod.rs`, `kb/fill_derive.rs` |
| 5. The layout of a provider | Where a sort's provider holds the provider of each parameter is computed when it is asked, from the sort's declaration and its provision. No copy is kept. `SortDomainEntry`, the table `sort_domains` and the file `kb/sort_domain_derive.rs` are deleted | `kb/fill_derive.rs`, `kb/load.rs`, `kb/typing/` |

### 13.2 Where the build differs from the plan of section 12

| section 12 said | built | why |
|---|---|---|
| 12.1: the three domains that no rule answers are kept in the table of rule members | They are kept in the record of part 4 | A rule member is a relation with rules, and these three have none. The record is written in one place, which refuses a sort that has rules in the table. So one lookup still says who answers, and a sort cannot have both |
| 12.1: the sort at its own parameters (`own_type`) is built where it is needed | It is kept in the record of part 4 | One reader of it, in the typer, only reads the KB and cannot build a term there |
| 12.1: the parameters are read from "the load's record of a sort's parameters" | They are read from the sort's declaration | 12.1 named the wrong record. That one is written only while a domain is made, and is taken away where the sort gets none. The declaration has the parameters of every sort |
| 12.1: the check that the table and the typer agree is deleted with the table | The check stays. Its file is deleted; the check is in `kb/fill_derive.rs` | 12.1 was wrong about what it checks. It never compared a copy with its source. A domain's rules read the provider of a parameter at a fixed place of the sort's provider, and the typer decides where that place is. The check refuses a later load that makes the two differ (13.4, finding 4). Without it such a load is accepted, and a rule reads a place that the provider does not have |
| 12.1 did not say where the places of the conditions start | They start where the typer puts them, for every sort | The table said 0 for a sort whose provision has no condition. That was the cause of the crash of 13.4, finding 1 |
| 12.2: three places in the search | four | The fourth was a field of the table (`fielded`): whether a `fill` goal is run in rounds, one size of value after another. It is read from the rules now: a `fill` that has a rule with a body is run in rounds |

### 13.3 The answers

**What moves is the order of the values of a `fill` that a program writes** (question 10, way 1).
In `every-fill-alike.anthill`, each sort whose name starts with `W` writes the rules that the
compiler adds for the sort beside it whose name starts with `M`.

| goal | before the step | with the step |
|---|---|---|
| `anyWTree(?t)`: a tree that holds two trees | The fourth tree is `wnode(wleaf, wnode(wleaf, wnode(wleaf, wleaf)))`. The left branch never leaves `wleaf` | The fourth tree is `wnode(wnode(wleaf, wleaf), wleaf)`. Every tree comes, in the order of its size, as `anyMTree(?t)` gives them |
| `anyLTree(?t)`: the same rules, written as the sort's own rule `fill` with a `provides` line | as `anyWTree(?t)` | as `anyMTree(?t)` |
| `anyWTwo(?t)`: a pair of two shapes. The second value | `wtwo(wnone, wdot(red))` | `wtwo(wdot(red), wnone)`, as `anyMTwo(?t)` gives it. Inside one size, the rules are tried in the order written |
| `anyBTree(?t)`: its rules give the value in their body, `rule fill(?t) :- ?t <=> bnode(?x, ?y), …` | the order of its rules | The same. Such a rule counts nothing for the size (proposal 076, open question 12: "it is documented, not detected") |

What it costs, in steps of the search: the first 40 trees take 836 steps, for `MTree` and for
`WTree`. `WTree`'s took 282 before, in the order of its rules. A `fill` that has only facts costs
what it cost: `anyWColour(?c)` takes 12 steps, as `anyColour(?c)` does.

One test of an earlier stage held the old order, for a list that a program writes, and is
corrected: `a_conditional_blocks_recursion_reads_its_own_dictionary` in
`wi_v69ps_provision_rule_members_test.rs`. Both lists of one colour come before a list of two
now.

**One more answer moves, and it is an older bug** (13.4, finding 7). A program has a spec of its
own that is named `SortDomain`, and a sort has a `where` block for that spec. A typed column at
the sort gives all the sort's values now. On the committed tree it gave the values of the block.

**What does not move.** Parts 1, 3, 4 and 5 move no other answer of a program that loads. The
evidence is the 524 tests of the domains, which pass (13.5), and the 46 programs of `probes/`.
Each of the 46 answers on this build what it answers on the committed tree, but for these lines:

| the lines that differ | why |
|---|---|
| the refusal of 13.2's check says "its `fill` reads 1", where it said "its derived `fill` reads 1" (four programs) | the words of the message |
| three programs with no standard library: the load records why a sort has no domain there | finding 5, and the first line of finding 6. The answers are the same |
| `anyBox(?b)` gives both boxes, where it gave one | finding 7 |
| the same, in the KB that a refused load leaves | finding 8 |
| a goal at `SortDomain[Pair[A = Colour]]` loads, after a later load declared `Pair` again | step 5 moved it (finding 9) |
| `Box` of the seventh file has no domain, and says why, where it had one | finding 7: the block of the program's own spec is no domain of the sort. The answers are the same (finding 10) |

The programs of the earlier steps were run again on this build. The queries of step 3
(`run-step3.sh`, 515 lines) print what the build with step 5 prints. The programs of step 5
(`step5-built/run.sh`, 235 lines) differ from `step5-built/after.txt` in 8 lines, all in
`order-of-values.anthill`: `anyWT(?x)` and `anyBT(?x)` give their trees in the order of size
now, as `anyMT(?x)` does. Both sorts write their `fill`, so this is question 10 again.

### 13.4 Findings

**Finding 1. A crash that is older than stage S4.** `named-requirement.anthill`:

```anthill
sort Keyed
  requires O: WeakOrd[Colour]
  entity keyed(v: Colour)
end

rule anyKeyed(?k: Keyed) :- true
```

`Keyed` has one type parameter, `O`. It comes from the name of the requirement. No field has the
type `O`, so the provision of `SortDomain` that the compiler makes for `Keyed` has no condition.
The load of this program stopped: "index out of bounds: the len is 0 but the index is 0". So it
did before the step, and on the committed tree. The table said that the places of the conditions
start at 0 in such a provider, and the code that builds the provider then made no place for the
requirement.

With the step the program loads. `anyKeyed(?k)` gives `keyed(v: red)` and `keyed(v: green)`. So
do a column at `Keyed[O = ByName]` and the goal `SortDomain[Keyed[O = ByName]].fill(?k)`, where
`ByName` is a provider that the file writes. `SortDomain[Keyed[O = ByName]].check(?v)` holds of
`keyed(red)` and does not hold of `7`.

**Finding 2. Measured, and not asked: a column and a goal at `Keyed`, with `O` not written.**
`rule anyKeyed(?k: Keyed) :- true` loads now, and gives both values
(`named-requirement-column.anthill`). `rule keyedGoal(?k) :- SortDomain[Keyed].fill(?k)` is
refused at load, before the step and with it (`named-requirement-goal.anthill`): "the carrier's
type does not write named slot `O` of `s6g.Keyed` … Write `O` in that `s6g.Keyed[…]`". Whether
the column and the goal should agree is not decided.

**Finding 3. The name under which the rules behind a `check` are kept.** As first built, part 3
kept them under the name `SortDomain.__checkCase`. A probe found that a program could then write
the goal `anthill.reflect.SortDomain.__checkCase(?x)` in a rule body, and it loaded. Before the
step the load refused it: "names nothing … this goal can NEVER match". The name has a `#` in it
now, and no identifier has one. The three probe programs (`cases-name-*.anthill`) are refused
with the step in the words of the build before it.

**Finding 4. A later load that writes a second clause of `SortDomain` for a sort.** The Rust
library can load a program in several loads. `probes/later_clause.rs.txt` loads a sort `Box` in
one load, with the rule `anyBox(?b: Box[Colour])`, and a second clause of `SortDomain` for `Box`
in a later load.

| `Box` in the first load | the clause of the later load | the committed tree | with the step |
|---|---|---|---|
| writes `SortDomain[Box[T]] :- SortDomain[T]` | the same clause again | loads | loads |
| writes `SortDomain[Box[T]] :- SortDomain[T]` | `SortDomain[Box[T]]`, with no condition | refused | refused |
| writes `SortDomain[Box[T]]`, with no condition | `SortDomain[Box[T]] :- SortDomain[T]` | loads | loads |
| writes no `SortDomain` | `SortDomain[Box[T]] :- SortDomain[T]` | loads | loads |
| writes no `SortDomain` | `SortDomain[Box[T]]`, with no condition | refused | refused |

The two refusals are the check of 13.2. The rules of `Box` read the provider of `T` at one place
of `Box`'s provider. With two clauses that differ, the typer keeps no such place. In every line,
`anyBox(?b)` answers after the later load what it answered before it.

As first built, part 5 refused the third line too. It counted the condition of the later clause,
which no rule of `Box` reads. It counts the conditions of the clause that the sort's rules were
written for now, and the line is as on the committed tree.

Not decided, and not asked: three of the five later loads are accepted, and each writes a second
clause of `SortDomain` for a sort that has a domain. "One domain per sort" (the user, 2026-12-16)
is checked among the clauses of one load. The loader does not read a later load's clause for a
sort that has a domain already.

**Finding 5. A program that is loaded with no standard library.** `SortDomain` is not declared
there, so there is no rule of it to keep a sort's rules under (12.3). The compiler makes no
rules there now, and records why for each sort. Before the step it made them for a sort whose
constructors have no field, and no goal reached them. `no-standard-library.anthill`: four facts
and one rule fewer are loaded (15 facts and 3 rules, where 19 and 4 were). `anyC(?x)` gives one
answer whose column is not decided, `anyC(red)` holds, and `heldC(?x)` gives `red`, on both
builds.

**Finding 6. Three crashes of the step as first built, found by probes and repaired.** After
part 5 passed its tests, I read the step's own code for places where it stops the program, and
wrote a program for each (`probes/`). Three stopped the step's build where the committed tree
answers. No test of the suite holds any of the three programs. Each has a test now (13.5).

| the program | the committed tree | the step as first built | the step now |
|---|---|---|---|
| No standard library; the program declares a sort `anthill.reflect.SortDomain` of its own, with no rule; a sort `C` writes a domain for it (`probes/home_made.rs.txt`) | loads; `heldC(?x: C) :- held(?x)` gives `red` | the load stops | loads, and gives `red`. The load records why `C` has no domain there, as it does for a sort that writes none (finding 5) |
| The program's own spec is named `SortDomain`, in the program's namespace, and a sort has a `where` block for it (finding 7) | loads, with a wrong answer | stops at the first question whether the sort provides the library's `SortDomain` | loads, with the right answer |
| A `SortDomain` clause that is refused, written for one type of its sort; then a later load into the KB that the refused load left (finding 8) | the refused block's rule answers | stops at the same question | the sort has the provision that the compiler makes |

The cause of the second and the third is one. The loader found a sort's `SortDomain` block by
the name of the block's rule alone. The table of domains then held the sort's own type for it,
and one reader took that for a provision of the sort. With the table deleted, that reader found
rules and no provision. Two repairs: the loader reads a block as the sort's domain only where
the block's `provides` clause was accepted (`load::sort_domain_block_writes`), and that reader
asks the record of the provisions that the compiler makes (`typing::domain_made_at_the_call`).

**Finding 7. An answer that the step moves: an older bug.** The whole program:

```anthill
namespace s6o
  sort Colour
    entity red
    entity green
  end

  sort SortDomain
    sort T = ?
    rule fill(?x)
  end

  sort Box
    entity box(v: Colour)
    provides SortDomain[Box] where
      rule fill(box(red)) :- true
    end
  end

  rule anyBox(?b: Box) :- true
  rule viaOwn[A](?x: A) :- SortDomain[A], SortDomain.fill(?x)
  rule ownBox(?b: Box) :- viaOwn(?b)
end
```

`SortDomain` here is the program's own spec, `s6o.SortDomain`. The library's
`anthill.reflect.SortDomain` is not named. `Box` writes no domain, so its values are both boxes.

| goal | the committed tree | with the step |
|---|---|---|
| `anyBox(?b)` | `box(v: red)` only | `box(v: red)`, `box(v: green)` |
| `ownBox(?b)`: the program's own spec at `Box` | `box(v: red)` | `box(v: red)` |

On the committed tree the block was read as `Box`'s written domain of the library's
`SortDomain`. The name of a block's rule is made of the rule's name and the last name of the
spec as written, and both specs end in `SortDomain`.

Named, and not built: two specs whose names end the same, each with a `where` block on one sort,
give their rules one name, and the rules of the two blocks are then one relation's. The loader
checks one block of a spec at a sort; it does not check this. No program of the repository
writes it.

**Finding 8. The KB that a refused load leaves.** `sort Box[T] … provides SortDomain[Box[Colour]]
where rule fill(box(red)) :- true end` is refused at load: "a sort has one domain, for every type
of it". Nothing of the clause is recorded. The rules of its block were read before the clause
was, and they stayed. On the committed tree a later load into that KB could write `anyBox(?b:
Box[Colour])`, and got `box(v: red)`, from the refused block. With the step the rules of a
refused clause's block are taken out, `Box` has the provision that the compiler makes, and the
later load gets both boxes. Only a program that goes on after a refused load sees this: the
Rust library can, the command line stops at the refusal.

**Finding 9. Two more crashes of the step as first built: a type parameter that is written
outside its sort's declaration.** A sort's type parameters are written once, in its declaration.
The load refuses a sort that is declared twice. It also refuses a second entry to a sort
(`namespace <the sort> … end`) that writes a type parameter. After either refusal the load goes
on, so that it can report the other errors of the file. `probes/params.rs.txt` has 15 programs of
this kind. Two of them stopped the step's build, where the committed tree reports the one error:

| the program | the committed tree | the step as first built | the step now |
|---|---|---|---|
| `sort Pair entity unit2 end`, and after it `sort Pair sort A = ? entity pair(a: A) end` | one error: `Pair` is declared more than once | the load stops | the one error |
| `sort Pair sort A = ? entity pair(a: A) end`, and after it `namespace s6p2.Pair sort B = ? end` | one error: `B` is not allowed in a second entry to `Pair` | the load stops | the one error |

The cause. The compiler wrote the rules of a sort's domain over the type parameters that the
sort's first declaration writes. Part 5 reads where a provider holds its parameters' providers
from the type parameters that the sort has, and in these two programs the sort has one more. As
first built, part 5 stopped the program where the two lists differ. The repair: the rules are
written over the type parameters that the sort has. There is one list now, so a rule and the
provider that it reads cannot differ.

A third program stopped the repair's first form: a second entry that writes a type parameter
which takes a parameter of its own, `namespace s6p3.Pair sort [G] { sort [T] } end`. The load
refuses the entry before it reads `G`. `G` is then a type parameter of `Pair` whose name stands
in no table of names, and the first form looked the name up there. The name is put into the
table where the list is read now.

In all 15 programs the KB that the refused load leaves answers what it answers on the committed
tree (`probes/answers-params-committed-0b3f8a076.txt`, `probes/answers-params-step6.txt`), with
one difference, which step 5 made and not step 6: after a later load has declared `Pair` again
with a second type parameter, the goal `SortDomain[Pair[A = Colour]].fill(?p)` loads, where the
committed tree refuses it. Step 5 reads a `SortDomain` goal at a type that leaves a type
parameter not written (11.5, finding 1).

Named, and not built: a later load may declare a sort of an earlier load again, with a
constructor and a type parameter of its own, and no error is reported. The load refuses a second
declaration inside one load, and after a load that is sealed, as the standard library's is. The
sort's domain stays the one that the first load made, on both trees.

**Finding 10. A wrong answer of the step as built, found by the code review and repaired.**
The repair of finding 8 takes out the rules of a block whose clause is refused. As built, it took
out every rule that has the name of such a block's rule, wherever the rule is written. A later
load that declares the sort again could then take out rules that an earlier load accepted. The
whole program is `probes/redecl.rs.txt`. Its first load:

```anthill
namespace rd1
  sort Colour
    entity red
    entity green
  end

  sort SortDomain
    sort T = ?
    rule fill(?x)
  end

  sort Wrap
    sort T = ?
    entity wrap(v: T)
  end

  sort Box
    entity box(w: Wrap)
    provides SortDomain[Box] where
      rule fill(box(wrap(red))) :- true
    end
  end

  rule ownBox(?b) :- SortDomain[Box].fill(?b)
end
```

Its later load:

```anthill
namespace rd1
  sort Box
    entity other
  end
end
```

`SortDomain` is the program's own spec here, not the library's. `Box` has no domain of the
library's: its field is at `Wrap`, written with no type argument. Each tree accepts both loads
with no error.

| `ownBox(?b)` | the committed tree | the step before the review | the step now |
|---|---|---|---|
| after the first load | `box(w: wrap(v: red))` | the same | the same |
| after the later load | `box(w: wrap(v: red))` | no answer, and no error | `box(w: wrap(v: red))` |

The repair: the load takes out only the rules that are written inside the declaration that it
is reading. A `where` block is written in its sort's own declaration, so the rules of a refused
clause's block are there. A rule that an earlier load accepted is not.

The second declaration of `Box` in a later load is what finding 9 names and does not build. This
finding does not wait for it: the repair holds whether such a declaration is accepted or not.

One more program was run for this repair (`probes/twice.rs.txt`, its first program): a sort that
is declared twice in one load, each declaration with a block whose clause is refused. The load
reports four errors, nothing is left of either block, and a later load's typed column gives both
boxes (`probes/answers-twice-step6.txt`).

**Finding 11. Measured, and not asked: a domain written in a block, in a sort with a field whose
type holds a value.** `value-in-a-field-type.anthill`:

```anthill
sort Foo
  sort T = ?
  sort N = ?
  entity foo(v: T)
end

sort Holder
  entity holder(f: Foo[T = Colour, N = 3], c: Colour)
  provides SortDomain[Holder] where
    rule fill(holder(foo(red), red)) :- true
  end
end
```

The compiler makes no rules for a sort that has such a field. It then does not read the sort's
own block either, and reports nothing. The program loads. `Holder` has no domain: a typed column
at `Holder` gives one answer whose column is not decided, and the goals
`SortDomain[Holder].fill(?h)` and `SortDomain[Holder].check(?v)` are left not decided, with the
warnings that `Holder` provides no `fill` and no `check`. The build before step 5, the build with
step 5 and this build answer alike. It is older than the step, and the step does not move it.
Whether the block is read there, or the load refuses it, is not decided.

### 13.5 The tests, and what each back-out fails

Two new files: `wi_v69ps_s4_step6_every_fill_alike_test.rs` (parts 1 and 2, five tests) and
`wi_v69ps_s4_step6_no_table_test.rs` (parts 3 to 5 and the repairs, ten tests). Each back-out is
one change of the code taken out, in one build, and run over the tests of the domains: the files
`wi_v69ps_`, `wi743`, `wi_5tk6b`, `wi_dapcn_s35d`, `wi_yr3n7`, `wi_yfd7f`, `wi_rah0z`, `wi_shed7`,
`wi_09e6m`, `wi_80zv8` and `wi_hwd8a`. With no change taken out, all of them pass.

| back-out | tests that fail |
|---|---|
| [F] part 2: only a `fill` that the compiler made counts for the size of a value | 5: the order of size, the order inside one size, the cost (19 steps for 23), the rule that `fill` calls, and the corrected test of 13.3 |
| [O] part 2: only the rules of a `fill` that the compiler made are tried in the order written | 1: the order inside one size |
| [R] part 2: only a block that the compiler made reads its own provider at no step | 1: the cost, 24 steps for 23 |
| [A] part 2: every `fill` is run in rounds, one that has only facts too | 1: the cost, 15 steps for 12 |
| [B] part 2: a `fill` that a program writes is always run in rounds, as before the step | 1: the cost, 15 steps for 12 |
| [C] part 2: a rule head that is any term with arguments counts for the size, where a constructor's counts | none. No test tells the two apart |
| [T] part 1: the copy of a rule that `fill` calls is not known as a part of the sort's `check` | 1: 122 steps for 84. No answer moves |
| [K] part 1: the way back from a relation to its rule member is not written | 22 |
| [L] part 5: the places of the conditions start at 0 where the provision has no condition | 1: the load of finding 1 stops |
| [N] parts 3 to 5: no sort is refused a domain where `SortDomain` declares no rule | 3: the load stops (finding 5, and the first line of finding 6) |
| [M] the repair of finding 6, first line: a sort that writes its domain is not refused one there | 1: the load stops |
| [X] part 3: the rules behind a `check` are kept under a name that a program can write | 1: the program of finding 3 loads |
| [Y] part 5: the check of 13.2 reports nothing | 1: the two later loads of finding 4 are accepted |
| [W] part 5: the conditions are read from every clause of the provision | 1: the third line of finding 4 is refused |
| [P] the repair of findings 7 and 8: a block is read as the sort's domain by the name of its rule alone | 2: one box (finding 7), and no provision of `SortDomain` (finding 8) |
| [Q] the same repair, its second half: the reader of finding 6 asks whether the sort has a domain | none by itself. With [P]: the 2, and the test of finding 8 stops the program |
| [D] the repair of finding 9: the two lists of type parameters must be the same | 1: the first two programs of finding 9 stop |
| [G] the same repair: the name of a type parameter is looked up | 1: the third program of finding 9 stops |
| [E] the repair of finding 10: the rules of a block that is not read as the sort's domain are taken out wherever they are written, as the step did before the review | 1: after the later load, the goal has no answer (finding 10) |
| [I] the same repair: no such rule is taken out | 1: the rule of the refused block of finding 8 is still there after the refused load |
| [S] part 4: the three domains that no rule answers are forgotten | 514 of 519: the load of the standard library stops, and every test that loads it fails |

[F] to [S] without [A] were measured over the 519 tests that stood before the repairs; [A], [M],
[N] again, [P], [Q] and both together over the 522 after the first three repairs; [D] and [G]
over the 523 after the repair of finding 9, with the 17 tests of a sort that is declared twice
(`wi_4zrtg`); [E] and [I] over the 524 of now, with the same 17.

Two back-outs fail no test. [C]: no program that I found tells the two readings apart. [Q] by
itself: the state that it guards cannot be reached while [P]'s repair stands. It is the second
half of the first build of the step, and is measured with [P].

One guard has no test, and says so where it is written: where a sort's own declaration writes a
type parameter that is not in the list of the sort's parameters, the compiler makes no rules for
the sort and records why. No program is known to reach it. It replaces the stop of finding 9.

### 13.6 Time

Two builds of the command line, both optimized: the build with step 5 in it, and the build with
step 6 in it. The files: `load-time.txt`; `run-time.txt`, with `run-time.anthill`, `run-time.py`
and `run-time-function-values-gen.py`; `layout-calls.txt`, with `probes/layout_calls.rs.txt`.

| what is measured | before the step | with the step |
|---|---|---|
| the typer in the load of the standard library, least of 30 runs, three samples | 255.4, 254.2, 257.2 ms | 256.6, 252.6, 255.2 ms |
| the same, the quartile | 265.3, 263.9, 264.2 ms | 263.4, 260.0, 259.4 ms |
| the typer in the load of `made` (78 sorts that write no `SortDomain`), least and quartile | 109.6, 112.8 ms | 107.8, 110.3 ms |
| the part of the library's load that makes the domains, the quartile | 4.5 ms | 4.6 ms |
| a search for 30000 values of a type (lists of lists of a colour; pairs; trees), sample 1 | 1285.5, 1831.8, 1000.5 ms | 1269.4, 1807.6, 964.7 ms |
| the same, sample 2 | 1305.1, 1938.3, 1073.3 ms | 1356.2, 1920.2, 991.8 ms |
| a search that tests 20000 function values against `(Int64) -> Int64`, two samples | 214.9, 201.5 ms | 233.9, 237.7 ms |

A load costs what it cost. So does a search that generates values: the differences go in both
directions (82 ms less to 51 ms more), and two samples of one build differ by as much (20 to
107 ms).

**One kind of goal is slower: a test of a value against a function type, by 1 to 2 microseconds
a test.** That is 9 % and 18 % of the test in the two samples; one test took about 10
microseconds before the step.

The cause is part 5. It computes where a provider holds its parameters' providers when that is
asked, and before the step that was one read of the table.

| who asks | how often, counted |
|---|---|
| the typer, when a program is loaded | 56 to 222 times in the load of a small program. It does not show in the time of a load |
| the search, in a goal that generates values or checks a value of a sort | 0 times, in 25 goals. The typer built the whole provider of the column at load |
| the search, in a test of a value against a function type | 3 times a test for `(Int64) -> Int64`: for `Function` once and for `Int64` twice. The test reads the function type off the provider that it was handed |

Of the 541 tests of the domains, 25 reach that third line, and each of them tests a value against
a function type. 4 more reach a second place, once each: a type is handed where a provider goes,
and the provider is built from it.

Not repaired in this step. A repair keeps the computed layout from one load to the next. That is
a copy again, and every place that changes a sort's parameters, its requirements or its provision
would have to forget it.

Decided after the step was reported (the user, 2026-12-25): "about time - we can have cache, but
it should be cache, not parrallel source of truth". So the repair is a cache: the layout is still
computed from the provision, nothing else writes it, and it is forgotten wherever what it is
computed from changes. It is built after this stage is committed: section 14. Section 14.3 also
corrects the figure of this section: "1 to 2 microseconds a test" was measured between builds
with debug assertions, and in a release build it is about 0.7.

### 13.7 The checks on the step as it stands

All on 2026-12-25, on the tree as it stands, with the repair of finding 10 in it.

| check | result |
|---|---|
| the full run of every crate (`rustland/scripts/test.sh`), before the review | 13 851 passed, 0 failed, 26 ignored, 36 binaries |
| the review (`/code-review high`) | one finding, repaired: finding 10, with a test and two back-outs (13.5) |
| the full run of every crate, after the repair | 13 852 passed, 0 failed, 26 ignored, 36 binaries. Step 5 ended at 13 837; the 15 more are the tests of 13.5 |
| the generated families (`scripts/families.sh`) | pass: seven families, 8 465 programs; no verdict file changed |
| the two other ways to load (`ANTHILL_TEST_FRESH_LOAD=1`, `ANTHILL_TEST_TWO_STEP_LOAD=1`), over the 524 tests of the domains and the 17 of `wi_4zrtg` | 541 passed, 0 failed, under each |
| the programs of steps 3 and 5 on the build of this tree | what the build with step 5 prints, but for the 8 lines of 13.3 |
| every test file is registered once; no probe file and no counter is left in the tree | checked |
| the Scala port (`sbt testFull`), on the tree as it is committed | 820 passed, 0 failed. Step 6 changes no text of the standard library and no file of the port; the run is for steps 2 and 3, which do |

Three probes were run in this tree after the full run. The counter and the printed line of 13.6
changed the code while they ran and restored it, and the restored files were compared with their
copies. The last program of finding 10 was a test file, removed again. No other text of the code
changed after the full run.

Committed on 2026-12-25, with steps 1 to 5 of the stage.

### 13.8 Left for stage S5 (the text)

Each is shown before it is applied.

- kernel-language §8.3, the order in which clauses are tried: "A sort's derived domain (§5.3) is
  tried in clause order alone inside each round of its generation". With the step that holds of
  the `fill` of any sort, one that a program writes too, and the order inside one size is the
  order in which its rules are written.
- kernel-language §5.3, where it says that a `fill` generates in rounds by size: what counts for
  the size is a rule of a `fill` whose head is a constructor with fields, in a program's `fill`
  as in the compiler's. A rule that gives its value in its body counts nothing (proposal 076,
  open question 12).
- Proposal 077 §6, "What goes". The table of domains is deleted. Two things of that list stay:
  the check that a domain's rules and the typer agree on a provider's layout (13.2), and the
  typer's own form of a call through a condition of a `where` block (12.3). The paragraph "The
  per-sort table" and point 3 under it describe the table as it was.

## 14. After step 6: a provider's layout is computed once, and kept

Built on 2026-12-25, after the stage was committed. It repairs the one goal that step 6 made
slower (13.6). The user, 2026-12-25: "about time - we can have cache, but it should be cache, not
parrallel source of truth".

### 14.1 What is built

Where a provider of `SortDomain` holds the providers of its sort's parameters is computed from the
sort's declaration and its provision, as step 6 left it (`fill_derive::domain_layout`). That
function now keeps its answer for a sort. Asked again for the same sort, it gives the kept
answer.

It is a cache, and not a second record of the layout:

- one function writes it, with its own answer, and nothing else writes it;
- it can be emptied at any moment, and no answer of a program changes;
- in a build with debug assertions, each use of a kept answer computes the layout again and
  compares the two. The test suites run such a build. So each kept answer that some test uses is
  compared with the computation, and a difference stops that test.

The table that step 6 deleted held the same three fields. It was written by the pass that makes
a sort's domain. The typer decides where a provider holds what, apart from that pass, and a
check compared the two after the load.

A kept answer is forgotten when something that it was computed from changes:

| a layout is computed from | where the kept answers are forgotten |
|---|---|
| the requirements of the sort, and the requirements of `SortDomain` | where the load forgets its kept requirement chains (`invalidate_requires_chain_cache`). The layout reads the requirements through those chains, so a kept layout is as new as the chains it was computed from |
| the conditions of a `SortDomain` provision that the program writes | the same place. Every pass that writes or changes a provision is followed by it |
| the type parameters of the sort, and which declaration the sort's name stands for | nowhere by a call. Three counts of the name table are kept beside the answers: how often a name moved to another declaration, how many type parameters are registered, and how many of them have their variable. An answer is used only where the three counts are what they were when it was kept |
| who answers the sort's domain: rules, the search, or a provision that the program writes | nowhere, and none is needed. A sort with no domain is not kept. A sort that has a domain keeps its kind: the two places that record a domain refuse to record one of another kind beside it |

Two older caches of the typer already keep what they read off a layout, for the same time:
whether a provision that the compiler makes has a condition, and the chain of such a provision
(`provision_layout_key_cache`, `provider_dict_chain_cache`). They are forgotten in the same
place.

### 14.2 The tests, and what each back-out fails

Five tests: four in `wi_v69ps_s4_layout_cache_test`, and one unit test of the cache in
`kb/fill_derive.rs`.

| test | what it does |
|---|---|
| T1 | 50 facts hold a function value each, and one rule tests each against `(Int64) -> Int64`. The 50 tests read a layout 150 times. The first search computes 2 layouts, counted, and a second search computes none |
| T2 | a search keeps the layout of `Pair`, which has one type parameter. A later load declares `Pair` again with a second type parameter. The layout read after it has both parameters, and the search answers what it answers in a KB where nothing was kept |
| T3 | a search keeps the layout of `Mark`, which has no requirement. A later load declares `Mark` again with a requirement, `requires WeakOrd[Colour]`, and no type parameter. The layout read after it has the conditions one place further on |
| T4 | a copy of the KB starts with nothing kept: asked for `Pair`'s layout, the copy computes it, and the original, asked again, does not |
| U1 | a kept answer is read under the three counts of the name table that it was kept at, and under no others: one count is moved at a time |

T2 and T3 use a later load that declares an earlier load's sort again. No error is reported for
it today (13.4, finding 9: named, and not built). It is the one way known to change the layout of
a sort after a search has read it.

Each back-out is a temporary change of the code, in one optimized build with debug assertions,
over the five tests and the 541 tests of the domains (the 524 and the 17 of `wi_4zrtg`): 546.
The script and what it printed: `docs/measurements/077-s4/cache/backouts.py`, `backouts.txt`.

| the change | fails |
|---|---|
| none: the control | none; 546 passed |
| [K] a kept answer is never read | T1: each search computes 150 layouts. T4: its control, where the original computes its layout again |
| [F] the kept answers are not forgotten with the requirement chains | T3: the comparison with the computation stops it |
| [S] the three counts are not compared | U1 |
| [F] and [S]: nothing is ever forgotten | T2, T3 and U1 |
| [P] a copy of the KB takes the kept answers | T4: the copy computes none |
| [C] a kept answer is not compared with the computation | none, and none should: nothing is stale |
| [F] and [C] | T3, by its own assertion: the conditions are read at the old place |
| [F], [S] and [C] | T2, T3 and U1; T2 and T3 by their own assertions |

Under every back-out the 541 tests of the domains pass. Inside one load, and in the searches after
it, no layout changes once it has been computed. The forgetting is needed where a later load
changes a sort of an earlier one, which T2 and T3 do.

T2 passes under [F] alone and under [S] alone, by design: the later load registers a type
parameter, which moves a count, and it forgets the requirement chains too. Either one empties
the cache. U1 is the test of the counts by themselves. No program is known that needs them: a
load forgets the requirement chains after it has read the declarations, and under [S] alone no
test reads a stale answer. The counts are there for a reader of a layout that runs earlier in a
load than that. No such reader is known, and none is ruled out.

**Found by the review (`/code-review high`), and repaired.** As first built, a copy of the KB
took the kept answers with it. The kept requirement chains start empty in a copy, so there a
kept layout could be older than the chains that a computation reads. The tests copy the loaded
standard library for each test, so nearly every test ran on such a copy. Repaired: the cache
starts empty in a copy too. T4 and the back-out [P] are its test. No program is known that gave
a wrong answer: the difference needs a reader of a layout in a later load before that load
forgets its chains.

### 14.3 Time

Two release builds of the command line, with no debug assertions: the tree as committed
(a3ace12fd), where a layout is computed at each ask, and this tree. The files:
`docs/measurements/077-s4/cache/run-time.txt`, `function-values-gen.py`, `layouts.anthill`.

| what is measured | without the cache | with the cache |
|---|---|---|
| one layout, asked 2 000 000 times in a loop, for seven sorts, three runs | 0.13 to 0.44 µs | 0.01 to 0.03 µs |
| a search with one test of a function value against `(Int64) -> Int64` for each of 20 000 answers, three samples | 193.9, 199.6, 202.9 ms | 198.3, 198.0, 176.1 ms |
| a search with ten such tests for each of 20 000 answers, two samples | 1413.3, 1399.9 ms | 1258.2, 1265.1 ms |

One test reads three layouts. With one test an answer the time of the whole command cannot tell
the two builds apart: two samples of one build differ by more. With ten tests an answer the
search is 11.0 % and 9.6 % shorter with the cache: 0.78 and 0.67 microseconds less a test.

**A correction of 13.6.** It says that step 6 made such a test slower by 1 to 2 microseconds.
That was measured between two builds with debug assertions, which is the build that the tests
run. In a release build, which is what a user runs, one test computed three layouts for about
0.7 microseconds, and that is what the cache takes away.

In a build with debug assertions the cache saves no time, by design: each use of a kept answer
computes the layout again, to compare.

### 14.4 The checks on the cache as it stands

All on this tree, after the repair of the review's finding. MEASURED 2026-12-25.

| check | result |
|---|---|
| `scripts/test.sh`, every crate | 13 892 passed, 0 failed, 26 ignored, 36 binaries. Before the cache: 13 887. The five more are the five tests of 14.2 |
| `scripts/families.sh` | ok: seven families, 8 465 programs, no verdict moved |
| the 546 tests of the back-outs, loaded in one call (`ANTHILL_TEST_FRESH_LOAD=1`) | 546 passed |
| the same, loaded in two steps (`ANTHILL_TEST_TWO_STEP_LOAD=1`) | 546 passed |
| the back-outs of 14.2 | each change fails the tests that 14.2 names for it, and no other |
| the 48 probe programs of step 6, which no test holds (`docs/measurements/077-s4/step6/probes/`: the 46 of section 13, and the two of `twice.rs.txt`, 13.4) | all 48 pass; the 193 lines that they print are those that they printed at step 6 |
| every test file under `tests/include/` is registered once; no temporary test file is left | yes |
| `/code-review high` on the change | one finding, repaired (14.2) |

Not run for this change: the Scala port, which the change does not touch (`sbt testFull` passed
820 on the tree that the cache was built on).

In the build that these tests run, every use of a kept layout computes the layout again and
compares the two. So each of the 13 892 tests that reads a kept layout also checked it.

## 15. The two fixes of step 6d that are typing at load: measured, not built

*(2026-12-25, later: both fixes are written, as a patch that is not on `main`, with no test yet. Their state, what moved in each program, the cases found beside them and the first steps are in `docs/measurements/077-s4/step6d-typing/RESUME.md`. This section is what was measured BEFORE them.)*

The note of 2026-12-21 on this ticket leaves two fixes of stage S3b's step 6d here (11.5, "The
user's two questions"). Both are decided: the user, 2026-12-12 (`docs/design/077-s3b-check-member.md`,
the step list, 6d). Neither is built. Measured 2026-12-25 on the build of today (the debug build
of the command line; no product code is changed since commit 32d7d2e03). The programs, the script
and what it printed: `docs/measurements/077-s4/step6d-typing/` (`run.sh`, `answers-before.txt`).

**Fix 1: a column whose type is written with a type constructor is read as the type that it
reduces to.** Over `rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true` and
`rule colT(?r: (x: Int64, y: Int64)) :- true`:

| program | `colC`, today | `colT`, the type that `Concat` reduces to |
|---|---|---|
| a goal whose argument is known at load to be `(x: Int64, y: Int64)` | refused at load: "expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)" | answers |
| a goal whose argument is not known at load (`recs(1, (x: 1, y: 2))` beside `recs(2, 7)`) | loads; no answer | answers 1 |
| the same with `Without[T = (x: Int64, y: Int64), Drop = (y: Int64)]` and `(x: Int64)` | loads; no answer | answers 1 |
| a goal with a variable that has no value, at `Bool` fields | one answer, no value, not decided | the four values |
| the constructor inside a list, `List[Concat[…]]` | loads; no answer | answers 1 |

Beside the fix, measured and not decided: a parameter of an operation written with `Concat` is
not reduced either (a call with a value of the reduced type is refused, and the body cannot read
a field of the parameter); a field of an entity written with `Concat` takes a value of the
reduced type; a typed variable of a query written with `Concat` gives no answer; with a type
parameter of the rule inside the constructor (`Concat[A = A, B = (y: Int64)]`) the goal loads and
gives no answer.

**Fix 2: a column at a type with a higher-kinded parameter keeps the constructor that is written
there.** Over `sort HK[F[T]] end` and `sort OptTag entity otag(n: Int64) requires HK[F = Option] end`:

| program | today |
|---|---|
| `rule colO(?x: HK[F = Option]) :- true`, with the goal `colO(otag(n: 1))` | refused at load: "the type of `colO`'s column `_1` is left open at this goal: it is `HK[F = Option[T = ?T]]`" |
| the goal `SortDomain[HK[F = Option]].check(otag(n: 1))` | loads, and holds |
| `operation numOf(x: HK[F = Option]) -> Int64 = 1`, called with `otag(n: 1)` | loads, and answers 1 |

Where each is read (from the code, nothing changed): the pass of the loader that completes the
written types of a rule head (`load::expand_rule_head_bound_type_params`,
`expand_unwritten_type_params_named`). It gives a type variable to every parameter that is not
written, and it does so inside `F = Option` too. The typer reduces a type constructor at the
result of a call (`typing::reduce_type_ctor`), and not at a written column.

### 15.1 As built (2026-12-25)

Built in a second worktree by a background session of the same day, from the patch kept at the
shutdown; put on `main`, reviewed and repaired there. The record of the build is
`docs/measurements/077-s4/step6d-typing/RESUME.md` (what was decided and ruled out, and 27 more
programs with what two builds print).

**What is built.**

| fix | what a program sees | where |
|---|---|---|
| 1 | A rule head's column, and a query's typed variable, written with a type constructor (`Concat`, `Without`, and the others of that family) is read as the type it reduces to. It holds also where the constructor is written inside another type (`List[Concat[…]]`), through an alias, and for constructors nested in each other | `typing::written_bound_reduced` (`kb/typing/type_ctor.rs`), called by the sweep over the rule heads (`load::expand_rule_head_bound_type_params`) and for a query's typed variable (`typing::typed_query_variable_goals`) |
| 2 | A constructor written bare at a higher-kinded parameter stays bare: `HK[F = Option]` is a whole type. It holds by name and by position, beside a second parameter, inside another type, and for a query's typed variable | `load::constructor_written_bare_at`, read by `load::expand_unwritten_type_params_named` |

**What moved**, of the 13 programs of the folder (`answers-before.txt`, `answers-after.txt`):

| program | before | with the fixes |
|---|---|---|
| `column-at-a-type-constructor` | refused at load: "expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)" | loads; `viaC` answers 1 |
| `column-at-a-type-constructor-value-not-known-at-load` | `viaC`: no answer | `viaC` answers 1 |
| `column-at-a-type-constructor-without` | `viaW`: no answer | `viaW` answers 1 |
| `column-at-a-type-constructor-generates` | `colC(?r)`: one answer, `?r` has no value, not decided | the four values, as `colT(?r)` |
| `column-at-a-type-constructor-nested` | `viaL`: no answer | `viaL` answers 1 |
| `query-variable-at-a-type-constructor` | the query written with `Concat`: no answer | `?r = (x: 1, y: 2), ?n = 1` |
| `column-at-a-higher-kinded-parameter` | refused at load: "left open at this goal: it is `HK[F = Option[T = ?T]]`" | loads; `viaO` answers 1 |

The other six do not move. One more place moves with fix 2, found while it was finished: a
query's typed variable at a higher-kinded parameter, `ho(?n, ?x: HK[F = Option])`, was refused
("leaves a type parameter unwritten") and now answers `otag(n: 1)` (section 6a of the RESUME).

**The review** (`/code-review high`, on `main`, 2026-12-25): one finding, repaired. The passes of
the reduction stopped where a pass left the kinds of constructor that it found, though the pass
had reduced something. Over `Without[T = Concat[A = Without[T = (a: Int64, b: Int64), Drop = (b:
Int64)], B = (c: Int64)], Drop = (c: Int64)]` the first pass reduces the inner `Without` alone, so
the column kept a constructor and took no value (measured with the build before the repair:
`three-constructors-in-turn.anthill` in the folder, `via` has no solutions and the control
answers 1). A later load would then have reduced the stored type further, after the goals of the
rule were made, which the load refuses. Now the last pass is the one that reduces nothing. The
same stop is in the code that reduces a call's result type (`kb/typing/apply.rs`), where it is a
stated approximation; it is not changed.

**The tests**: `rustland/anthill-core/tests/include/wi_v69ps_s4_step6d_typing_test.rs`, 19 rows,
each saying which back-out fails it.

**The back-outs**, measured on the final code over 1155 tests, the 19 rows and 1136 others
(`backouts.py` and what it printed, `backouts.txt`, in the folder). Each is a temporary change of
one file; the source is put back after each, and its hashes are compared.

| back-out | what it changes | rows that fail |
|---|---|---|
| control | nothing | 0 of 1155 |
| [S] | the sweep over the rule heads keeps every type as it is written | 9 |
| [Q] | a query's typed variable keeps its type as it is written | 1 |
| [H] | a constructor written bare at a higher-kinded parameter is expanded, as before | 7 |
| [P] | the passes of the reduction stop where a pass leaves the kinds of constructor that it found, as before the review | 1 |

Each fails the rows named for it and no other test of the selection. Two rows pass under every
back-out, by design: the control at the reduced type, and an application written at a
higher-kinded parameter.

**The checks on the tree that is committed** (2026-12-25, on `main`):

| check | result |
|---|---|
| the selection under the two other load recipes (`ANTHILL_TEST_FRESH_LOAD=1`, `ANTHILL_TEST_TWO_STEP_LOAD=1`) | 1155 passed, 0 failed under each |
| `scripts/families.sh` | ok: seven families, 8 465 programs, no verdict moved |
| every include file registered once | yes |
| the gate, `scripts/test.sh` | 13 918 passed, 0 failed, 26 ignored; 36 result lines; the recipe observed is the shared base |

Before the review's repair, the background session's gate on 6ed351865 with its patch: 13 917
passed, 0 failed, 26 ignored (18 rows then).

**Not done, and not measured.** The limit of 16 passes of the reduction is a load error, and no
test reaches it: no program is known that does. No time was measured: the sweep now reads each
typed rule head once more at each load. scaland is not touched.

### 15.2 Left for the user: what the two fixes do not decide

Each case has its program, with what the build before the fixes and the build with them print, in
the appendix of `docs/measurements/077-s4/step6d-typing/RESUME.md`. No test row holds any of
them. They are asked one at a time.

**DECIDED (2026-12-26): a type written with a type constructor is the type that it reduces to,
in every place where a program writes a type.** Asked: "Shall a type written with a type
constructor be the type that it reduces to in every place where a program writes a type?" The
user: "yes". It is way 1 below, and it covers cases 1, 4 and 5. It is not built, and
kernel-language does not say it yet: §5.3 says it of a rule head's column and of a query's typed
variable (16.11). What was shown with the question: since the first
fix, a typed column of a rule head written with a type constructor has the type that the
constructor reduces to, and so has a typed variable of a query (kernel-language §5.3, approved
2026-12-26, 16.11). In the other places where a program writes a type, the build keeps the type
as it is written. The shortest program that shows it is an operation's parameter:

```anthill
namespace tf1p
  import anthill.prelude.{Int64, Concat}

  operation getX(r: Concat[(x: Int64), (y: Int64)]) -> Int64 = r.x

  rule viaOp(?n) :- ?n <=> getX((x: 1, y: 2))
end
```

The load refuses it, before the fixes and with them
(`docs/measurements/077-s4/step6d-typing/operation-parameter-at-a-type-constructor-positional.anthill`,
measured 2026-12-26 on the build with the fixes), with two errors. At the call: "type mismatch
in getX.r (op-arg): expected Concat[A = (x: Int64), B = (y: Int64)], got (x: Int64, y: Int64)".
At `r.x`: "type mismatch in anthill.prelude.Concat.x: expected operation declared on the
receiver's sort, got no such member (dot dispatch)". So no value can be passed to `getX`, and
its body cannot read a field of `r`.

| the place where the type is written | what the build does today | case |
|---|---|---|
| a typed column of a rule head, a typed variable of a query | the type that the constructor reduces to | built |
| an operation's parameter | no value of the reduced type can be passed; the body cannot read a field | 1 |
| a field of an entity | the field takes a value of the reduced type; a pattern reads the field's type as it is written, so the value cannot be given to a column at the reduced type | 1 |
| a typed variable of a constraint | refused at load; the same constraint written at the reduced type loads | 4 |
| a `SortDomain` goal | refused at load: "`anthill.prelude.Concat` has no domain" | 5 |

Three ways.

1. One rule for every place: a type written with a type constructor is the type that it reduces
   to, wherever a program writes a type. The program above then loads, and `viaOp(?n)` answers 1
   (read from the rule; not built, not run). **My recommendation**: one spelling then means one
   thing in every place, and the rule names no kind of place.
2. Refuse at load a type constructor written at a place where the build does not reduce it, with
   a message that says to write the reduced type.
3. Leave the places as they are.

**Where the rule is built: DECIDED (2026-12-26), on the open ticket `WI-20261017-8QY61`.**
Asked: "Shall I write this rule as a note on the open ticket WI-20261017-8QY61, in place of a
new ticket?" The user: "yes". The note is written (the ticket's file, 2026-12-26). That ticket,
"a body is not checkable against a FieldOf / Project / Concat return type" (Open since
2026-10-17, waits on nothing), asks for the same reduction at one place: an operation's declared
return type, before its body is checked against it. The two other ways shown were a new ticket
beside it, and a build inside this ticket. Why not inside this ticket: each place keeps its
written type in a store of its own (an operation's parameter and return type, a field of an
entity, a typed variable of a constraint, the type of a `SortDomain` goal, a type argument in the
square brackets of a call, a type inside a tuple's field), and where an operand is a type
parameter the reduction is made after the type arguments are known. The two places that are
built took about 180 lines of code (the patch of 2026-12-25, before its review) and 19 test
rows. No new ticket: the queue keeps its 263 open tickets.

The note, as written:

> 2026-12-26, from WI-20261127-V69PS (docs/design/077-s4-plan.md, section 15.2). DECIDED by the
> user: a type written with a type constructor is the type that it reduces to, in every place
> where a program writes a type. Asked: "Shall a type written with a type constructor be the
> type that it reduces to in every place where a program writes a type?" The user: "yes". This
> ticket's place, an operation's declared return type checked against its body, is one of
> them. BUILT so far (WI-20261127-V69PS, commit 1c8fe322f): a typed column of a rule head and a
> typed variable of a query (kernel-language §5.3). NOT BUILT, each measured with its program
> (the plan, 15.2; docs/measurements/077-s4/step6d-typing/): an operation's parameter (no value
> of the reduced type can be passed, and the body cannot read a field); a field of an entity
> (it takes the value, and a pattern reads the type as it is written); a typed variable of a
> constraint (refused at load); a `SortDomain` goal (refused at load, "has no domain"). NOT
> DECIDED: a type that does not reduce (one field name on both sides of `Concat`, an operand
> that is no record type, an operand not written), which at a rule head's column loads and
> gives no value and at a call's return type is refused; a constructor inside a tuple's field;
> a constructor over a type parameter of the rule. When it is built, kernel-language says the
> rule once, and the two sentences of §5.3 on a rule head's column cite it.

**Case 1: a constructor written at a field or at an operation's parameter, given to such a
column.** Two programs load today and are refused with the fixes. In both, a type written with
`Concat` at a place that the fixes do not reach meets a column written with the same `Concat`.
Before the fixes both sides were the same type as written; the load was clean, and no value
could reach the column, so the rule answered nothing. With the fixes the column is the reduced
type and the other side is not.

```anthill
namespace cfc
  import anthill.prelude.{Int64, Concat}

  sort Holder
    entity holder(r: Concat[A = (x: Int64), B = (y: Int64)])
  end

  rule colC(?r: Concat[A = (x: Int64), B = (y: Int64)]) :- true

  fact held(1, holder((x: 1, y: 2)))
  rule viaH(?n) :- held(?n, holder(?r)), colC(?r)
end
```

| | the load | `viaH(?n)` |
|---|---|---|
| before the fixes | loads | no solutions |
| with the fixes | refuses `colC(?r)`: "type mismatch in colC._1 (rule-column): expected (x: Int64, y: Int64), got Concat[A = (x: Int64), B = (y: Int64)]" | |

The second program gives an operation's parameter `r: Concat[A = (x: Int64), B = (y: Int64)]` to
the column (`c-op-param-to-column`): it loaded, and is refused with "argument binding column `r`
has an incompatible type". A column written at the reduced type, `(x: Int64, y: Int64)`, refuses
both programs on the build before the fixes too, with the same messages.

What is behind both: a field's type and an operation's parameter's type written with a
constructor are not reduced. A field takes a value of the reduced type, and a pattern reads the
field's type as it is written; an operation's parameter refuses a value of the reduced type
(`field-at-a-type-constructor`, `operation-parameter-at-a-type-constructor` in the folder).

**Case 2: a type that the reducer refuses.** `Concat[A = (x: Int64), B = (x: Int64)]` (one field
name on both sides), `Concat[A = Int64, B = (y: Int64)]` (an operand that is no record type),
`Concat[A = (x: Int64)]` (an operand not written), `(p: Concat[…])` (a constructor inside a
tuple's field). At a rule head's column each loads and answers nothing, before the fixes and with
them. At a call's result type the same types are refused at load.

**Case 3: a constructor over a type parameter of the rule**, `rule colG[A](?r: Concat[A = A, B =
(y: Int64)])`: it loads and answers nothing, before and with the fixes.

**Case 4: a typed variable of a constraint written with a constructor** is refused at load,
before and with the fixes: "expected Concat[…], got (x: Int64, y: Int64)". The same constraint
written at the reduced type loads.

**Case 5: a `SortDomain` goal written at a constructor**, `SortDomain[Concat[A = (x: Int64), B =
(y: Int64)]].check(?x)`, is refused at load, before and with the fixes: "`anthill.prelude.Concat`
has no domain" (`docs/measurements/077-s4/bare-field/no-domain-a-type-constructor.anthill`,
measured again 2026-12-25 with the build that has the fixes). So a column written with the
constructor is the reduced type, and a goal written with it is not.


## 16. Stage S5, the text

Started 2026-12-25. Nothing is written into `docs/kernel-language.md` or into a proposal before
the user approves the piece. This section keeps what is decided for each piece, what is measured,
and the one question that is open. On 2026-12-26 it was cut down from 575 lines, which also held
each earlier wording and the talk about it. The user: "Why we keep full log of session in
077-s4-plan.md ?", and "yes" to cutting it.

**What S5 is** (the ticket's notes of 2026-12-21 and 2026-12-23, and the row S5 of 077 §8):
`docs/kernel-language.md` §5.3 and §8.7, and proposal 066 §3. One part waits: what
kernel-language says of a typed column's test and of its `fill` is written with the last stage
of `WI-20261221-KRBX3`. So a sentence of that kind is changed here only in the words that stage
S4 made untrue.

**The pieces.** They come from what each step left for the text (7.7, 8.9, 11.10, 13.8) and from
question 3.

| piece | where | what stage S4 made untrue | state |
|---|---|---|---|
| 1 | kernel-language §5.3, four places | the five primitive types write their domains in the library | decided 2026-12-25, applied, committed (16.1) |
| 2 | kernel-language §5.3: how the compiler makes a sort's `fill` | one `fill` rule for each constructor, as a program would write it | decided 2026-12-25, applied, committed (16.2) |
| 3 | kernel-language §5.4 and §5.3: a goal that calls a rule that a spec declares | part (a): what such a rule is, and whose clauses a goal runs. Part (b): a `SortDomain` goal at a type that has a type variable inside | decided 2026-12-26: part (a) applied, committed 2026-12-27; part (b) gets no sentence (16.3) |
| 4 | kernel-language §8.7, the `where` block | a `SortDomain` block whose rule calls a typed rule of its sort needs the condition | no sentence: §8.7 says it already. A wrong answer of the build was found on the way (16.4) |
| 5 | kernel-language §8.3, the order in which clauses are tried | it holds of the `fill` of any sort, one that a program writes too | decided 2026-12-26, applied, committed 2026-12-27 (16.5) |
| 6 | kernel-language §5.3: what counts for the size of a value | a rule of a `fill` whose head is a constructor with fields | decided 2026-12-26, applied, committed 2026-12-27 (16.6) |
| 7 | proposal 077 §1 and three places of §9 | the `fill` and the `check` of `Int64` are written over `is_int64` | decided 2026-12-26, applied, committed 2026-12-27 (16.8) |
| 8 | proposal 077 §6, "What goes" | the table of domains is deleted; two things of the list stay | decided 2026-12-26, applied, committed 2026-12-27 (16.9) |
| 9 | proposal 077, the last item of §6, the row S4 of §8 (question 3; its note for §1 is piece 7) | two notes | the last item of §6: decided with piece 8, applied (16.9). The row S4 of §8: no text (16.9) |
| 10 | proposal 066 §3, the bullet "The block admits operations only" | a `where` block holds rules too | decided 2026-12-26, applied, committed 2026-12-27 (16.10) |
| 11 | kernel-language §5.3, a sentence on a type constructor such as `Concat` | a typed column of a rule head written with one has the type that it reduces to (the first fix of section 15). The second fix needs no sentence: §5.2 says it | decided 2026-12-26, applied, committed 2026-12-27 (16.11) |

**How a piece is shown to the user.** The sentences that the spec has now, word for word, with
the sentence that stands before them; the new sentences; why. A new sentence says only what the
spec does not say yet, and cites the section that says the rest. Words that the user could not
read in a question, with what to write: "bracket" (the type written in the square brackets), "a
spec's rule member" (a rule that a spec declares), "is the exception", "known", and "every goal"
where a `SortDomain` goal is meant. And the spec says what a program can observe, and what its
author must write; how the search gets it is left out (the user, 2026-12-26, quoted in 16.6).

### 16.1 Piece 1: the primitive types write their domains in the library

Decided, applied and committed (c9d6c59c0, which shows the old text and the new).

- *What changed.* Four places of kernel-language §5.3 say that the domain of a primitive type is
  written in the library (`Bool`'s two rules; `Int64`'s over `is_int64`), that `check` comes from
  those rules, and that the kernel builds no `fill` of a primitive type.
- *Why.* Steps 2 and 3 of stage S4 (questions 1, 4 and 6) removed the compiler's code for these
  five domains, and the library writes them (sections 7 and 8). That the kernel's test guards a
  typed column is not changed here: it goes with the rewrite of 060.
- *Asked:* "Shall the four places of kernel-language §5.3 read as the new text?" The user,
  2026-12-25: "yes".
- *Measured:* `primitive-domains.anthill`.

### 16.2 Piece 2: what the compiler adds for a sort is a block that a program could write

Decided, applied and committed (c9d6c59c0).

- *What changed.* One paragraph of kernel-language §5.3 with its listing. For a sort that writes
  no `SortDomain` the compiler adds a block that a program could write: one `fill` rule for each
  constructor, with one goal for each field, shown for `Letter` and `List`. The listing of `check`
  further down is not changed: what it says holds on today's build, and how a typed column uses
  `check` is rewritten with the rewrite of 060.
- *Why.* Step 5 of stage S4 (questions 8 and 9; 11.1). The old listing was in a notation that no
  program writes, and cited a section of proposal 060 that the rewrite removed and proposal 067,
  which is withdrawn.
- *Asked:* "Shall this paragraph of kernel-language §5.3, with its listing, read as the new
  text?" The user, 2026-12-25: "ok".
- *Measured:* `made-and-written.anthill`. A sort that writes no `SortDomain` and a sort with the
  same constructors that writes the block give the same first six values in the same order. So do
  two such sorts with a type parameter.

### 16.3 Piece 3: a goal that calls a rule that a spec declares

**Part (a): decided and applied 2026-12-26.** In kernel-language §5.4 the three
sentences that began "A spec's rule member is the exception (proposal 077), at a type with no
variable." read as six, which begin "If the relation is a rule that a spec declares, the goal is
allowed (proposal 077)." They say that such a rule has no clause in the spec, that a sort which
provides the spec writes the clauses, whose clauses the goal `Pick[Colour].pick(?x)` runs, and
that the goal is refused at load if no sort provides the spec at that type. The sentence before
them stays: a rule declared with no body in a sort with constructors is its case.

- *Asked:* "Shall the three sentences of kernel-language §5.4 read as the six new sentences?" The
  user, 2026-12-26: "yes".
- *Left to part (b):* the old words "at a type with no variable". Until part (b) is in, §5.4 does
  not say which type variables the type in the square brackets may have.
- *Measured:* `bracket-before-a-relation`, `bracket-before-a-rule-of-a-spec`,
  `rule-of-a-spec-no-provider`, `rule-of-a-spec-no-brackets`,
  `rule-of-a-spec-under-a-requirement`, `rule-of-a-spec-under-a-requirement-with-brackets`,
  `rule-with-no-clause-in-a-sort-with-constructors`.

**Part (b): a `SortDomain` goal at a type that has a type variable inside.**

Decided 2026-12-26:

- The text of the spec does not use the word "known". The user had the two sentences that defined
  it deleted: "I.e. its loop and tell nothing to to reader.    I thin we can delete those
  sentences." The rule agreed on 2026-12-24 stands as Question 9 records it.
- A sentence that repeats §8.7 is taken out. The user: "if it is wrtiien at 8.7 -- why we
  duplicate it ?" So is "Without the condition, the goal is refused at load": §5.3 says it.
- **The case that today's build refuses is built with the rest of 060 §7, in
  `WI-20261221-KRBX3`, and not in this ticket.** The case: a `SortDomain` goal that the program
  writes at a type with the rule's type parameter inside, in a rule that is not in a `where`
  block (`goal-in-a-rule-with-a-written-requirement`: `rule pairsOf[E](?i: MPair[E]) :-
  SortDomain[E], SortDomain[MPair[E]].fill(?i)`). No rule of the language stands behind the
  refusal: Question 9 allows the program. Step 5 built the goal for a `where` block only, since
  every rule that the compiler adds is in such a block (11.2, 11.8). A note on that ticket,
  written 2026-12-26, has the four conclusions below. Asked: "Shall I add that note to the ticket
  WI-20261221-KRBX3 and go on with the text of this ticket?" The user: "Can rule use
  type-variable whoch are not passed to him -- no.  And SortDomain without type-variables we can
  synthesize.  Ok.   agree".

The four conclusions, thought through with the user 2026-12-26:

1. *The passing of a `SortDomain` stays.* For a type with no type parameter nothing is passed:
   the load builds the provider. For a type that has the rule's type parameter inside, only the
   citation that fixes the parameter knows the type. A copy of the rule for each type was
   weighed; the user: "Make a copy, I think, is worse then threading".
2. *It is by the rule head, in one pass, with no call graph.* A rule takes one `SortDomain` for
   each of its type parameters, whether its body reads it or not; each is the type of a head
   column (kernel-language §5.3). A goal reads only the head of the rule that it calls. With
   "only where it is used or passed", the order between rules would come back. The price: one is
   passed also to a rule that never reads it, as `rule same[E](?x: E, ?y: E) :- ?x <=> ?y`.
3. *A rule writes no `SortDomain[E]` for it.* 060 §7: "A typed column at a type parameter is such
   a requirement too: each citation passes the `SortDomain` of the type it fixes (077 §4)". 077
   §4: "A typed column needs no written `requires`: it IS the declaration of its requirement".
   The user, of writing it for each new typed variable: "this will be too much boilterpate". The
   definition under Question 9 names "a requirement that the rule writes" and leaves the typed
   column out: by 060 §7 a type parameter is known in every rule that has a typed column at it.
4. *What today's build has of it* (measured, the table below). A typed column gets its values
   through two generic rules with nothing written. A goal that the program writes reads a written
   requirement only, and at a type with the parameter inside it is refused in a rule also where
   the requirement is written.

**No sentence is added for part (b)**: decided 2026-12-26. Asked: "Shall piece 3 end with part
(a), with no new sentence for part (b)?" The user: "Yes". What a `where` block may write is in
§5.3 already. Its paragraph on what the compiler adds (piece 2) says: "It adds a
block that a program could write in the sort's declaration.", "The body has one goal for each
field: `SortDomain[F].fill(?v)`, where `F` is the field's type." and "If a field's type names a
type parameter `E` of the sort, the provision has the condition `SortDomain[E]`." The three
sentences on the parameter's `check` in such a block stay ("In a provision's `where` block, the
parameter's `check` reads the provision's condition (§8.7)." and the two after it). The case of a
rule outside a `where` block is not built, so the spec has no sentence on it.

**Measured 2026-12-26**, a `SortDomain` goal and a type variable, on the build of f03836356. The
programs, `run.sh` and what it printed (`answers.txt`) are in `docs/measurements/077-s4/s5-text/`.

| the goal | the rule that it is written in | program | the load | the answer |
|---|---|---|---|---|
| `SortDomain[E].fill(?v)` | the `where` block of a provision with the condition `SortDomain[E]` | `made-and-written` | loads | a typed column at `WBox[Letter]` gives its values |
| `SortDomain[MPair[E]].fill(?i)` | such a block | `goal-with-a-known-variable` | loads | a typed column at `WOuter[Bool]` gives four values |
| `SortDomain[MPair[E]].check(?i)` | such a block, in its `check` rule | `check-goal-with-a-known-variable` | loads | `isOuter(?n)` answers 1 |
| `SortDomain[MPair[E]].fill(?i)` | the same block with the condition left out | `goal-with-an-unknown-variable` | refused: "such a goal is read in a provision's `where` block, through a `SortDomain` condition" | |
| `SortDomain[T].check(?x)` | a rule of `sort Wrap[T]` | `goal-at-the-parameter-of-the-sort` | loads | `Wrap[Bool].isT(true)` holds |
| `SortDomain[T].fill(?x)` | a rule of `sort Wrap[T]` | `fill-goal-at-the-parameter-of-the-sort` | refused: "a value of the sort's parameter is filled by a typed column" | |
| `SortDomain[List[T]].check(?x)` | a rule of `sort Wrap[T]` | `goal-at-a-type-with-the-parameter-of-the-sort-inside` | refused: "such a goal is read in a provision's `where` block" | |
| `SortDomain.check(?x)` and `SortDomain.fill(?x)`, no square brackets | a rule that writes the requirement `SortDomain[E]` | `check-goal-no-brackets-under-a-requirement`, `sortdomain-goal-under-a-requirement-no-brackets` | loads | `isE[Bool](true)` holds; `valuesOf[Bool](?x)` answers `true`, `false` |
| `SortDomain.fill(?x)`, no square brackets | `rule valuesOf[E](?x: E) :- SortDomain.fill(?x)`, which writes no requirement | `sortdomain-goal-no-requirement-no-brackets` | refused: "no requirement of the clause covers this goal" | |
| `SortDomain[E].check(?x)` and `SortDomain[E].fill(?x)`, with the square brackets | the same two rules | `check-goal-with-brackets-under-a-requirement`, `goal-at-the-variable-in-a-rule-with-a-written-requirement` | refused: "expected the relation written without the bracket" | |
| `SortDomain[MPair[E]].fill(?i)` | `rule pairsOf[E](?i: MPair[E]) :- SortDomain[E], SortDomain[MPair[E]].fill(?i)` | `goal-in-a-rule-with-a-written-requirement` | refused: "the bracket's type holds `?E`, which is no type parameter, so no `SortDomain` is passed for it" | |
| no `SortDomain` goal: typed columns only | `anyOf[E](?x: E)`, called by `pairsVia[F](?p: MPair[F])`, called by `boolPairs(?p: MPair[Bool])`; no requirement is written | `typed-columns-through-two-rules` | loads | `boolPairs(?p)` gives the four pairs |

### 16.4 Piece 4: the `where` block of a `SortDomain` provision (kernel-language §8.7)

**No sentence is written.** What 11.10 left for the text is in §8.7 already, for any spec: "A
rule reads the `SortDomain` of its sort's parameter for a typed column, and for a goal that needs
it (§5.3)." / "A call through the spec reads it from the provision's `SortDomain` condition at
that parameter." / "If the provision states no such condition, the load is refused." Step 5 made
the build do so where the spec is `SortDomain` itself (11.4: `line-with-condition`,
`line-no-condition`, `block-no-condition`). Told to the user 2026-12-26, with piece 5.

**Found on the way, 2026-12-26: a wrong answer.** §8.7 also says: "A sort-level `requires
SortDomain[T = T]` serves as that condition." Each program below has `sort LBox[E]` with the line
`requires SortDomain[E]`, `entity lbox(v: E)` and `rule anyE(?x: E) :- true`, and outside the
sort `rule anyLB(?x: LBox[Colour]) :- true`. Measured on the build of f03836356:

| what the sort writes besides | program | the load | the answer |
|---|---|---|---|
| a block of another spec: `provides Pick[LBox[E]] where rule pick(lbox(?v)) :- anyE(?v) end` | `sort-level-requirement-with-a-block-of-another-spec` | loads | `Pick[LBox[Colour]].pick(?x)`: `lbox(v: red)`, `lbox(v: green)` |
| no `SortDomain`: the compiler adds the block | `sort-level-requirement-and-no-sortdomain-written` | loads | `anyLB(?x)`: the same two |
| `provides SortDomain[LBox[E]] where rule fill(lbox(?v)) :- anyE(?v) end` | `sort-level-requirement-with-a-sortdomain-block` | loads | **wrong.** `anyLB(?x)`: one answer, `?v` has no value, the answer is not decided; a warning is printed |
| the same block with `:- SortDomain[E]` on the provision too | `sort-level-requirement-with-a-sortdomain-block-that-writes-the-condition` | loads | **wrong**, the same |
| the block with the goal `SortDomain[E].fill(?v)` in place of `anyE(?v)` | `sort-level-requirement-with-a-sortdomain-block-goal-at-the-parameter` | refused: "write `:- SortDomain[T = E]` on the provision" | |
| the line `provides SortDomain[LBox[E]]` and the sort's own `rule fill(lbox(?v)) :- anyE(?v)` | `sort-level-requirement-with-a-sortdomain-line` | refused, three errors; one is the check that a domain's rules and the typer agree on a provider's layout (13.2) | |

So a sort that writes the requirement on the sort could not write its own `SortDomain`, and two
of the four ways loaded and gave no value.

**The cause** (found by a background session, 2026-12-26). A rule of the block needs the
`SortDomain` of `E`. The load decides which place of the provider the rule reads it from, and
took the place of the requirement written on the sort before the place of the provision's own
condition (`typing::block_members`, `sort_domain_conditions`). A goal at the type fills that
place. A typed column builds the provider from the type, and that way fills only the places of
the provision's conditions. So at a typed column the rule read an empty place. The block that
the compiler adds reads the place of a condition, and was right.

**The repair: built, and committed 2026-12-27 with the three refusals of 17.1.** Two parts, 61 lines of code in three
files. (1) At load, the sort's own `SortDomain` provision gets the condition `SortDomain[P]` for
each requirement `requires SortDomain[P]` written on the sort with no name, at a parameter where
the provision writes no condition (`typing::condition_domain_provisions_on_sort_level_requirements`).
This is §8.7's sentence, for the sort's own `SortDomain`. (2) A rule of a `SortDomain` provision
is no longer given the place of such a requirement.

Measured 2026-12-26, the six programs above, on the build of f03836356 and on the build with the
repair:

| program | before | with the repair |
|---|---|---|
| a block of another spec | the two boxes | the two boxes |
| no `SortDomain` written | the two boxes | the two boxes |
| the block, no condition | wrong: no value | `lbox(v: red)`, `lbox(v: green)` |
| the block that writes the condition too | wrong: no value | the two boxes |
| the block with the goal `SortDomain[E].fill(?v)` | refused at load | the two boxes |
| the line, with no `rule fill(?x)` declared in the sort | refused, three errors | refused, two errors: the rule head `fill` is taken to join `SortDomain`'s `fill`, and the message says to declare `fill` in the sort. With `rule fill(?x)` declared the line gives the two boxes |

**The review** (/code-review high, on the main tree, 2026-12-26): one finding, an answer that
moved. A written block none of whose rules reads the parameter's `SortDomain`, `sort Tag[E]` with
`requires SortDomain[E]`, `entity tag` and `provides SortDomain[Tag[E]] where rule fill(tag) :-
true end`: a typed column at `Tag[Set[Int64]]` gave `tag` before, and gives one conditional answer
with no value with the repair. `Set[Int64]` has no `SortDomain`. The block that the compiler adds
gives the same conditional answer there, before and after (measured). So with the repair the
written block and the compiler's block agree. A test row holds it. **It is what kernel-language
§8.7 says, so no question is left** (told to the user 2026-12-26): the requirement that the sort
writes is the condition of its own `SortDomain` provision, and `Set[Int64]` has no `SortDomain`,
so `Tag[Set[Int64]]` has none. The same sort without the line `requires SortDomain[E]` gives
`tag` at `Tag[Set[Int64]]`, before the repair and with it (measured 2026-12-26,
`r3-block-that-reads-no-domain-no-requirement.anthill`): a program that wants a value at every
`E` leaves the line out.

**Tests**: `wi_v69ps_s4_sort_level_requirement_test`, 15 rows (14 of the background session, and
the row that holds the review's finding), each saying which back-out fails it. On the main tree,
2026-12-26: the 15 rows pass. The back-outs, measured on the main tree over the 15 rows, each
taken out and put back, the files checked after:

| back-out | rows that fail | rows that pass |
|---|---|---|
| the three product files reverted | 11 | 4: the two controls (a block of another spec; the compiler's block), a goal at the type, and the refusal of a parameter with neither a requirement nor a condition |
| part 1 off: the load files no condition | 12 | 3: the two controls, and the block that writes the condition |
| part 2 off: the place of the requirement is given to the rule as before | 7 | 8 |

The background session measured the same three over the 281 tests named `wi_v69ps`, with its 14
rows: 10, 11 and 7 rows fail, and no other test fails under any. It also ran, in its worktree: the
281 tests, all passed; the whole `wi_tests` binary, 11 138 passed, 0 failed; `scripts/families.sh`,
ok, no verdict moved; the two other load recipes over the 281, all passed.

**The gate, on the main tree with the repair** (MEASURED 2026-12-26): `scripts/test.sh`, 13 933
passed, 0 failed, 26 ignored, 36 result lines (13 918 before, and the 15 new rows);
`scripts/families.sh`, ok, seven families, 8 465 programs, no verdict file changed; every include
file is registered once. The two other load recipes, on the main tree, over the 282 tests named
`wi_v69ps` (`ANTHILL_TEST_FRESH_LOAD=1`, then `ANTHILL_TEST_TWO_STEP_LOAD=1`; MEASURED 2026-12-26):
282 passed, 0 failed under each. scaland, `sbt testFull` after `sbt shutdown`, on this tree
(MEASURED 2026-12-26): 1 + 51 + 820 tests, 0 failed, 2 skipped, the 872 of the earlier runs.
scaland is not
touched.

**The programs**: `docs/measurements/077-s4/sort-level-requirement/`, copied from the background
session's worktree: 48 programs with `programs/run-all.sh`, what the build before and the build
with the repair answer (`answers-before.txt`, `answers-after.txt`), the comparison (`compare.txt`:
of 70 goals 23 moved, each on a sort that writes the requirement and its own `SortDomain`; 22 from
a wrong answer or a refusal to the right answer, and one, a column at `LBox[Set[Int64]]`, from a
box with no value to no value at all), the session's back-outs and runs. The two programs of the
review's finding are `r1-…` and `r2-…` there. **Ruled out by the session:** filling the place of
the requirement in the three places that build a provider from a type. It reached 142 added lines
in 6 files and was not complete.

**Found beside it, not changed, not asked.** A sort that writes the requirement with a name,
`requires D: SortDomain[E]`, and its own block gives one answer with no value and no warning,
before and after (measured). The same where the sort writes both the named and the unnamed
requirement.

**Also measured for this piece**, `sort OBox[T]` with `entity obox(v: Option[T])` and a `where`
block whose rule has the goal `SortDomain[Option[T]].fill(?v)`:

| the block is of | its condition | program | the load | the answer |
|---|---|---|---|---|
| `SortDomain` | `SortDomain[T]` | `sortdomain-block-condition-at-the-parameter` | loads | a typed column at `OBox[Letter]`: `obox(v: none)`, `obox(v: some(value: a))`, `obox(v: some(value: b))` |
| `SortDomain` | `SortDomain[Option[T]]` | `sortdomain-block-condition-at-a-type-with-the-parameter-inside` | refused (12.3: it goes with stage S4 of the build of the rewrite) | |
| another spec, `Pick` | `SortDomain[T]` | `block-of-another-spec-condition-at-the-parameter` | loads | `Pick[OBox[Letter]].pick(?x)`: the same three |
| another spec, `Pick` | `SortDomain[Option[T]]` | `block-of-another-spec-condition-at-a-type-with-the-parameter-inside` | refused: "write `:- SortDomain[T = T]`" | |

The last sentence of that paragraph of §8.7, "A goal `SortDomain[T = Option[T = T]]` written in
the rule reads a condition written at that same type", holds on today's build for the goal that
it shows, a requirement with no `fill` or `check` after it: `goal-sd-built-cond.anthill` of stage
S3b loads and `goal-sd-built.anthill` is refused, as then. The fourth row is another goal,
`SortDomain[Option[T]].fill(?v)`, which is read from the condition at the parameter. Not asked.

### 16.5 Piece 5: the order in which the rules of a `fill` are tried (kernel-language §8.3)

*What changed.* In the paragraph "The clauses are tried in CLAUSE ORDER, facts first", the
sentence "A sort's derived domain (§5.3) is tried in clause order alone inside each round of its
generation: its order within one size is the derivation's, base constructors first." is replaced
by four sentences, which stand as a paragraph of their own after it: a `fill` gives the values of
its type breadth-first, a smaller value before a bigger one; among values of one size the rules
of the `fill` are tried in the order written, those with a body and those with none alike; one
example. The sentence in brackets on the index, which followed the old sentence, now follows the
first sentence, which it explains; it is not changed.

*Why.* Since step 6 the order holds for a `fill` that a program writes too (question 10, way 1;
13.3). "Derived domain" and "the derivation's" name what §5.3 now calls the block that the
compiler adds. "Base constructors first" is the order in which the compiler writes its rules,
and §5.3 says it.

*Asked, twice.* First six sentences that named the rounds, with a sentence that the user asked
for ("Maybe add,  that this (rounds by size) will be changed later": proposal 076, Stage D,
`WI-20261225-H2K2R`): "yes", and applied. Then the user, on piece 6: "In general - why we write
this in kernel-language.md ?  We can say,  that fill should give us the elements to enumerate in
width-search order.  And how is this achieved - is an implementation details/". So the four
sentences name no rounds, and the sentence on proposal 076 is gone: nothing is left to announce.
Asked: "Shall §8.3 and the new paragraph of §5.3 read as shown here?" The user: "ok"
(2026-12-26). Applied.

*Measured 2026-12-26*, `order-of-the-rules-of-a-fill.anthill`, on the build of f03836356:

| what | the clauses, in the order written | the answers |
|---|---|---|
| an ordinary relation | `rule ord(?x) :- ?x <=> hb`, `rule ord(hr) :- true`, `fact ord(hg)` | `hr`, `hg`, `hb`: those with no body first |
| a `fill` that a program writes | `rule fill(?x) :- ?x <=> wb`, `rule fill(wr) :- true`, `rule fill(wg) :- true` | `wb`, `wr`, `wg`: the order written |
| the `fill` that the compiler adds for `mpair(a: MShape, b: MShape)`, `mdot(c: Colour)`, `mnone`, declared in this order | its rules are in the order `mdot`, `mnone`, `mpair` | `mnone`; `mdot(red)`, `mdot(green)`, `mpair(mnone, mnone)`; `mpair(mdot(red), mnone)` |
| a `fill` written in the order `wpair`, `wdot`, `wnone` | | `wnone`; `wpair(wnone, wnone)`, `wdot(red)`, `wdot(green)` |
| a `fill` written in the order `vnone`, `vdot`, `vpair` | | `vnone`; `vdot(red)`, `vdot(green)`, `vpair(vnone, vnone)`; `vpair(vnone, vdot(red))` |

### 16.6 Piece 6: a `fill` that a program writes, and the order (kernel-language §5.3)

*What changed.* A paragraph of five sentences is added after the paragraph "Finiteness is not a
condition.": a `fill` that a program writes gives its values in that order if each of its rules
has its constructor in the rule head; a rule that gives its value in its body gives its values
depth-first instead; the example of `BTree`, whose left branch stays `bleaf`; the load does not
detect such a `fill`.

*Why.* It is what the author of a `fill` must know, and it is decided, for proposal 076, open
question 12 (2026-11-28): a `fill` that binds its value in its body "is not generated fairly.
That is the author's to write otherwise … it is documented, not detected". Step 6 built it for a
`fill` that a program writes (13.3). A first wording, six sentences on what costs a unit of size,
was not applied: the user's words above. The spec says what a program can observe and what its
author must write, and not how the search gets it.

*Asked:* "Shall §8.3 and the new paragraph of §5.3 read as shown here?" The user: "ok"
(2026-12-26). Applied.

*Measured 2026-12-26*, `fill-that-gives-its-value-in-the-body.anthill`, on the build of
f03836356. `HTree` writes its two rules with the constructor in the rule head: the fourth tree of
`anyHTree(?t)` is `hnode(hnode(hleaf, hleaf), hleaf)`. `BTree` writes the two rules of the
example: the first five trees of `anyBTree(?t)` all have `bleaf` on the left.

### 16.7 The paragraph "Finiteness is not a condition." of §5.3, as the order only

The text is for `docs/kernel-language.md`, section 5.3 "Rule". It follows from the user's words
of 16.5: the paragraph describes the rounds. It is shown in two halves.

**The first half: decided 2026-12-26, applied.** *What changed:* the text from
"**Finiteness is not a condition.**" to "… which clause order alone never did." is three short
paragraphs now. (1) Finiteness decides only whether the stream ends; a sort with a recursive
constructor has infinitely many values, given one at a time; a finite sort ends. (2) A `fill`
gives the values breadth-first, a smaller value before a bigger one; the size of a value is the
number of constructors with fields in it; each value once, every value of size k before any of
size k + 1. (3) A tuple's components, the variables with no value inside a value that the goal
gives, and the typed columns of one rule head are counted together. *Left out:* the rounds, which
are how the search gets the order; "a part already bound cost nothing", which a program cannot
observe; "which clause order alone never did", which says what the build did before. *Asked:*
"Shall the first half of that paragraph of kernel-language §5.3 read so?" The user: "ok". A first
wording had "gives the values by size" in its bold line; the user could not read it ("What means
'gives the values by size'. ?!"), and the line says "breadth-first: a smaller value comes before
a bigger one".

*Measured 2026-12-26*, `order-of-values-by-size.anthill`, on the build of f03836356:

| goal | the answers, in order |
|---|---|
| `anyColour(?c)` | `red`, `green`; 2 solutions |
| `anyTree(?t)` | `leaf`; `node(leaf, leaf)`; `node(leaf, node(leaf, leaf))`, `node(node(leaf, leaf), leaf)` |
| `twoTrees(?t, ?u)` | `leaf, leaf`; `leaf, node(leaf, leaf)` and `node(leaf, leaf), leaf`; then three pairs of size 2 |
| `tupleOfTrees(?p)`, a column at `(Tree, Tree)` | the same six pairs, as tuples |
| `listOfTrees([?x, ?y])`, a column at `List[Tree]` | `leaf, leaf`; `node(leaf, leaf), leaf` and `leaf, node(leaf, leaf)`; then size 2 |
| `anyMix(?m)`: `mnone`, `mtwo(t: Two)`, `mnat(n: Nat)`, `mtup(p: (Colour, Colour))`, `mbool(i: Bool)` | `mnone`; then `mnat(zero)`, the four `mtup(…)`, `mbool(true)`, `mbool(false)`; then the four `mtwo(two(…))` and `mnat(succ(zero))` |
| `anyLetters(?l)`, a column at `List[Letter]` | `nil`, `[a]`, `[b]`, `[c]`, `[a, a]`, `[b, a]`, `[c, a]` |
| `firstTree(?t)`: `anyTree(?t), !` | `leaf`; 1 solution |

**The second half: decided 2026-12-26, applied.** *What changed:* the sentences
from "A fill that WAITS inside a round" to the end of the old paragraph. The five sentences on a
type parameter that a field's type leaves unwritten (`Duo`, `Holder`) stay as they are, as a
paragraph of their own. After them stand: (1) five sentences on the order among values of one
size: the rules of the `fill` in the order written (§8.3); in the block that the compiler adds, a
constructor with no field whose type names the sort itself before the others, and in a rule the
goals of such fields first; the example of `List[Letter]`; a cut after a `fill` keeps its first
value. (2) The paragraph of piece 6 (16.6), which now stands here so that its words "in that
order" follow the order that they mean. (3) A paragraph "A `fill` may give no value": asked for a
variable that has no value, such a `fill` waits, and the values of its type are not enumerated;
the four primitive types; a field of such a type stays without a value while the other fields
are enumerated (`tagged(c: Colour, n: Int64)`). This paragraph is the user's: "Also fill can do
nothing - it means we does not run enumeration for such types", "(do nothing = return delay)",
"for var". *Asked:* "Shall the second half of that paragraph of kernel-language §5.3 read as the
new text?" The user: "yes". After it the spec names no round anywhere.

*Left out, and why.* (1) "A fill that WAITS inside a round … not fair against it": it describes a
case where the build learns a type only while the program runs, and types are decided at load
(decision 51). No test shows it and no program was found that reaches it. A comment in
`rustland/anthill-core/src/kb/resolve.rs` (at `__size_round_end`) pointed to this sentence; it is
corrected (2026-12-27): the limit is stated there, as a limit of this build. (2) "A bound value is checked in round 0,
and a ground check costs per element …": a round and a cost. (3) Of the last sentence, "an
abstract sort, a spec": §5.3 says it above ("A sort with no constructors and no operations is
checked only at load", "Other sorts with no constructors have no domain yet").

*Measured 2026-12-26* on the build of f03836356. `order-of-values-by-size.anthill`: the table
above (`anyLetters(?l)`, `firstTree(?t)`). `order-of-the-rules-of-a-fill.anthill`: the compiler's
rules for `mpair(a: MShape, b: MShape)`, `mdot(c: Colour)`, `mnone` are in the order `mdot`,
`mnone`, `mpair` (16.5). `fill-that-gives-no-value.anthill`:

| goal | the answers |
|---|---|
| `anyInt(?x)`, a column at `Int64`; `anyString(?s)` | one answer, the variable has no value, the answer is conditional |
| `anyTagged(?v)`, a column at `Tagged` | `tagged(c: red, n: ?)` and `tagged(c: green, n: ?)`, each conditional |
| `intLater(?x)`: `rule intLater(?x: Int64) :- ?x <=> 3` | `3` |
| `taggedLater(?v)`: `?v <=> tagged(?c, 7)` | `tagged(c: red, n: 7)`, `tagged(c: green, n: 7)` |
| `anyToken(?t)`, a column at a sort with no constructors | one answer, `?t` has no value; the answer is not conditional |

### 16.8 Piece 7: proposal 077, how a primitive type writes its domain

The text is for `docs/proposals/077-rule-members-and-domain-provisions.md`. The piece has four
places: one bullet of §1 "The rule", and three places of §9 "The type test moves into
`SortDomain`: the member `check`": a bullet at line 418, and two rows of the table "What each use
becomes", at lines 451 and 453.

**§1, the bullet "A primitive's provision is written in the stdlib's source": decided
2026-12-26, applied.** Asked: "shall the bullet "A primitive's provision is written in the
stdlib's source" of proposal 077, section 1 (line 126), read as the new text, with `Int64`'s
block written over `is_int64`?" The user: "yes". The bullet now shows the block that `Int64`'s
declaration writes, with `fill` and `check` over `is_int64`. It says what `is_int64` holds of,
and that it waits while its argument has no value. It names the three other tests, and it keeps
`Bool`'s two cases. Two things went. One is the kernel's goal that takes a type as its argument
when the program runs: the user decided on 2026-12-14 that it is removed, and since stage S3b a
program that writes it is refused at load. The other is the name of a Rust table: a proposal
names nothing of the Rust code, and the table is not in the code any more. The block is the one
of question 1 (way A, 2026-12-23) and question 6 (way 1, 2026-12-24), and it is what the library
has (8.10).

**Not asked, for the build of the rewrite of 060 (`WI-20261221-KRBX3`).** Way A of question 1
said, in my words, that the `fill` line of the four types becomes `rule fill(?x) :- true` when
the rewrite is built: a `fill` that holds and leaves nothing waiting. The user, 2026-12-26, on
the spec's paragraph "A `fill` may give no value": "(do nothing = return delay)", "for var". A
`fill` that delays and a `fill` that holds differ in one thing that a program sees: over `rule
anyInt(?x: Int64) :- true`, the answer of `anyInt(?x)` is conditional with the first, and is not
with the second. Today's build gives the conditional answer, and kernel-language §5.3 says so.

**§9, the bullet "A primitive's `check` is a rule that its declaration writes" (line 418):
decided 2026-12-26, applied.** Asked: "Shall the bullet at line 418 of proposal 077, section 9,
read as the new text?" The user: "yes". The bullet said that a primitive's `check` is the
kernel's outer-type test, kept as a builtin, and showed `Int64`'s `check` over that test with the
type as its second argument. It now names the rule, `rule check(?x) :- is_int64(?x)`, and cites
§1, which shows the block and says what `is_int64` holds of and that it waits. The sentence on
`Bool` is not changed: it holds.

**§9, two rows of the table "What each use becomes" (lines 451 and 453): decided 2026-12-26,
applied.** Asked: "Shall the right column of these two rows of the table in proposal 077,
section 9, read as the new text?" The user: "yes". The table has two columns: what a program had
before proposal 077, and what it has under §9. The left column is not changed. In the row "an
infinite primitive's `fill`" the right column said "the same clause", which was the kernel's
test that takes a type as its argument; it now names the rule that the type's declaration
writes, `rule fill(?x) :- is_int64(?x)` for `Int64`, and says that its `check` has the same
body. In the row "the residual `domain(?_, Int64)`" the words "a primitive's outer-type test"
are now "a primitive's own test (`is_int64(?_)`)".

Measured on the build of f03836356 (`docs/measurements/077-s4/s5-text/answers.txt`). A value
that a typed column gives, with a field of `Int64` that has no value, leaves the goal
`is_int64` waiting on that field (`fill-that-gives-no-value.anthill`, `anyTagged(?v)`). So does
a typed column at `Int64` asked for a variable with no value, with the column's own test in
front of it, which the rewrite of 060 removes (`primitive-domains.anthill`, `n(?x)`). A `check`
goal at a sort with constructors, on a value with a part that has no value, leaves
`nonvar(?_), checkCase(?_)` waiting (`made-and-written.anthill`, `chkM(mnode(l: ?y, x: b))`; the
build prints the pair twice).

**Left as it is, and not asked.** The row "the whole check of a typed column with no fill"
(line 449) also names the outer-type test: "a function type, a spec, an abstract sort and a
tuple each get a `SortDomain` provision whose `check` is the outer-type test and whose `fill`
waits (open questions 4 and 9, decided)". Kernel-language §5.3 says of two of them: "The `check`
of a sort with no constructors and no operations holds of any value." and "A tuple's `check` is
its components' `check`." What a spec gets is open with `WI-20261225-C0GK0` (question 14).

### 16.9 Pieces 8 and 9: proposal 077 §6, "What goes", and the row S4 of §8

**§6 "What goes" of `docs/proposals/077-rule-members-and-domain-provisions.md` (line 276):
decided 2026-12-26, applied.** Asked: "Shall section 6 of proposal 077 read as the new text?"
The user: "Yes". The section is one list. It had seven items, and it has five. Two things went.
One is each name of a Rust function or table, and with the names the third and the fourth item,
which named nothing else: a proposal names nothing of the Rust code, and three of the parts
named there stay in the code (the table below). The other is the end of the last item, which
said that the kernel's test stays inside the primitives' provisions: the item now says that no
primitive's provision calls it, and that each is written over its type's own test (§1). The
words of the other items are kept.

**What the build has of each item of the old list** (read from the code and measured on the
build of f03836356, 2026-12-26; for this plan, not for the proposal).

| item | in the build |
|---|---|
| the per-sort table | deleted in step 6 (13). One part named in the item stays: the check that a domain's rules and the typer agree on a provider's layout (13.2) |
| the primitives' table and their derivation in Rust | gone since steps 2 and 3 (7, 8) |
| a call through the condition, and a written domain handed the whole provider | the use made by hand is gone since step 5. The form in which the typer writes a call through a condition of a `where` block stays, for a block of any spec (12.3) |
| a provider built from a type | the part that read the table is gone. One place still builds a provider from a type while the program runs. It goes with stage S4 of the build of the rewrite of 060 (12.3) |
| the written-domain special cases | gone. A written domain in a sort with a type parameter loads and answers (11). A rule named `domain` in a sort's body is an ordinary rule of the sort (measured, below) |
| both defects of the problem's row 2 | gone: `rule declaredSD[A](?w: List[T = A]) :- SortDomain[T = A], ?w <=> [?]`, cited as `declaredSD[A = Colour](?w)` from a rule body, loads and gives `[red]` and `[green]` (measured, not kept as a file) |
| `anthill.kernel.domain` as a name a program writes | refused at load (`kernel-goal-written-by-a-program.anthill`). No primitive's block calls it (8.10) |

**Found beside it, not asked.** A program that writes its domain in the old way loads with no
message, and its rule is not read. Over `sort Hue` with `hr`, `hg`, `hb`, the line `provides
SortDomain[T = Hue]` and `rule domain(?x) :- ?x <=> hr` in the sort's body, the typed column `rule
anyH(?x: Hue) :- true` gives `hr`, `hg` and `hb`
(`docs/measurements/077-s4/s5-text/domain-written-as-a-rule-named-domain.anthill`). The ticket
that retires that spelling is `WI-20260911-WT8WG`, which waits on this one.

**The row S4 of the table of stages in §8: no text.** Question 3 planned a note with the date
of a measurement: what the row's last column promises, "row 4's `Box` written as a provision
answers 4 / 2 / 3", holds since stage S2. A proposal holds no measurement of the build (the
proposal rule in `CLAUDE.md`), and the row is true as it stands. So nothing is written.

**The paragraph "The per-sort table" of "The problem", and point 3 under it: no text.** They
describe the table as it was before the proposal, which is what that section is for.

### 16.10 Piece 10: proposal 066 §3, what a `where` block holds

**The bullet "The block admits operations and rules" of
`docs/proposals/066-provision-member-blocks.md`, §3 "Syntax" (line 70): decided 2026-12-26,
applied.** Asked: "Shall this bullet of proposal 066, section 3, read as the new text?" The user:
"Yes". Proposal 066 is delivered (2026-09-19); proposal 077 amends this place, and the row S5 of
077 §8 names it for this stage. The bullet said "The block admits operations only". It now says
that the block admits operations and rules, rules since proposal 077 §2, and that each must be
one that the provided spec itself declares, as `SortDomain` declares `fill`. The word "rules"
left the list of what is written outside a block. A block holds rules since stage S2, and
kernel-language §8.7 says so. A rule that the spec does not declare is refused at load, as an
operation is (the user, 2026-12-19, "Refuse them now"; the note under question 2 of 066 §5).

**Left as it is.** The first sentence of 066 §1, "A provision's `:- goals` are in scope exactly
for the operations written inside that provision's block.", and the bullets under it speak of
operations, and hold of them. What holds of a rule in a block is in proposal 077 §2 and in
kernel-language §8.7: the new bullet points there.

### 16.11 Piece 11: kernel-language §5.3, a typed column written with a type constructor

**Three sentences of `docs/kernel-language.md`, §5.3 "Rule", in the paragraph that begins
"Other sorts with no constructors have no domain yet." (line 3396): decided 2026-12-26,
applied.** Asked: "Shall the sentence at line 3402 of kernel-language, section 5.3, read as the
three new sentences?" The user: "Yes". The sentence said of a type constructor such as `Concat`:
"A type written with it reduces to another type, which the test does not compute." The text now
says that a type written with it reduces to another type, that a typed column of a rule head
written with it has the type that it reduces to, and so has a typed variable of a query, and it
gives `rule colC(?r: Concat[(x: Bool), (y: Bool)]) :- true` with its four values. The first of
the two fixes of section 15 built this (commit 1c8fe322f; the user added it to step 6d on
2026-12-12). Measured on the build with the fix
(`docs/measurements/077-s4/s5-text/column-written-with-a-type-constructor.anthill`): `colC(?r)`
gives the four values, as the same rule written at `(x: Bool, y: Bool)` does. A build before the
fix gave one answer with no value.

**The second fix needs no sentence.** A constructor written bare at a higher-kinded parameter
stays bare at a rule head's column: `?x: HK[F = Option]`. Kernel-language §5.2 says it of every
place: "a sort written with parameters left out (`List`, `Pair[Int64]`) is, at a type
parameter, that sort with them open …, and at a higher-kinded one the constructor over them."

**Not changed, and tied to a case that is not asked yet.** The sentence after the place still
holds of a `SortDomain` goal written with a constructor: `SortDomain[Concat[…]].check(?x)` is
refused at load (15.2, case 5). Whether such a goal shall be reduced as a column is, is one of
the five cases of 15.2.

## 17. What this ticket measured and did not decide

Written 2026-12-26 and shown to the user once, before the ticket is delivered. Each row is a
case that a stage of this ticket measured, with its program. "Goes with" names the ticket that
will meet the case; "no ticket" means that nothing is filed for it.

**DECIDED (2026-12-26): cases 1, 2 and 3 are refused at load, inside this ticket.** Asked, after
the table of the six cases with no ticket: "Shall I make cases 1, 2 and 3 refusals at load inside
this ticket, before it is delivered?" The user: "yes". Each refusal says what is not built. They
are built (17.1). Cases 4, 5 and 6 stay recorded here; nothing is asked of them.

**The acceptance of the ticket on this tree** (the repair of 16.4, the three refusals of 17.1
and the text of section 16): `scripts/test.sh`, 13 946 passed, 0 failed;
`scripts/families.sh`, ok; scaland, `sbt testFull`, 872 tests, 0 failed. The checks, and the
first full run that stopped, are at the end of 17.1.

**No ticket.** Cases 1, 2 and 3 are refused at load now (17.1); the column says what the build did before.

| | the case | what the build did, and for cases 4 to 6 does | recorded |
|---|---|---|---|
| 1 | Two specs whose names end the same, each with a `where` block in one sort | The rules of the two blocks are one relation's. Measured 2026-12-26: over `ts1.left.Pick` and `ts1.right.Pick`, with `rule pick(red) :- true` in the block of the first and `rule pick(green) :- true` in the block of the second, the file loads with no message, and a goal through either spec gives `red` and `green`. No program of the repository writes it | 13.4, finding 7; `docs/measurements/077-s4/open-cases/two-specs-whose-names-end-the-same.anthill` |
| 2 | A sort with a field whose type holds a value (`Foo[T = Colour, N = 3]`) writes its own `SortDomain` block | The block is not read, with no message. The sort has no domain | 13.4, finding 11 |
| 3 | A sort writes a requirement with a name, `requires D: SortDomain[E]`, and its own `SortDomain` block | A typed column gives one conditional answer with no value, with no message; before the repair of 16.4 and with it | 16.4, "Found beside it" |
| 4 | A column and a goal at a sort that has a named requirement, the name not written (`Keyed`, with `requires O: WeakOrd[Colour]`) | The column `?k: Keyed` gives the values. The goal `SortDomain[Keyed].fill(?k)` is refused at load: "Write `O` in that `Keyed[…]`" | 13.4, finding 2 |
| 5 | A later load writes a second clause of `SortDomain` for a sort that has a domain | Three of five such loads are accepted. "One domain per sort" (the user, 2026-12-16) is checked among the clauses of one load. Only a program that loads in several steps through the Rust library can write it | 13.4, finding 4 |
| 6 | A later load declares a sort of an earlier load again | No error; the sort's domain stays the first load's. The command line seals the library's load, so only the Rust library can write it | 13.4, finding 9 |

**Goes with a ticket.**

| | the case | what the build does today | goes with |
|---|---|---|---|
| 7 | A sort with a field written with no type argument, `entity bag(l: List)` | The sort has no `SortDomain`: a typed column at it gives one conditional answer with no value (11.5, finding 1) | `WI-20261225-C0GK0`, in its description |
| 8 | An interface type (`Set`, `Stream`, `Map`), a spec (`Additive[Int64]`) | No `SortDomain`: a goal at one is refused at load (questions 13 and 14) | `WI-20261225-C0GK0`, in its description and notes |
| 9 | In proposal 077 §9, the row that names the outer-type test for a function type, a spec, an abstract sort and a tuple | Text only (16.8) | the proposal that `WI-20261225-C0GK0` starts with; noted on the ticket 2026-12-27 (17.2) |
| 10 | A type written with a type constructor, outside a rule head and a query's typed variable; a type that does not reduce; a constructor over a type parameter of the rule | 15.2 | `WI-20261017-8QY61`, noted 2026-12-26 with the user's rule |
| 11 | A program writes its domain in the way that proposal 077 removes: a rule named `domain` in the sort's body | Loads with no message; the rule is not read as the domain (16.9) | `WI-20260911-WT8WG`, which waits on this ticket; noted there 2026-12-27 (17.2) |
| 12 | What a `fill` that gives no value does when the rewrite of 060 is built: it waits, or it holds with nothing waiting | Today it waits, and the answer is conditional (kernel-language §5.3; 16.8) | `WI-20261221-KRBX3`; noted there 2026-12-27 (17.2) |
| 13 | In a rule with a written requirement, the goal `SortDomain[E].fill(?x)` written with the square brackets | Refused at load; the same goal with no brackets loads, and in a `where` block the brackets load (16.3; 12.3) | `WI-20261221-KRBX3`: a rule's written requirements are read there |
| 14 | A field that holds a function with an effect, `mbox(f: () -> String @ {Clock})` | The compiler's rule has a goal that a program may not write (11.5, finding 2; question 12) | `WI-20261221-KRBX3`, noted 2026-12-25 with the user's rule |

### 17.1 The three refusals, as built

The programs are in `docs/measurements/077-s4/open-cases/`, with `run.sh`, what the build before
the change answers (`answers-before.txt`: c9d6c59c0 with the repair of 16.4) and what the build
with the change answers (`answers-after.txt`).

**Case 1: two specs whose names end the same, each with a `where` block in one sort.**
`two-specs-whose-names-end-the-same.anthill`, whole:

```anthill
namespace ts1.left
  sort Pick
    sort T = ?
    rule pick(?x)
  end
end

namespace ts1.right
  sort Pick
    sort T = ?
    rule pick(?x)
  end
end

namespace ts1
  sort Colour
    entity red
    entity green
    provides ts1.left.Pick[Colour] where
      rule pick(red) :- true
    end
    provides ts1.right.Pick[Colour] where
      rule pick(green) :- true
    end
  end

  rule viaLeft(?x) :- ts1.left.Pick[Colour].pick(?x)
  rule viaRight(?x) :- ts1.right.Pick[Colour].pick(?x)
end
```

| | before | with the change |
|---|---|---|
| the load | loads, with no message | refused, at the second block: "`ts1.Colour` has a `where` block of `ts1.left.Pick` already, and `ts1.right.Pick` ends in the same name: the rules of a block are kept under the last name of its spec (`Pick`), so the rules of the two blocks would be one relation's. Two specs whose names end the same, each with a `where` block in one sort, are not built yet" |
| `viaLeft(?x)` | `red`, `green` | |
| `viaRight(?x)` | `red`, `green` | |

The same holds of the library's `SortDomain` beside a program's own spec named `SortDomain`,
each with a block in one sort (`library-sortdomain-beside-own.anthill`): before, the sort's
domain had the values of both blocks, and so had the program's own spec at the sort. The
control, two specs that end in two names (`two-specs-with-two-last-names.anthill`), answers
`red` through one and `green` through the other, before and with the change. A program cannot
write the second block with an alias of its spec: that is refused, before and with the change
(`alias-of-a-spec-at-a-block.anthill`).

**Case 2: a `SortDomain` that a sort writes and the load does not read.**
`field-type-holds-a-value-block.anthill`, whole:

```anthill
namespace c2b
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort Foo
    sort T = ?
    sort N = ?
    entity foo(v: T)
  end

  sort Holder
    entity holder(f: Foo[T = Colour, N = 3], c: Colour)
    provides SortDomain[Holder] where
      rule fill(holder(foo(red), red)) :- true
    end
  end

  rule anyHolder(?h: Holder) :- true
end
```

| | before | with the change |
|---|---|---|
| the load | loads, with no message | refused: "`c2b.Holder` writes its own `SortDomain` (at …:20:5), and `c2b.Holder` has no domain: field `f` of constructor `c2b.Holder.holder` has a type that holds a value, or is read off one (`Vector[Int64, 3]`, `Modify[c]`), and no domain is made for a sort with such a field yet. A domain written for such a sort is not read yet (not built)" |
| `anyHolder(?h)` | one answer, `?h` has no value, the answer is conditional | |

The same sort that writes its domain as its own rule and a `provides SortDomain[Holder]` line is
refused alike (`field-type-holds-a-value-line.anthill`). The same sort that writes no domain
loads and gives the one conditional answer, before and with the change
(`field-type-holds-a-value-no-domain.anthill`).

*One more kind of sort is refused by the same rule, found while it was built, and not shown to
the user before the build.* The rule as built: a sort that writes its own `SortDomain`, and that
the load gives no domain before it reads what the sort wrote, is refused. A sort with no
constructors that has no domain is such a sort too. `no-constructors-own-values-block.anthill`:
`sort Handle` with `operation make(n: Int64) -> Handle`, `operation size(h: Handle) -> Int64`
and a block `rule fill(?x) :- true`. Before: loads with no message, and the block is not read.
With the change: refused, "…`c2o.Handle` has no domain: a sort with no constructors has no domain
when its values are its own (an operation of its own returns or receives one), and no check of
them is built yet…". The same sort with no block loads, before and with the change. A sort with
no constructors that HAS a domain (no operation: `sort Abs[T]`,
`no-constructors-no-operation-block.anthill`) is not refused: its block is read, before and with
the change.

Not asked of a sort that has a domain: a later load's clause for a sort of an earlier load (case
5) is as it was.

**Case 3: a requirement of `SortDomain` written with a name, in a sort that writes its own
domain.** `named-requirement-block-calls-typed-rule.anthill`, whole:

```anthill
namespace x9
  import anthill.reflect.{SortDomain}

  sort Colour
    entity red
    entity green
  end

  sort LBox[E]
    requires D: SortDomain[E]
    entity lbox(v: E)
    rule anyE(?x: E) :- true
    provides SortDomain[LBox[E]] where
      rule fill(lbox(?v)) :- anyE(?v)
    end
  end

  rule anyLB(?x: LBox[Colour]) :- true
end
```

| | before | with the change |
|---|---|---|
| the load | loads, with no message | refused: "`x9.LBox`'s `SortDomain` block: `x9.LBox` writes a requirement of `SortDomain` with a name, `requires D: SortDomain[…]`. A domain that a sort writes reads no requirement through its name yet (not built): at a type that does not write `D`, its rules would be handed no `SortDomain`. Write the requirement with no name, `requires SortDomain[…]`" |
| `anyLB(?x)` | one answer, `lbox(v: ?_)`: the field has no value, the answer is conditional | |

Why it gave no value: the type `LBox[Colour]` of the column does not write `D`, and the rule of
the block was handed what the type writes at `D`.

The refusal is asked of the declaration: a sort that writes its own `SortDomain` (a block, or
its own `fill` under a `provides` line) and a requirement of `SortDomain` with a name. It is not
asked of what the rules of the block read. So, of the forms measured:

| the sort writes | before | with the change |
|---|---|---|
| `requires D: SortDomain[E]`, the block above | one conditional answer, no value in the field | refused |
| the same, and `requires SortDomain[E]` beside it | the same one answer | refused |
| the same, and the condition `:- SortDomain[E]` on the provision | the same one answer | refused |
| `requires D: SortDomain[E]`, the condition on the provision, and a block whose rule has the goal `SortDomain[E].fill(?v)` (`named-requirement-condition-written-goal.anthill`) | `lbox(v: red)`, `lbox(v: green)` | **refused**: it answered right before |
| `requires D: SortDomain[E]` and a block whose rule reads no domain, `rule fill(tag) :- true` (`named-requirement-block-reads-no-domain.anthill`) | `tag` | **refused**: it answered right before |
| `requires SortDomain[E]`, with no name, the block above (`requirement-with-no-name.anthill`): what the message tells to write | `lbox(v: red)`, `lbox(v: green)` | the same |
| `requires D: SortDomain[E]` and no `SortDomain` written (`named-requirement-no-written-domain.anthill`) | `lbox(v: red)`, `lbox(v: green)` | the same |

A rule of a block cannot call through the name either: `rule fill(lbox(?v)) :- D.fill(?v)` is
refused, before and with the change ("`D.fill` names nothing"). No program of the repository
writes a requirement of `SortDomain` with a name.

**Tests.** `rustland/anthill-core/tests/include/wi_v69ps_s5_three_refusals_test.rs`, 13 rows:
eight that a refusal holds, and five beside them that a refusal must not reach (the controls
named above). Each row loads its program and reads the load's errors, or asks the goal and
reads the values.

**Back-outs, measured 2026-12-26** (`open-cases/backouts.py`, and what it printed,
`backouts.txt`). Each is one change of the loader, applied, measured and taken out by the
script, over the 636 tests of this ticket and of the domains. With no change all 636 pass.

| the change | tests that fail |
|---|---|
| no block is refused for the last name of its spec | 2: the two rows of case 1 |
| no written domain is refused as not read | 3: the three rows of case 2 |
| a sort with no constructors that has no domain counts as read | 1: the row of `Handle` |
| no named requirement is refused | 3: the three rows of case 3 |
| case 2 is asked of a sort that has a domain too | 2, both older tests: files presented again to a library that is not sealed, and a later load's clause for a sort of an earlier load |

No other test fails under any of them. The last line is the other direction: it measures that
the refusal of case 2 does not reach a sort that has a domain. Five rows pass under every
change, by design: the controls.

**Review.** `/code-review high` over the three refusals and their tests, 2026-12-26: no
important issue.

**Checks on this tree, 2026-12-26.**

| the check | the result |
|---|---|
| `scripts/test.sh`, the full run | 13 946 passed, 0 failed, 26 ignored, 36 result lines: the 13 933 of the run before the refusals, and the 13 new rows. It is the second run (below) |
| `scripts/families.sh` | ok: seven families, 8 465 programs, no verdict moved |
| the two other load recipes, over the tests named `wi_v69ps` | 295 passed, 0 failed under each (282 before, and the 13 new rows) |
| every file of `tests/include/` registered once | yes |
| the Scala suite | run on the tree before the three refusals (16.4: 872 tests, 0 failed); the refusals change no file of it |

*The first full run stopped.* The binary `wi_tests` died with signal 11 and no message after
6 543 of its 11 159 tests. No test failed, and every other binary of the run passed (2 794
passed, 0 failed, 19 ignored). Each of the 24 tests that were running at that moment passes on
its own. The same binary, run again twice on its own, passed both times (11 152 passed, 0
failed, 7 ignored). It is the intermittent crash of the open tickets `WI-20261104-5AZBW` and
`WI-20261223-AQJ2X`: the note of 2026-11-20 on the first describes it on this machine, with
this binary, this signal and a clean run of the same binary afterwards. The cause of that crash
is not found, so that this change has no part in it is read from those tickets and from the
reruns, and is not proven. The logs are under `rustland/target/` (`three-refusals-gate.log`,
`three-refusals-gate-2.log`, `three-refusals-wi-rerun-1.log` and `-2.log`,
`three-refusals-families.log`, `three-refusals-recipes.log`); that folder is not in the
repository.

The second full run used the same `wi_tests` binary, not rebuilt: one death in four runs of it.
The occurrence is a note on the ticket `WI-20261104-5AZBW`, added 2026-12-27. Asked: "Shall I
add today's crash as a note on the ticket WI-20261104-5AZBW (the date, the binary, signal 11
after 6 543 tests, and the two clean reruns)?" The user: "yes".

### 17.2 Three notes, for cases 9, 11 and 12: decided 2026-12-27, added

Three cases of the table "Goes with a ticket" were not written on the ticket that they go with.
A note for each was shown here word for word, with a table of the three in the message. Asked:
"Shall I add these three notes to their tickets?" The user: "yes". Added the same day, with the
text as shown:

| the ticket | the case | what the note records |
|---|---|---|
| `WI-20261225-C0GK0` | 9 | the row "the whole check of a typed column with no fill" of proposal 077 §9 still says what a spec and an interface type get; the proposal that the ticket starts with settles its text |
| `WI-20260911-WT8WG` | 11 | a sort that still writes its domain as `rule domain(?x)`, beside a `provides SortDomain[…]` line, loads with no message, and that rule is not its domain; whether the load says anything is not decided |
| `WI-20261221-KRBX3` | 12 | what the `fill` of an infinite primitive type does for a variable with no value once the rewrite is built: way A of question 1 has `rule fill(?x) :- true`, and the user's words of 2026-12-26 are "(do nothing = return delay)", "for var"; to be asked before the line is changed |

No question of this ticket is open.

**Committed 2026-12-27.** The user: "commit.  Have we runned code-review ?" Two commits on
`main`: the code with its tests, the two folders of programs and this plan; then the text of
stage S5 and the notes on the tickets. `/code-review high` was run on each part of the code
(16.4: one finding; 17.1: none). Checked before the commit, against the diff saved at each
review: the three product files of the repair are as they were after the first review's
finding was met; the loader differs from what the second review read in one doc comment;
`kb/resolve.rs` has a comment only; the headers of the two test files got the measured
back-outs.

**Merged and pushed 2026-12-27.** Asked: "Shall I merge the six new commits of the remote `main`
into the local `main`, and push `main` to `origin`?" The user: "yes". The merge is a96ab8f46,
and the remote has it (17.3). The ticket is delivered the same day (17.4).

### 17.3 The remote `main` has moved (2026-12-27)

`origin/main` is at 176d844ac, six commits after c9d6c59c0, where this work stands. They hold a
change of the typer with its tests (`WI-20261020-JV9J6`: a function value in a construction),
a paragraph of kernel-language §4.6, a README with the build steps, the license, and tickets.

The uncommitted work merges with them with no conflict. Measured with a scratch commit of this
working tree and `git merge-tree`: neither the branch nor a file of the working tree is touched,
and no branch points to the scratch commits. A checkout of the merged tree is at
`.claude/worktrees/merge-check-20261227` (the generated parser files are copied into it from the
main tree, as a fresh checkout has none).

| the check, on the merged tree | the result |
|---|---|
| `scripts/test.sh`, the full run | 13 953 passed, 0 failed, 26 ignored, 36 result lines: the 13 946 of this tree, and the 7 tests that the remote's commits add |
| `scripts/families.sh` | ok: seven families, 8 465 programs, no verdict moved |
| the two other load recipes, over the tests named `wi_v69ps` | 295 passed, 0 failed under each |
| the Scala suite, `sbt testFull` | 872 tests, 0 failed, 2 skipped |

The code that was merged and measured is the code of this working tree: the two trees differ in
the plan and in three ticket notes only (compared as trees, 2026-12-27). The remote had not
moved again when the runs ended.

**The merge is made and pushed, 2026-12-27: a96ab8f46.** The remote had not moved. Compared as
trees, the code of the merge is the code of the checkout that the table measures. The two differ
in this plan and in three ticket notes (17.2), which were added after the checkout was made; the
three tickets load with their notes (`anthill-todo show`, each), and no test reads the
repository's own tickets. So nothing was run again on the merge.

### 17.4 The ticket is delivered: 2026-12-27

Asked, with the note shown word for word in this section: "Shall I add this note to the ticket
WI-20261127-V69PS, mark the ticket as delivered, and commit and push that record to origin
main?" The user: "yes".

Done the same day. The note is the last one on the ticket: what was built, with the commits of
each stage; the acceptance as measured on the code of the merge a96ab8f46 (`scripts/test.sh`,
13 953 passed, 0 failed; `sbt testFull`, 872 tests, 0 failed); and what is not built here, each
with the ticket that has it. The ticket's status is `Delivered`, and its file is in
`anthill-todo/delivered/`. The tool's check of the store passes (`anthill-todo fsck`: "layout
ok").

Of the five tickets that waited on this one, three are ready to start now: `WI-20260911-WT8WG`,
`WI-20261205-SQ17T` and `WI-20261225-C0GK0`. `WI-20261221-KRBX3` still waits on
`WI-20261105-MP9C8`, and `WI-20261127-DAPCN` waits on `WI-20261221-KRBX3`. The tool lists 278
tickets ready to start, where it listed 276 before the delivery.
