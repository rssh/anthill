# Proposal 077 and its ticket, read again after the rewrite of 060

**What this file is for.** The user, 2026-12-21: "why we do review of 060 -- we worked on 077
implementation and discover, that check is called during fill (when argument is bound) and do deep
walk for arguments. To optimize this, we come to other model, when we statically set bounds between
typed and untyped variables. Now, knowing new 060, lets review 077", and then "and 077
implementation ticket."

This file reads proposal 077 (`docs/proposals/077-rule-members-and-domain-provisions.md`) and its
ticket (`WI-20261127-V69PS`) against the draft of the new 060 (`docs/design/060-draft.md`). For each
part it says whether the part stays, changes or goes. Then it says what the reading found.

**Changed in 077 after this review (2026-12-23).** The changes to 077 that go with the rewrite are
listed after §10 of [`060-draft.md`](060-draft.md), and are written into 077. Four more passages
were changed the same day, each asked and approved. The note of §9 and the note of open question 9
are reworded, with the review of proposal 060.1
([`060.1-review-after-060.md`](060.1-review-after-060.md), section 3.6). The row S5 of the table
of stages and the "Amends" line name the text of 060 that they cite
([`060-077-ticket-review.md`](060-077-ticket-review.md), section 3.3).

**What is measured, and what is read.** Section 3 is measured, on 2026-12-21, with the build of
that day (the tree of commit 05b867c04). Its programs are in `docs/measurements/077-review/`, with
the scripts that run them (`run.sh`, `run2.sh`, `run-small.sh`) and what they printed
(`today.txt`, `today2.txt`, `today3.txt`, `part-today.txt`, `cut-today.txt`). Every sentence that
says "the draft", "way 1" or "way 2" is read from rules on paper. None of the new rules of 060 is
built.

**Nothing is changed by this file.** Proposal 077, the draft of 060 and the ticket are as they were.

**Words.** Bound, unbound, column, goal, caller, callee, fill, check and walk are defined in
[`docs/terms.md`](../terms.md). Three more words are used here.

- A call is *trusted* at a column when the load has decided that the callee runs no test and no fill
  for that column. The word is 077's. The built rule is in kernel-language §5.3, "A typed column is
  checked where its value enters the typed program".
- A *new* variable is one that is not in the rule head and in no earlier goal of the body (the
  draft's §3).
- A *boundary* is a place where a typed variable can get a value that nothing has proven: an untyped
  column of a goal, or a `<=>` with a value that has no proof. It is what the user calls "bounds
  between typed and untyped variables". This file does not say "bound" for it, because a variable
  is *bound* when it has a value.

## 1. The result in short

**Proposal 077.**

| part of 077 | under the new 060 |
|---|---|
| The problem; §1, the rule; §2, a provision is an anonymous sort; §3, dispatch; §5, one domain per sort, made at the call | stays. The rewrite does not touch how a domain is written, derived, found or dispatched |
| §4, "A typed column is a requirement" | the requirement stays. Its equation goes (section 6, change 7) |
| §6, "What goes" | stays |
| §7, "What stays" | one thing in it goes: "the type guard in front of the body" (section 6, change 8) |
| §8, the row of stage S3b | two of its three results are built and stay. The third is built and is taken back by decision 8 (section 6, change 9) |
| §9, the member `check`: how it is derived, a written domain's `check`, a goal at a type parameter is a requirement | stays |
| §9, the table "What each use becomes", the row of the guard | changes (the draft's change 3) |
| §9, "What it gives" | goes (the draft's change 5) |
| open question 8, what a call runs | replaced by the proof at load (the draft's change 4). Two things it decided are not in the draft: findings 2 and 3 |
| open question 9, every type gets a provision | what is built stays. Of the rest, by the answer to section 5 (way 2): a type needs a `check` that runs only where a value that nothing proves comes to a variable of that type |

**The ticket, WI-20261127-V69PS.**

| stage | state | under the new 060 |
|---|---|---|
| S1, measure | done | — |
| S2, rule members in a provision | built | stays |
| S3, a domain is found by its type; typed facts | built | stays |
| S3b, steps 1 and 2: `check` beside `fill`; the kernel's `domain` is no name a program writes | built | stay |
| S3b, steps 3 and 4: the trust rule made wider; the deep `check` in front of a body | built | replaced. The new rule is built by WI-20261221-KRBX3, its stages S3 and S4 |
| S3b, step 5: a column with no written type checks | built | taken back by decision 8; KRBX3 removes it |
| S3b, steps 6a, 6b, 6c.1: a function value's type; a sort with no constructors; a fact that holds a function value | built | stay |
| S3b, the rest of step 6c: `Set`, `Stream`, `Map` are checked through the value's provider | not built | not built in this ticket. By the answer to section 5 (way 2) it is needed only for a program that takes an untyped value into a variable of such a type |
| S3b, step 6d: an opaque sort, a constructor written as a type, a projection | not built | its two fixes of the typing at load stay. Its domains: as step 6c |
| S3b, step 6e: the columns with no written type | not built | goes (decision 8) |
| S3b, step 6f: the kernel's type test is removed | not built | it is KRBX3's stage S4 |
| S4: the per-sort table deleted; the primitive types' domains written in the standard library; hand-written domains as provisions | not built | stays. It does not wait on the rewrite. It is the next step of this ticket |
| S5, the text | not built | stays in part. The text on the test in front of a body goes to KRBX3's S5 |

What S4 is to delete is all still in the code (counted 2026-12-21 in `rustland/anthill-core/src`:
`sort_domains`, `SortDomainEntry`, `SortDomainKind`, `fill_relations`, `FINITE_PRIMITIVES`,
`__domain_sub`, `domain_evidence_of_type` each still have lines there). No primitive type has its
domain in the standard library's source yet.

## 2. What a typed column runs: today, and in the draft

**Today (built; 077's open question 8).** The load adds three goals to a clause for each typed
column. The program does not write them. Two stand in front of the body: a test of the outer type,
and the deep `check`. One stands after the body: the `fill`. The stored clause of `copyT` (section
3) shows them: listed with `anthill query --mode functor`, each of its two typed columns has the
three goals.

When a call opens the clause, it keeps some of the three, by what its argument is at that moment:

| the argument at the call | what runs for the column today |
|---|---|
| trusted | nothing |
| a value with no unbound part, not trusted | the `check`, then the body |
| an unbound variable, not trusted | the test of the outer type, the body, then the `fill` |
| a value with an unbound part, not trusted | the `check`, the body, then the `fill` |

A call is trusted when the *caller* has established the argument at the column's type. It has, for
example, where the argument is one of the caller's own typed columns, a part of one, or a value
that the caller writes. The whole list is in kernel-language §5.3. A call of a query is never
trusted. Nor is a call with "a variable the clause did not establish", nor any call in a clause
that holds a cut.

**A column with no written type, today.** The load finds a type for it in the rule's body (060.1
§8.21). For `copyU` (section 3) that type is a list whose element type the clause leaves open, and
its stored clauses have the same three goals for each column. At a type with no variable in it the
load adds the `check` alone, or nothing (kernel-language §5.3, "A typed column's tests").

**The draft of the new 060.**

| the argument at the call | what runs for the column in the draft |
|---|---|
| a value that the clause's typing proves | nothing (§3: "A call that passes a proven value runs no test in the callee") |
| a value that nothing proves | the clause is refused at load. The program writes `narrow` |
| a new variable | the column tests each value the variable gets, at the moment it gets it. If it has no value when the body ends, the fill lists (§1, §3) |

A column with no written type has no type, and nothing runs there (the draft's §2).

So the draft removes the second line of today's table for a clause body: a value is proven, or the
clause is refused. It keeps the third line, with the deep `check` in the place of the test of the
outer type.

## 3. Measured today

All of it is the build of 2026-12-21. "Steps" is the least `--max-steps` at which the query answers
with its search whole. It counts the goals the search runs, and the goals the load added are among
them.

### 3.1 Rules that build a list

`docs/measurements/077-review/copy2.anthill`, the whole file (`copy.anthill` has `copyT` again, the
same rule with no types, `copyU`, and `lenT`, which counts the elements and builds no list):

```anthill
namespace m
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{cons}

  -- copyT: the inner call first, then the list is built in the head's column
  rule copyT(?a: List[Int64], ?b: List[Int64]) :- ?a <=> [], ?b <=> []
  rule copyT(?a: List[Int64], ?b: List[Int64])
    :- ?a <=> cons(head: ?h, tail: ?t), copyT(?t, ?r), ?b <=> cons(head: ?h, tail: ?r)

  -- copyF: the same two goals in the other order
  rule copyF(?a: List[Int64], ?b: List[Int64]) :- ?a <=> [], ?b <=> []
  rule copyF(?a: List[Int64], ?b: List[Int64])
    :- ?a <=> cons(head: ?h, tail: ?t), ?b <=> cons(head: ?h, tail: ?r), copyF(?t, ?r)

  -- copyV: the inner result goes through a second typed rule, which builds the list
  rule consT(?h: Int64, ?r: List[Int64], ?b: List[Int64]) :- ?b <=> cons(head: ?h, tail: ?r)
  rule copyV(?a: List[Int64], ?b: List[Int64]) :- ?a <=> [], ?b <=> []
  rule copyV(?a: List[Int64], ?b: List[Int64])
    :- ?a <=> cons(head: ?h, tail: ?t), copyV(?t, ?r), consT(?h, ?r, ?b)
end
```

Each rule is asked with the list `[1, …, n]` and a variable: `copyT([1, 2, 3, 4], ?out)`. Each
answers the same list. `copyU` is asked with `?out: List[Int64]`: with a bare `?out` today's load
refuses the query ("the type of `copyU`'s column `_2` is left open at this goal").

| rule | n = 4 | 8 | 16 | 32 | 64 | the counts fit |
|---|---:|---:|---:|---:|---:|---|
| `lenT`, typed, builds no list | 133 | 245 | 469 | 917 | 1 813 | 28·n + 21 |
| `copyT`, typed | 134 | 246 | 470 | 918 | 1 814 | 28·n + 22 |
| `copyF`, typed, the other order | 134 | 246 | 470 | 918 | 1 814 | 28·n + 22 |
| `copyV`, typed, through a second typed rule | 278 | 758 | 2 390 | 8 342 | 30 998 | 7·n² + 36·n + 22 |
| `copyU`, no written type | 235 | 545 | 1 501 | 4 757 | 16 645 | 3.5·n² + 35.5·n + 37 |

What the counts say:

- `copyT` and `copyF` grow in a straight line, as `lenT` does: no list is walked inside the
  recursion. My reading: the inner call is trusted, because `?t` and `?r` are parts of the clause's
  own typed columns. The order of the two goals does not count today.
- `copyV` walks a list twice at each level. A walk of a list costs 7 steps an element, and
  7·n² is two walks of what is left of the list at each of the n levels. My reading of which two,
  from section 2's table, not traced: `?r` is new at `copyV(?t, ?r)`, so that call is not trusted
  and its `fill` walks the list it gives back; and `?r` is "a variable the clause did not
  establish" at `consT(?h, ?r, ?b)`, so that call's `check` walks it again. No untyped value is
  anywhere in this program.
- `copyU`, with no written type, walks a list once at each level. Its stored clauses have the same
  three goals as `copyT`'s, at a type the load found. Why its inner call is not trusted I did not
  trace.

### 3.2 A typed rule over an untyped rule

`docs/measurements/077-review/part.anthill`, the whole file:

```anthill
namespace m
  import anthill.prelude.{Int64, String, List}
  import anthill.prelude.List.{cons}
  import anthill.reflect.{SortDomain}

  rule src3(?r) :- ?r <=> [2, 3]            -- an untyped column
  rule src3(?r) :- ?r <=> "junk"

  operation len2(r: List[Int64]) -> Int64 = match r     -- it raises on any value but a list
    case nil -> 0
    case cons(h, t) -> 1

  rule ownT(?r: List[Int64]) :- src3(?r)

  -- ?r is a part of the head's typed column ?b, by the last goal
  rule viaPart(?b: List[Int64], ?n) :- ownT(?r), ?n <=> len2(?r), ?b <=> cons(head: 1, tail: ?r)

  -- control: the same two goals, and ?r is a part of no head column
  rule viaNoPart(?n) :- ownT(?r), ?n <=> len2(?r)

  -- control: a typed head column as in viaPart, and ?r is no part of it
  rule viaOtherColumn(?b: List[Int64], ?n) :- ownT(?r), ?n <=> len2(?r), ?b <=> [1]

  -- viaPart with the goal that makes ?r a part of ?b written first
  rule viaPartFirst(?b: List[Int64], ?n)
    :- ?b <=> cons(head: 1, tail: ?r), ownT(?r), ?n <=> len2(?r)

  -- ownT with the test written by hand at the place where the untyped value comes in:
  -- src3 gives its value to ?u, ?u is tested, and only then ?r gets it
  rule ownTested(?r: List[Int64]) :- src3(?u), SortDomain[List[Int64]].check(?u), ?r <=> ?u
  rule viaPartTested(?b: List[Int64], ?n)
    :- ownTested(?r), ?n <=> len2(?r), ?b <=> cons(head: 1, tail: ?r)
end
```

| query | answers today |
|---|---|
| `viaPart(?b, ?n)` | `?b = [1, 2, 3], ?n = 1`, and a warning: "`m.len2` could not be evaluated by the resolver: raised match_failed(occurrence: var_ref(name: r), scrutinee: "junk")". The search is marked incomplete |
| `viaPartFirst(?b, ?n)` | the same answer and the same warning |
| `viaNoPart(?n)` | `?n = 1`, no warning |
| `viaOtherColumn(?b, ?n)` | `?b = [1], ?n = 1`, no warning |
| `viaPartTested(?b, ?n)` | `?b = [1, 2, 3], ?n = 1`, no warning |
| `ownT(?r)`, `ownTested(?r)` | `?r = [2, 3]` each |

In `viaPart` and in `viaPartFirst` the operation `len2` is called with `"junk"`. Every position of
`?r` in them is typed `List[Int64]`.

### 3.3 A typed rule called in a clause that holds a cut

`docs/measurements/077-review/cut.anthill`, the whole file:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  rule pair(?l: List[Bool]) :- ?l <=> [?, ?]
  rule firstPair(?l: List[Bool]) :- pair(?l), !
  rule allPairs(?l: List[Bool]) :- pair(?l)
end
```

| query | answers today |
|---|---|
| `m.pair(?l)` | four lists: `[true, true]`, `[false, true]`, `[true, false]`, `[false, false]` |
| `allPairs(?l)` | the same four |
| `firstPair(?l)` | `[true, true]`, one answer |

### 3.4 A typed rule over a hundred untyped facts

`docs/measurements/077-review/seed.anthill` has `fact seed(1)` to `fact seed(100)`, `fact
seed("junk")`, and two rules:

```anthill
  rule seedInt(?n: Int64) :- seed(?n)
  rule seedTested(?n: Int64) :- seed(?u), SortDomain[Int64].check(?u), ?n <=> ?u
```

| query | answers | steps |
|---|---|---:|
| `seedInt(77)` | true | 11 |
| `seedTested(77)` | true | 615 |

`seedInt(77)` looks the one fact up. `seedTested(77)` goes over all 101 facts, tests each value, and
compares it with `77` afterwards.

## 4. What the reading found

### Finding 1. Today's rule lets a value of another type through (measured, 3.2)

In `viaPart`, `len2` is called with `"junk"`, in either order of the goals. That is measured. Why,
as I read the built rule and the two controls: the call `ownT(?r)` is trusted, because `?r` is a
part of `viaPart`'s own typed column `?b`. So `ownT` runs no test. But `ownT`'s own body takes the
value from `src3`, which has no types. `src3` gives `"junk"`, nothing tests it, and `len2` is
called with it. In the controls `?r` is a part of no typed column of the caller (`viaNoPart`,
`viaOtherColumn`). The call is then not trusted, `ownT` tests the value, and `len2` is never
called with `"junk"`.

So trust is decided from what the *caller* knows. Whether the *callee's* body can give the
variable an unproven value is not asked.

`ownTested` is the same rule with the test written by hand at the boundary: `src3` gives its value
to a variable of its own, the value is tested, and only then the typed variable gets it. With it
the same caller is safe, though the call is trusted as before (`viaPartTested`).

### Finding 2. The draft puts the test at the first goal that has a variable, not at the boundary (read)

The draft closes finding 1, in its own way. `?r` is new at `ownT(?r)`, so `ownT`'s column tests each
value that `?r` gets (the draft's §3 says so of `opInRule`: "that column tests each value before
the call gets it"). `"junk"` fails there.

What this way costs, read from the draft's rules and not run:

- **The order of two goals decides the cost.** In `copyT` the inner call is written first, so `?r`
  is new at it. The callee then tests the list it gives back, at each level: the steps grow with
  n², where today they are 28·n + 22. In `copyF`, `?r` is in an earlier goal and is a part of the
  head's column, so nothing runs: as today.
- **A clause that is typed throughout still walks.** In `copyV`, `?r` is new at `copyV(?t, ?r)`. The
  callee tests the list it gives back, at each level. The second walk of today, at `consT`, is
  gone: there `?r` is proven.
- **A column that lists pays twice.** Today a new variable gets the test of the outer type in front,
  and not the deep `check`. That was decided on 2026-12-11, on a measurement: with the `check`
  waiting there, each value the `fill` lists is walked again, and `cl(?l)`, which lists 40 lists,
  cost 931 steps and not 344 (`077-s3b-check-member.md`, S3b.4, back-out S). The draft has the deep
  `check` wait there again. The plan of step 6f knew this cost.
- **Every type on a rule head needs a `check` that runs.** A column tests each value its new
  variable gets. So a rule head at `Set[Int64]`, `Map[String, Int64]` or an opaque sort needs a
  `check` of that type when the program runs. Those are the rest of step 6c, and step 6d.

Why the draft needs the order of the goals: the test protects the goals that come later, so it has
to begin to wait before them.

The other way is to put the test where finding 1's `ownTested` puts it by hand: at the boundary.
Section 5 has the two ways side by side. It is the question of this review.

### Finding 3. A clause that holds a cut (measured, 3.3; then read)

077's open question 8, amended 2026-12-10: no call in a clause that holds a cut is trusted, because
"trust would move the callee's `fill` past the cut". `firstPair(?l)` answers one list today.

The draft's §3 says: "`colour` is passed one of `outer`'s own typed columns, and runs no fill." It
names no exception. Read so, `pair` in `firstPair` runs no fill. The cut then commits with both
elements of the list still unbound, `firstPair`'s own fill lists them afterwards, and `firstPair(?l)`
answers four lists.

Recommended: the amendment stays. In a clause that holds a cut, a callee keeps its fill. It needs
one sentence in the draft's §3, and one in the draft's change 4 to 077. The `check` that the
amendment also kept there is not needed: the value is proven.

*Done 2026-12-21, as a correction and with no question: the amendment is the user's decision of
2026-12-10, and the draft had left it out. Both sentences are in the draft (`060-rewrite.md`
§2.38).*

### Finding 4. The draft does not say how the fill learns that a value has no unbound part (read)

The draft's rule says: "If `?x` has no value when the body ends, the column's fill gives it each
value of `T`." Its table has the fill list an unbound *part* of a value too (`twoColours([red,
?c])`), and `pair` above needs that: its body gives `?l` a list of two unbound elements.

To find an unbound part, the fill looks through the value. So at a new variable the fill walks the
value that the body gave, in the draft as today. In `copyV` that is one walk at each level, in
both ways of section 5. Removing it is a question of its own: how the fill learns that a value has
no unbound part. It is not asked here.

### Finding 5. A rule with no written type pays today, and stops paying (measured, 3.1)

`copyU` writes no type. Today it costs 3.5·n² steps, more than the typed `copyT`: the load found a
type for its columns and added the three goals. Under decision 8 a column with no written type has
no type, and nothing runs there. This is the walk "the program does not show" (decision 1), in
numbers.

(Whether `copyU` itself still loads under the new rules is another matter. It builds a list from
values that have no proof, and a constructor's field is a typed position. KRBX3's stage S1 counts
such clauses.)

### Finding 6. Five passages of 077 that the draft's six changes do not cover

The draft lists six changes to 077 (after its §10). The reading found five more: 077's §4, its §7,
its §8, open question 9, and the cut of finding 3. They are in section 6.

### Finding 7. The ticket's description still calls the old rule binding

"DECIDED, AND BINDING ON THE STAGES. Question 8: a trusted call runs nothing; a call that is not
trusted runs the deep check in front of its body and the fill after it." That is built (steps 3
and 4), and the rewrite replaces it. The ticket's last note (2026-12-21) says "Step 6c.1 is built
and not committed": it is committed and pushed since. Section 7 has what I propose for the ticket.

### Noted, and not asked

- **What the deep walk guards, in the record's own words.** The ticket's S1, 2026-12-02: "a value
  whose parts disagree cannot be built by a program, so the check guards the host's entry alone".
  Step 4, 2026-12-11: "What the `check` catches and the guard does not is a value its type admits
  and a written domain leaves out". The rewrite has decided both cases since. A host's wrong value
  is a fault of the host, with a debug switch (decision 21). A written domain that leaves out a
  value is to become a constructor with a proof (decision 25, proposal 072). So it may be that the
  test at a boundary need not walk the whole value. That is a later question, and nothing here
  rests on it.

## 5. The question: where the test of a typed variable runs

**What this section is for.** Findings 1 and 2 are one question. A typed variable can get a wrong
value in one way only: from a boundary. The question is where the test runs that stops it.

**How the two ways differ, on the smallest program.** The whole file (`differ.anthill`):

```anthill
namespace m
  import anthill.prelude.{Int64, String, List}

  rule src3(?r) :- ?r <=> [2, 3]            -- an untyped rule: its column has no type
  rule src3(?r) :- ?r <=> "junk"

  rule ownT(?r: List[Int64]) :- src3(?r)        -- a typed rule: its value comes from the untyped src3
  rule two(?r: List[Int64]) :- ?r <=> [2, 3]    -- a typed rule: it makes its value itself
end
```

Measured today: `ownT(?r)` answers `?r = [2, 3]`, and `two(?r)` answers `?r = [2, 3]`. Each way
gives these two answers too. The ways differ in which values are tested on the way to them. This
is read from the rules: neither way is built.

| the query | where the value comes from | way 1 | way 2 |
|---|---|---|---|
| `ownT(?r)` | from the untyped rule `src3` | `"junk"` is tested, and fails. `[2, 3]` is tested, and holds | the same |
| `two(?r)` | from typed code: the body of `two` writes it | `[2, 3]` is tested | nothing is tested |

- *Way 1 asks of a variable: is it new at a typed column?* The query's `?r` is new at `two(?r)`.
  So `two`'s column tests every value that `?r` gets, whoever gives it. The draft says so of its
  own example of this kind, `rule fromBody(?x: Colour) :- ?x <=> red`: "the body gives `?x` the
  value `red`, and it is tested then" (§1).
- *Way 2 asks of a value: does it come from an untyped goal?* The body of `two` has no untyped
  goal. So nothing is tested. The load has already proven that `[2, 3]` is a `List[Int64]`.

| | way 1 | way 2 |
|---|---|---|
| which clause has the test | the rule that is called with the new variable | the clause that has the untyped goal |
| when the test begins | at the call, before there is a value: it waits on the variable | when the untyped goal has given a value |
| what is tested | every value that the variable gets | only a value from an untyped goal |
| a typed rule that calls a typed rule with a new variable | the value is tested | no test |

The test of `[2, 3]` in `two(?r)` is the walk that the user named at the start of this review:
"check is called during fill (when  argument is bound) and  do  deep walk for arguments". Today the
fill of `two`'s column walks `[2, 3]` after the body, where the call is not trusted. Way 1 keeps
that walk, at the moment the body gives the value. Way 2 has none.

The rest of this section is what follows from this one difference.

**The program of finding 1.** These are the rules of `part.anthill` that the question is about.
The whole file, with its controls and its answers, is in 3.2.

```anthill
rule src3(?r) :- ?r <=> [2, 3]            -- an untyped column
rule src3(?r) :- ?r <=> "junk"

operation len2(r: List[Int64]) -> Int64 = match r     -- it raises on any value but a list
  case nil -> 0
  case cons(h, t) -> 1

rule ownT(?r: List[Int64]) :- src3(?r)
rule viaPart(?b: List[Int64], ?n) :- ownT(?r), ?n <=> len2(?r), ?b <=> cons(head: 1, tail: ?r)
```

The boundary is in `ownT`: its typed variable `?r` stands at the untyped column of `src3`.

**Today (measured).** `viaPart(?b, ?n)` calls `len2` with `"junk"`. Step by step, as I read it:

1. `ownT(?r)` is called. The call is trusted, so `ownT` runs no test.
2. `src3` gives `?r` the value `"junk"`.
3. `len2(?r)` runs with `"junk"`, and raises.

**Way 1: the draft as it is.** The test runs at the first goal that has the variable. A variable
that is new at a typed column of a rule is tested by that column: each value it gets, at the moment
it gets it. A call that passes a proven value runs no test.

1. `?r` is new at `ownT(?r)`: no earlier goal has it. So the test of `ownT`'s column begins to wait
   for `?r`.
2. `src3` gives `?r` the value `"junk"`. The test runs at that moment, and fails.
3. `src3` gives `?r` the value `[2, 3]`. The test holds. `len2` is called with `[2, 3]`.

**Way 2: the test at the boundary.** A typed variable takes a value from an untyped place only
through a test. Where a goal has a typed variable at an untyped column, or in a value written
there, the goal runs with a variable of its own in that place. The value that the goal gives is
tested with the `check` of the type. If the test holds, the typed variable gets the value. A `<=>`
with a value that has no proof is the same. No other goal runs a test of a type.

1. `ownT(?r)` is called. Nothing is set to wait.
2. `src3` runs with a variable of its own, and gives it `"junk"`. The value is tested, and fails.
   `?r` never gets it.
3. `src3` gives `[2, 3]`. The test holds, and `?r` gets `[2, 3]`. `len2` is called with `[2, 3]`.

The load knows where the boundaries are from the text of a clause. They are the places that
decision 30 admits: the rule head types the variable, and a goal of the body has it at an untyped
column. `narrow` is one of them.

Way 2 is what `ownTested` writes by hand (3.2; measured: `viaPartTested` gives no warning). In way
2 the load does it for `ownT`, and the program writes `ownT` as it does today.

**The two ways on the other programs of section 3.**

| program | today, measured | way 1, read | way 2, read |
|---|---|---|---|
| `viaPart(?b, ?n)` | `len2` is called with `"junk"` | safe | safe |
| `viaPartFirst(?b, ?n)`: the goal `?b <=> cons(head: 1, tail: ?r)` is written first | `len2` is called with `"junk"` | safe: the test waits on `?b`, and so on its part `?r` | safe |
| `copyT([1, …, n], ?out)` | 28·n + 22 steps | grows with n²: the callee tests the list at each level | no test. As today |
| `copyF([1, …, n], ?out)` | 28·n + 22 steps | as today | no test. As today |
| `copyV([1, …, n], ?out)` | 7·n² + 36·n + 22 steps | two walks at each level, as many as today: the test, and the fill's walk (finding 4) | one walk at each level: the fill's walk (finding 4) |
| `rule cl(?l: List[Hue3]) :- true`, asked for 40 lists | 344 steps (measured 2026-12-11) | 931 steps, if it is as that day's back-out measured: each list that the fill gives is tested again | no test waits. About today's count |
| `seedInt(77)` over 101 facts | 11 steps | as today | 615 steps as `seedTested` writes it; 11 with the rule below |
| a rule head at `Set[Int64]` | waits for the rest of step 6c | the rest of step 6c is needed: the column tests each value its new variable gets | no `check` of `Set` is needed, unless a program narrows a value to `Set[Int64]` |

**Who fills, in way 2.** Today's rule of trust can stay as it is for the fill, without the order of
the goals: the test no longer rests on it. That is why `copyT` stays as today in way 2.

**What passes between rules, and what stays on a variable.** The user, 2026-12-21: "Now, typing of
rule is independend from each other. Is it correct, than if we choose Way2, with logical value will
travel a flag - is it valure typed and not and this flag will be passed between rules?"

No. In way 2 a value carries no flag, and no rule is told whether a value is typed. This is read
from the rules: way 2 is not built.

- *Each rule is typed alone, in way 2 as now.* The load reads the clause, and the rule heads of
  the rules that its goals call. It reads no body of another rule (decision 8).
- *Typed or not is decided at load.* It is said of a variable of a clause, from the text of the
  clause. Nothing asks it of a value when the program runs.
- *A rule never has to ask whether a value it is given is typed.* At a typed column the answer is
  always yes: the load refuses every clause that passes there a value with no proof (decisions 6,
  28 and 35). At an untyped column nothing is claimed.
- *So each rule answers for its own rule head.* `ownT`'s head says that `?r` is a `List[Int64]`.
  `ownT` keeps that with the test at its own boundary. `viaPart` reads `ownT`'s rule head, and
  runs no test.
- *A value does not remember that it was tested.* A value that goes from typed code into an
  untyped rule, and comes back to a typed variable, is tested again where it comes back. That is
  the price of having no flag. It is the same in way 1.

Two things do exist when the program runs. Both are there today.

| | 1. what a goal gives to the rule it calls, for each typed column | 2. a test that waits on a variable (`docs/terms.md`, "Wait") |
|---|---|---|
| today, built | the provider of the column's type (the spec's word is "dictionary"), alone or "with the caller's evidence that the argument conforms" (kernel-language §5.3). With the evidence the rule runs no test and no fill | the guard, where the goal gives no evidence and the argument has no value: "The guard waits" (kernel-language §5.3) |
| way 1, the draft | the same kind of mark: the value is proven, or the variable is new | the test of the column, on every new variable. It waits until the variable gets a value. The variable is passed to other rules with that test waiting on it |
| way 2 | the same kind of mark. It says one thing: who lists the values | none, where the untyped goal gives a value. One, where the untyped goal ends and has given none (below) |

Thing 1 is no flag on a value. It is a part of the goal, and the load sets it from the text of the
caller's clause. Two goals that pass one value may give two different marks.

Thing 2 is no flag either. It is a goal that runs when the variable gets a value. A rule that is
passed the variable does not know of it.

**Where the untyped goal has no value to give yet.** An untyped goal may end and leave its variable
with no value, or with a value that has a part with no value. Another goal gives the value later.
Then the test at the boundary has nothing to test when the untyped goal ends. So it waits for the
value. That is decision 29's sentence, kept at the boundary. What is written and measured about a
test that waits:

- kernel-language §5.3: "At an unbound argument it waits until the body binds the value." And:
  "`rule openHues(?l) :- ?l <=> cons(head: hr, tail: ?)` answers once: the tail stays open, and
  the `check` waits on it."
- `060-rewrite.md` §2.26, point 5, measured: `rule checkSrcLen(?x) :-
  SortDomain[List[Int64]].check(?l), src3(?l), ?x <=> len2(?l)` answers `1`. The check waits,
  `src3` gives the value, the check runs at once, and then `len2`.

One point of this case is not worked out: a goal that began to wait for the typed variable before
the boundary is reached. An example is a call of an operation that is written in front of the
untyped goal. In way 1 the test of the column always began to wait first, because it is set where
the variable is new, and waiting goals run in the order in which they began to wait
(`060-rewrite.md` §2.27, point 7). In way 2 the test begins to wait later. So way 2 needs one of
two rules there. Either the typed variable is joined with the goal's own variable only after the
test has run. Or a test of a type runs before any other goal that waits for the variable. The
second was weighed for another program and not chosen (`060-rewrite.md` §2.29, way 2). Neither is
built or measured.

*Closed by the rule as decided (`060-rewrite.md` §2.37, point 4): it is the first of the two. The
typed variable gets a value from an untyped place only after the test has held. So a goal that
waits for the typed variable is never given an untested value, and no rule about the order of
waiting goals is needed. Read, not built.*

**What way 2 costs.**

- *A value that the caller passes.* `seedTested(77)` goes over every fact and compares afterwards
  (3.4). A way out: where the typed variable has a value with no unbound variable in it, the goal
  runs with that value itself, and nothing is tested. Such a value cannot be changed by the goal.
  It needs one walk of the value when the goal is reached, at a boundary only. Read, not built.
- *An untyped goal that has no value to give yet*, or that gives a value with a part that has no
  value. The test waits there, as it does in way 1, and one point of it is not worked out
  (above).
- *The text.* Way 2 changes sentences of the draft that are approved (reading 1): item 1 of "The
  rule" and two sentences of §1 say "tested at the moment it gets it". They would say "a value
  from an untyped place is tested before the variable gets it". It changes how decision 29 is
  done. It does not change what decision 29 is for, in the user's words: "the goal of type
  analysis is prevent leakage".
- *It is not built, and one part of it is measured:* the order of running that `ownTested` writes.

A second way to build way 2, for comparison: the `check` waits in the clause that has the boundary,
and among the goals that wait for one variable a test of its type runs first. The goal then starts
from the caller's value, and `seedInt(77)` stays a lookup. It needs that one rule of order. And it
tests a value that the caller passes too, once, in the clause that has the boundary.

**What way 1 costs** is finding 2: the order of two goals decides the cost, a clause typed
throughout still walks, a column that lists pays twice, and every type on a rule head needs a
`check` that runs.

**This choice was on the table once.** Way 2 here is way 3 of `060-rewrite.md` §2.27: "the value
reaches the caller's variable only after the test". I recommended way 1 there, the user said
"yes", and that is decision 29. So this question asks to change how decision 29 is done. What
was known then: the leak that decision 29 closes, measured, and that way 1 "is what is built".
What is new since: finding 1 (today's build has the test in front of the body, and `len2` is
still called with `"junk"` where the call is trusted), and finding 2 (what way 1 costs where a
typed rule calls a typed rule).

**Recommended: way 2.** It is the model in the user's sentence: the test stands at the boundary
between typed and untyped, and typed code runs none. It closes finding 1 in every order of the
goals. It leaves 077's `check` three callers: a boundary, the load, and a goal that a program
writes.

**The question.** Shall the test of a typed variable run at the boundary only (way 2), or at the
first goal that has the variable, as the draft says now (way 1)?

**Decided 2026-12-21: way 2.** The user: "way 2.  but I think we decise this when moving check to
call-side.  Why this  question is again here?" And: "in proposal 60,  we move call of check to the
situation, when we pass untyped value to clause, that require typed arguments". It is decision 38
of `060-rewrite.md`. Its §2.37 says why the question was here again: it was decided as decision
7, and my wording of decision 29 had undone a part of it. The same section states the rule as
decided, with both directions at a boundary, and shows each sentence of the draft that changes.
In the rule as decided, a value that the typed variable has goes to the untyped goal as it is. So
the first cost above is gone: `seedInt(77)` stays a lookup.

## 6. Changes to proposal 077 beyond the draft's six

Each is shown as "077 now" (word for word), "New" and "Why". Nothing is applied. Changes 7 and 10
waited for the answer to section 5: their new text says where the test runs. It is answered: way
2. Their final text is shown with question 4 of section 8.

**Change 7. §4, the equation.**

- *077 now:* "`rule p(?x: T) :- body      ≡      rule p(?x) :- body, SortDomain[T = T].fill(?x)`" and
  "060 §2.3 already writes this equation; it now holds literally. The generated goal is the member
  call, and its dictionary comes from the ordinary requirement machinery:"
- *New:* the equation is removed. In its place, two sentences in words: what a typed column lists,
  and where a value is tested. Then: "The dictionary of the column's `SortDomain` comes from the
  ordinary requirement machinery:". The three bullets stay.
- *Why:* decision 29 removed the same line from the draft of 060. Its right-hand side is a rule
  with an untyped column, which the new rules refuse as a program. And the fill no longer tests.

**Change 8. §7, "What stays".**

- *077 now:* "generation by size (09E6M), the type guard in front of the body (its form: open
  question 8) and the fill after it, and every answer every row gives today"
- *New:* "generation by size (09E6M), the fill after the body, and every answer every row gives
  today", and after the paragraph: "*The type guard in front of the body goes (user, 2026-12-20;
  060, "The caller proves what it passes").*"
- *Why:* decision 7.

**Change 9. §8, the row of stage S3b, its third result.**

- *077 now:* "row 1's junk list refused by a `check`-only column"
- *New:* the same words, and after them: "*(built in step 5; taken back, user, 2026-12-20: a
  column with no written type has no type, and gets no check. 060, "A column with no written
  type".)*"
- *Why:* decisions 6 and 8. It is the same case as the draft's change 5.

**Change 10. Open question 9, its reason.**

- *077 now:* "Two decisions of the same day need a dictionary at every typed column: trusted always
  wraps one (060.1 §8.18 — "trusted with no dictionary is not representable"), and it is what names
  the type to a goal over a parametrized relation (060.1 §8.16)."
- *New:* by the answer to section 5 (way 2): a type needs a `check` only where a value that
  nothing proves comes to a variable of it, and a `fill` only where a variable of it is left to
  be listed. The final text is shown with question 4 of section 8.
- *Why:* decision 2 ("077 can't list *every type*").

**Change 11. Open question 8, the amendment on a cut.**

- *077 now:* "**AMENDED (user, 2026-12-10): not a clause holding a cut.** No call in such a clause
  is trusted, a call whose value the clause has established included. The callee runs its `check`
  in front and its `fill` after."
- *New:* the same, and after it: "*Under 060's rewrite the callee keeps its `fill` there, and runs
  no `check`: the value is proven.*" The draft's change 4 gets the same sentence, and the draft's
  §3 one more: "In a clause that holds a cut, the callee keeps its fill."
- *Why:* finding 3. Without it `firstPair(?l)` answers four lists, where it answers one today.

## 7. The ticket: two notes, and the next step

Both notes were written on the tickets 2026-12-22, after the user's "yes" to the question at the
end of this section. Their text is what is shown here. The check of the ticket store after it
says "layout ok". Stage S4 is not started.

**7.1 The note on WI-20261127-V69PS** (the ticket of proposal 077). Its text:

> 2026-12-21. Reviewed against the rewrite of proposal 060
> (docs/design/077-review-after-060.md).
>
> STAGE S3b IS CLOSED HERE WITH WHAT IS BUILT: steps 1, 2, 3, 4, 5, 6a, 6b and 6c.1. Step 6c.1 is
> committed and pushed.
>
> NOT BUILT IN THIS TICKET: the rest of step 6c (`Set`, `Stream`, `Map` checked through the value's
> provider) and the domains of step 6d. Under the rewrite a type needs a `check` that runs only
> where an untyped value comes to a variable of that type (060-rewrite.md, decision 38). They are
> built when a program needs one.
>
> STEP 6e GOES: a column with no written type has no type (decision 8). STEP 6f, the removal of the
> kernel's type test, is stage S4 of WI-20261221-KRBX3. Steps 3, 4 and 5 stay as built until that
> ticket replaces them.
>
> THE TWO FIXES OF STEP 6d THAT ARE TYPING AT LOAD STAY HERE: a column whose type is written with a
> type constructor (`Concat`, `Without`) is read as the type it reduces to, and a column at a type
> with a higher-kinded parameter keeps the constructor written there bare.
>
> The description's line that calls open question 8 "DECIDED, AND BINDING ON THE STAGES" is
> replaced by the rewrite of 060 (decisions 7 and 38).
>
> THE NEXT STEP IS S4: the per-sort table is deleted, and the primitive types' domains are written
> in the standard library. It does not wait on the rewrite: it changes where a domain comes from,
> and not when a test runs.

**7.2 The note on WI-20261221-KRBX3** (the ticket that builds the rewrite of 060). Its text:

> 2026-12-21. The description names decisions 1 to 27. Decided since
> (docs/design/060-rewrite.md §2.1):
>
> 28, a variable that a goal has at an untyped column has no proof, wherever that goal is written.
> 30, a variable that the rule head types is proven in the whole body. 31, `rule narrow[A](?x, ?y:
> A) :- ?y <=> ?x`. 32, a goal that no clause applies to is the search's matter. 33, a new variable
> is not passed to an operation. 34, what `<=>` joins with a variable that has no proof has no
> proof. 35, a written check proves nothing, and the program writes `narrow`. 36, no sign `?:`.
> 37, the draft's §3 points to the typing of kernel-language §5.3.
>
> 38, WHICH REPLACES THE WORDING OF 29: ONLY A VALUE THAT NOTHING PROVES IS TESTED, BEFORE THE
> TYPED VARIABLE GETS IT. NOTHING STANDS IN FRONT OF A BODY. So the description's line "runs
> `body`, then `SortDomain[T].fill(?x)` … and tests the value the body bound" no longer holds. The
> fill lists. The test is where an untyped value comes to a typed variable: an untyped column of a
> goal of the body, or `<=>` with a value that has no proof. `narrow` is such a place. Stage S4
> builds that.
>
> A FAULT OF TODAY'S BUILD THAT S4 REMOVES, and a test for it (the review of 077,
> docs/design/077-review-after-060.md, finding 1; docs/measurements/077-review/part.anthill). A
> typed rule called with a variable that is a part of the caller's own typed column is trusted
> and runs no test, also where its own body takes the value from an untyped rule. `viaPart(?b,
> ?n)` and `viaPartFirst(?b, ?n)` call the operation `len2` with "junk". After S4 neither does.
>
> Stage S4 also takes step 6f of WI-20261127-V69PS: the kernel's type test is removed.
>
> THE TEXT (stage S0): reading 1 of the draft is approved, with the sentences of decision 38.
> Readings 2 to 5 are open (060-rewrite.md §2.36).

**7.3 The next step of V69PS: stage S4.** It deletes the per-sort table and writes the primitive
types' domains in the standard library. It does not wait on the rewrite. One line of it does meet
the rewrite: what the `fill` of `Int64` says. Today it tests a value (077 §1: `rule fill(?x) :-
domain(?x, Int64)`). Under the rewrite it lists nothing, and no fill tests (decision 38). S4
writes today's form, and KRBX3 changes that line.

**The question of this section.** Shall the two notes be written on the two tickets as shown?

## 8. The questions, one at a time

1. Section 5: way 1 or way 2. *Decided 2026-12-21: way 2 (decision 38). The changed sentences are
   written into the draft, after the user's "yes" (`060-rewrite.md` §2.37).*
2. Then finding 3: the amendment on a cut stays. *No question: it is the user's decision of
   2026-12-10. Carried into the draft 2026-12-21 (`060-rewrite.md` §2.38).*
3. Then section 7: the two notes on the tickets, and S4 as the next step. *The notes are written,
   2026-12-22, after the user's "yes". S4 is not started.*
4. Then the changes of section 6 are shown again with their final text, with the draft's six.

Reading 2 of the approval of the 060 draft (its §3; `060-rewrite.md` §2.36) is still open. The
answer to question 1 changes sentences of that section, so reading 2 is asked again after it.
