# 060: A type in a rule head — draft of the new text

**Applied 2026-12-23.** The text below, from "The rule" to §10, is approved (the five readings of
[`060-rewrite.md`](060-rewrite.md) §2.36) and is now the text of
[`docs/proposals/060-clause-level-requirements-and-typed-heads.md`](../proposals/060-clause-level-requirements-and-typed-heads.md).
The thirteen changes listed after §10 are written into proposal 077. This file is kept as it was
approved, and is not kept up to date: the proposal is the text. Two things differ there: the
items of §10 have the numbers 1 to 10 (item 3a here is item 4), and the pointers into the record
have their whole path. Two passages of the proposal were changed afterwards, with the review of
proposal 060.1 ([`060.1-review-after-060.md`](060.1-review-after-060.md), section 5, point 5):
the paragraph of §6 that ended "two types are compared only for being the same", and one bullet
of §9. The text of 060 as it stood before is
[`060-before-the-rewrite.md`](060-before-the-rewrite.md).

**Status.** Draft, 2026-12-20. When approved, it replaces the text of
`docs/proposals/060-clause-level-requirements-and-typed-heads.md`. It states what is decided. Each
decision, with the user's words, is in [`060-rewrite.md`](060-rewrite.md) §2.1. What is not decided
is in §10. Built today: the listing of §1, and §7 with the keyword `require`. Not built: which
values §1 tests, §2 to §6, and §8.

**2026-12-22.** The first line of the rule and its items 1 and 2 are rewritten for decisions 39 to
43, and approved (`060-rewrite.md` §2.48, points 13 and 16). The example under the rule was added
the same day, as the user asked, and approved ("yes"). §1 is rewritten for the two items and
approved (point 17). Four sentences of §2 and §3 are rewritten for them and approved (point 18),
and so are the paragraph on `narrow`, with `narrowAndFill` in the examples (point 19), and the
paragraph on a cut (point 20, decision 45), and the paragraph on an operation (point 21). In §4,
the sentence on a new variable at clauses of different types is rewritten and approved (point 22,
decision 46), with its example `pAny` (point 24), and the paragraph on `narrow` in §3 says what the
goal does with a variable that has no value (point 23). §5 to §8 need no change, §9 has the
decisions since (point 25), and §10 has the points that are still open (points 26 and 28). A side
of `|` as a scope (decision 47) is in item 2 of the rule, in §1 and in §9 (point 27). The list of
changes to proposal 077 is gone through (point 29): its change 4 is rewritten, and changes 7 to 10,
12 and 13 are added. §7 has an example with a type parameter and a nested type (point 30). The translation is told in one
chapter, [`060-translation.md`](060-translation.md). None of it is built.

**Size.** This text has about 7 550 words (counted 2026-12-23), and it stays one file (the user,
2026-12-23: "I think we can have one file."). The size of a proposal is proportional to the
functionality that it supplies, and ~2 000 words is a soft limit (CLAUDE.md, as rewritten the same
day). `SortDomain` itself is proposal 077's. The changes to 077 that go with this text are listed
after §10.

**Words.** Bound, unbound, ground, column, goal, caller, callee, proven, fill, check, walk,
provider and refines are defined in [`docs/terms.md`](../terms.md).

**Relates to:** 052 (a rule's columns), 058 (providers), 060.1 (a rule's written requirement), 072
(a constructor's `requires`), 077 (`SortDomain`), 079 (the keyword `requires`).

## The rule

> A rule head may write a type on a column: `rule p(?x: T) :- body`. When the program is loaded,
> the translation can add three kinds of goal, described below, to the program's clauses:
> `narrow`, which tests a value (item 1), and `fill` and `fillEach`, which give values (item 2).
> It adds no other goal, and to a clause that needs none of the three it adds nothing. When a
> query is answered, the added goals run.
>
> 1. **The type tests.** Where a goal of `body` gives `?x` a value that nothing proves, the
>    translation adds a test after that goal: the goal `narrow` (§3). When a query is answered,
>    the test runs the check of `T` on the value, and `?x` gets the value only if the check holds.
>    Such a value comes from an untyped column, or from `<=>` with a value that has no proof (§3).
>    The translation adds no test for a proven value.
> 2. **The type lists.** For each variable `?b` that a clause writes in its body and not in its
>    rule head, and that has a type `B`, the translation adds the goal `SortDomain[B].fill(?b)` at
>    the end of that body. For a query, it adds the goal at the end of the query. If the body
>    writes `?b` only inside a `|`, each side that writes `?b` is a body of its own for it: the
>    goal stands at the end of that side (§1). When a query is answered and `?b` has no value, the
>    goal gives `?b` each value of `B`, one answer per value.
>    If `?b` has a value, the goal does nothing. The translation adds no `fill` goal for a
>    variable of a rule head: the clause of `p` gets none for `?x`. The one exception is a clause
>    that holds a cut (§3). If `?x` has no value when the body of `p` ends, its values come from
>    the `fill` goal of the clause or the query where that variable is in no rule head. With each
>    test of item 1, the translation adds one more goal at the end of `body`: the goal `fillEach`
>    (§3). The test gives `fillEach` the parts of the tested value that have no value. When a
>    query is answered, `fillEach` gives each of them the values of its type, in the same way.
> 3. **The type selects.** The clause speaks only of the values of `T`. A goal whose argument is of
>    another type gets no answer from it. Which clauses apply to a goal is decided when the program
>    is loaded. Where it cannot be decided then, the goal is refused.
> 4. **A value is proven before it is passed.** A value reaches a typed column only with a proof of
>    its type. If nothing proves it, the load refuses the clause, and says to narrow the value (§3).
> 5. **A type is its check.** "`v` is a `T`" means that `T`'s check holds of `v` (proposal 077). The
>    load runs that check on each value the program writes.
> 6. **Nothing is hidden.** While the program runs, a value is walked only where the program writes
>    it: a type on a head column, or a written check. A column with no written type has no type,
>    and nothing runs there.
> 7. **Types are decided at load.** While the program runs, no type is found: no value is looked at
>    for its type, and no type is passed from one goal to the next.

**An example of items 1 and 2.** Written:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  rule colour(?c: Colour) :- true
  rule isRed(?c: Colour) :- ?c <=> red
  rule hasRed() :- colour(?c), isRed(?c)

  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule ownOpen(?l: List[Bool]) :- srcOpen(?l)
end
```

Translated, by hand. This is what the load makes of the five rules. It is not a program to write.
A head stands here without the types of its columns: they are kept in the head term (§6).

```anthill
  rule colour(?c) :- true
  rule isRed(?c) :- ?c <=> red
  rule hasRed() :- colour(?c), isRed(?c), SortDomain[Colour].fill(?c)

  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule ownOpen(?l) :- srcOpen(?v), narrow[List[Bool]](?v, ?l, ?open), fillEach(?open)
```

| goal that the translation adds | item | why |
|---|---|---|
| nothing in `colour` and `isRed` | 1, 2 | their `?c` is in the rule head, and the load has proven `red` |
| `SortDomain[Colour].fill(?c)` at the end of `hasRed` | 2 | `?c` stands at `colour`'s typed column, and `hasRed` writes `?c` only in its body |
| `narrow[List[Bool]](?v, ?l, ?open)` in `ownOpen` | 1 | `srcOpen` has no typed column, so nothing proves the value that it gives `?l` |
| `fillEach(?open)` at the end of `ownOpen` | 2 | it goes with the `narrow` goal. Here the second element of the value has no value |

| query | translated | answers |
|---|---|---|
| `colour(?c)` | `colour(?c), SortDomain[Colour].fill(?c)` | `red`, `green`, `blue` |
| `hasRed()` | `hasRed()` | `true`: `isRed` gives `?c` the value `red`, and the `fill` goal does nothing |
| `ownOpen(?l)` | `ownOpen(?l), SortDomain[List[Bool]].fill(?l)` | `[true, true]`, `[true, false]`: `fillEach` gives the second element its two values |

## 1. A typed column

**What this section is for.** The rule says where the translation adds a goal. This section says
what each added goal does when a query is answered, and why a `fill` goal stands at the end.

`check` and `fill` are the two rules of a type's `SortDomain` (proposal 077). `narrow` and
`fillEach` are rules of the library (§3).

| goal | what it does when a query is answered |
|---|---|
| `SortDomain[B].fill(?b)`, and `?b` has a value | nothing. It does not go into the value |
| `SortDomain[B].fill(?b)`, and `?b` has no value | it gives `?b` the first value of `B`. Each time one more answer is read, it gives `?b` the next value. After the last value it gives no more answers |
| `narrow[T](?v, ?x, ?open)` | it tests the value of `?v` with the check of `T`. If the test does not hold, the goal gives no answer. If it holds, `?x` gets the value, and `?open` gets the parts of the value that have no value, each with the `SortDomain` of its type |
| `fillEach(?open)` | for each part in `?open`, what a `fill` goal does for a variable |

Item 2 holds for a variable inside a value too. Over `rule twoColours(?l: List[Colour]) :- true`,
the query `twoColours([red, ?c])` writes `?c`, and the typing gives `?c` the type `Colour`. The
query is translated to `twoColours([red, ?c]), SortDomain[Colour].fill(?c)`. Its answers have `?c`
as `red`, then `green`, then `blue`.

**Why a `fill` goal stands at the end.** The goals of the body run first. If one of them gives the
variable a value, the `fill` goal does nothing. If the `fill` goal stood in front, it would give
each value of the type in turn, and the body would test each. For a recursive type, such as a
list, the values have no end, and neither has the search after the last answer.

**A side of `|`.** Over `rule anyList(?l: List[Bool]) :- true` and `rule isOne(?l: List[Bool]) :-
?l <=> [true]`, the body of `rule orTrue() :- (anyList(?m) & isOne(?m) | true)` is translated to
`(anyList(?m) & isOne(?m) & SortDomain[List[Bool]].fill(?m) | true)`. Only the left side writes
`?m`, so the goal stands at its end. `orTrue()` answers `true`, and the search ends. With the goal
at the end of the whole body, the right side would leave `?m` with no value, and the goal would
give it lists without end.

**The order of the values.** A `fill` goal gives the values by size, smallest first. So a reader
can take a part of an infinite domain. Over `rule anyList(?l: List[Bool]) :- true`, the query
`anyList(?l)` gives `[]`, then `[true]`, then `[false]`, and so on for as long as answers are
read. A type with too many values to give, such as `Int64`, has a `fill` that gives none. It
leaves the variable with no value. A value that the variable gets later is proven, or is tested
before the variable gets it, as any value is.

**A second spelling.** In the head of the rule that a clause defines, `name: Type` means `?name:
Type`. The body then writes the name bare, as an operation's body does (kernel-language §5.3, "The
parameter form"; built):

```anthill
rule adult(name: String, age: Int64) :- person(name: name, age: age), gte(age, 18)
```

A bare name with no type is not a variable. The load refuses it as an unresolved name.

## 2. A column with no written type

```anthill
fact palette(red)
fact palette(green)
rule anyColour(?x) :- palette(?x)
```

`anyColour`'s column has no written type, so it has no type. The translation adds no goal for it:
no test, and no `fill` goal. A value that comes out of `anyColour` has no proof of a type (§3).

A *typed position* is a typed column of a goal, a typed field of an entity, or a parameter or the
declared result of an operation. A rule that passes its own column to a typed position writes the
column's type:

```anthill
rule viaColour(?x) :- colour(?x)                        -- refused at load
rule viaColourT(?x: Colour) :- colour(?x)               -- loads

rule len(?l, ?n) :- List.length(?l, ?n)                 -- refused at load
rule lenT(l: List, n: Int64) :- List.length(l, n)       -- loads
```

`List` with no type argument is a list of any element type. `lenT([1, 2], ?n)` answers `2`.

## 3. The caller proves what it passes

In a clause body, the load proves each value passed at a typed position. The proof is the typing
of the clause. The load does this typing as it does today (kernel-language §5.3): one typing over
the whole clause, from every position that declares a type. A value is *proven* at a type if that
typing gives it the type.

This proposal changes what the typing reads of a rule that a goal calls. It reads the types that
the heads of the rule's clauses write, and nothing else. A column with no written type declares
none (§2). Where the clauses write different types at a column, the goal takes the clauses that
apply to it (§4).

The rest of this section is what this proposal adds to the typing. A value the program writes is
checked too, when the load runs (§8).

**A variable at an untyped column has no proof.** If a goal of the body has a variable at an
untyped column, that goal may give the variable any value. So the variable has no proof, wherever
that goal is written: before the typed position or after it. It has none even where another goal
has it at a typed column. Its value is passed at a typed position through `narrow`, which gives it
to a second, typed variable.

The same holds for a column of the clause's own head with no type (§2): the caller may pass any
value there. It holds too for what `<=>` joins with such a variable: another variable, a part of
it, or a value built of it. The one exception is a typed variable of the rule head.

**A typed variable of the rule head has its type at every goal of the body.** The load asks for
no other proof of it, wherever the goal is written. A goal of the body may have
such a variable at an untyped column, and `<=>` may join it with a value that has no proof. A value
that the variable has goes there as it is. A value that comes from there is tested before the
variable gets it: the translation adds the `narrow` goal after that goal (item 1 of the rule). If
that value, or a part of it, is not there yet, it is tested when it is there, and the variable
gets it then. If no goal of the body gives the part a value, `fillEach` gives it the values of its
type at the end of the body (item 2). So no goal is given a value of another type.

A *new* variable is one that is not in the rule head and in no earlier goal of the body. Nothing
can have given it a value. At a typed column of a rule it needs no proof, if no goal has it at an
untyped column: the column gives it its type, and the translation adds its `fill` goal at the end
of the body (item 2). Over `rule hasColour() :- colour(?c)`, the body is translated to
`colour(?c), SortDomain[Colour].fill(?c)`.

**A new variable is not an argument of an operation.** This holds for every operation. An
operation computes its result from the values of its arguments, and a new variable has no value. A
typed column of a rule is different: it takes a new variable, and gives it its type. So the load
refuses a call of an operation with a new variable, and says to write first a goal that has the
variable at a typed column of a rule.

If a typed variable has no value when a call of an operation is reached, the call waits. The call
runs when the variable gets a value. A goal that runs later gives it, in the same body or in the
body of a caller, or the variable's `fill` goal does (item 2 of the rule). Over `rule colour(?c:
Colour) :- true` and `operation code(c: Colour) -> Int64`, the body of `rule codes(?n) :-
colour(?c), ?n <=> code(?c)` is translated to `colour(?c), ?n <=> code(?c),
SortDomain[Colour].fill(?c)`. The call `code(?c)` waits for `?c`. The `fill` goal gives `?c` the
value `red`, and the call runs with `red`. Each time one more answer is read, the call runs with
the next colour.

**`narrow` gives a value a type.** The standard library has two rules for it:

```anthill
narrow[A](?x, ?y: A, ?open)
rule narrowAndFill[A](?x, ?y: A) :- narrow[A](?x, ?y, ?open), fillEach(?open)
```

`narrow` has three columns. Its first column has no type, so it takes any value. Its second column
is typed. The goal tests the value of `?x` with the check of `A`. If the value is not an `A`, the
goal has no answer. If it is, `?y` gets the value. `?open` gets the list of the parts of the value
that have no value, each with the `SortDomain` of its type. If `?x` has no value, the goal tests
nothing, and `?open` is empty. `?y` and `?x` are then one variable, and a value that it gets later
is tested when it is there. `?y` gets the values of `A` from its own `fill` goal, as any typed
variable does (item 2 of the rule).

After the goal, `?y` is proven an `A`: it stands at a typed column. `?x` has no type, as before.
So no variable changes its type inside a body.

`narrow` has no clause written in Anthill. It is given with the library for every type, as `check`
and `fill` are (proposal 077).

The program says where the parts with no value get their values: where it writes
`fillEach(?open)`. `narrowAndFill` is the two goals together, for a program that does not care
where: the parts get their values when that goal ends. Over `rule srcOpen(?r) :- ?r <=> [true, ?]`:

```anthill
rule useA(?l: List[Bool]) :- srcOpen(?r), narrowAndFill[List[Bool]](?r, ?l), ?l <=> [?, false]
rule useB(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?open), ?l <=> [?, false], fillEach(?open)
rule useC(?l: List[Bool]) :- srcOpen(?r), narrow[List[Bool]](?r, ?l, ?)
```

| goal | the second element of the list | answers |
|---|---|---|
| `useA(?l)` | gets `true`, then `false`, when `narrowAndFill` ends. The next goal keeps `false` | `[true, false]` |
| `useB(?l)` | gets `false` from `?l <=> [?, false]`. `fillEach` then does nothing for it | `[true, false]` |
| `useC(?l)` | stays with no value | `[true, ?]` |

A written check, `SortDomain[A].check(?x)`, is a goal that tests a value. It proves nothing to the
load: after it, `?x` has no type, as before.

A value with no proof is not passed at a typed position. The load refuses the clause, and says to
narrow the value.

```anthill
rule isInts(?l: List[Int64]) :- true

rule src(?l) :- ?l <=> [1, 2]                -- an untyped column
rule src(?l) :- ?l <=> "junk"

rule viaSrc() :- src(?l), isInts(?l)                                                     -- refused at load
rule viaSrcLate() :- isInts(?l), src(?l)                                                 -- refused at load
rule viaAliasLate() :- isInts(?m), ?m <=> ?l, src(?l)                                    -- refused at load
rule viaSrcChecked() :- src(?l), SortDomain[List[Int64]].check(?l), isInts(?l)           -- refused at load
rule viaSrcNarrowed() :- src(?l), narrowAndFill[List[Int64]](?l, ?ints), isInts(?ints)   -- loads
```

`src`'s column has no type, and `src` gives a list and a string. Nothing proves that the value it
gives is a list of integers. `viaSrcLate` writes the two goals the other way round. `?l` still
gets its value from `src`, so it is refused too. `viaAliasLate` gives the value a second name,
`?m`, with `<=>`. `?m` is the value of `?l`, so it is refused too. `viaSrcChecked` writes a check.
The check tests the value, and `?l` has no type after it, so that clause is refused too.

`viaSrcNarrowed` passes the value through `narrowAndFill`, and its `narrow` goal tests it: every
element of the list is looked at, and `"junk"` fails. So `?ints` is proven, and `isInts` is passed
it. `viaSrcNarrowed()` is true.

A typed variable of the rule head has its type at every goal of the body:

```anthill
rule own(?l: List[Int64]) :- src(?l), isInts(?l)        -- loads
rule ownLate(?l: List[Int64]) :- isInts(?l), src(?l)    -- loads
```

`src` has `?l` at an untyped column, and gives a list and a string. `?l` is a typed variable of
the rule head, so each value that `src` gives is tested before `?l` gets it. `"junk"` fails that
test, and `isInts` is never passed it. `own(?l)` and `ownLate(?l)` each answer `[1, 2]`.

A new variable is not an argument of an operation:

```anthill
operation inc5(n: Int64) -> Int64 = match n
  case 5 -> 6

rule src2(?n) :- ?n <=> 5                           -- an untyped column
rule src2(?n) :- ?n <=> "junk"
rule ownI(?n: Int64) :- src2(?n)
rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)

rule opFirst(?x) :- ?x <=> inc5(?n), ownI(?n)       -- refused at load
rule opLast(?x) :- ownI(?n), ?x <=> inc5(?n)        -- loads
rule opInRule(?x) :- useInt(?n, ?x), ownI(?n)       -- loads
```

In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call has `?n` at a typed
column of a rule. In `opLast`, `ownI` gives `?n` at a typed column before the call. In
`opInRule`, the call is inside the typed rule `useInt`, and `?n` is new at a typed column of a
rule. In both, `ownI` tests each value that `src2` gives before `?n` gets it, so `inc5` is called
with `5` alone. `opLast(?x)` and `opInRule(?x)` each answer `6`.

A host operation's result is proven at its declared type, as any operation's is. A host function
that returns another value is a fault of the host. A debug switch, off by default, tests each host
result, and stops the run at a wrong one.

A call runs no test and no `fill` goal in the rule that it calls, for the columns of that rule's
head. The caller has proven each value that it passes, and a new variable has no value. Over `rule
outer(?x: Colour) :- colour(?x)`, the query `outer(?x)` answers the three colours. Neither `outer`
nor `colour` has a `fill` goal: `?x` is in both rule heads. The query writes `?x` in no rule head,
so the `fill` goal stands at the end of the query, and it gives the three colours once.

**A cut.** A cut keeps the first answer of the goals written before it. So the values of a typed
variable that those goals have are given before the cut. In front of each cut, the translation
adds a `fill` goal for each typed variable that a goal written before the cut has, also for a
typed variable of the rule head. Over `rule anyBool(?b: Bool) :- true` and `rule firstBool(?b:
Bool) :- anyBool(?b), !`, the body of `firstBool` is translated to `anyBool(?b),
SortDomain[Bool].fill(?b), !`, and the query `firstBool(?b)` answers `true`.

A query's values are typed at load, as a clause's are.

## 4. Clauses of one rule at different types

**What this section is for.** A rule may have several clauses, and one column may have a different
type in each of them. A clause with a typed column speaks only of the values of that type: `rule
p(?x: String, …)` says nothing about `5`. So a goal must get its answers only from the clauses
whose column has the type of its argument.

Before, a test in front of each clause's body made that choice, when the program ran. That test is
gone (§3). So the choice is made when the program is loaded. This section says how it is made, and
what happens when it cannot be made then.

**The rule.** When the program is loaded, the type of a goal's argument is compared with the type
of the column, for each clause of the rule that the goal calls. There are three cases:

1. *The clause applies.* Every value of the argument's type is a value of the column's type. When
   the goal runs, it is matched with this clause. Example: an `Int64` at a column typed `Int64`.
2. *The clause does not apply.* No value of the argument's type is a value of the column's type.
   The clause gives this goal no answer. It is as with a head that does not match a goal: over
   §2's facts, `fact palette(red)` gives no answer to the goal `palette(green)`. The goal is not
   false by that: another clause may answer it, as `fact palette(green)` does. Example: an `Int64`
   at a column typed `String`.
3. *It is not known at load.* Then the choice cannot be made. The load refuses the rule that has
   the goal, and the program must say more.

A goal gets its answers from the clauses that apply. A new variable (§3) has no type before the
goal, so it excludes no clause. It gets its type from the column. If the clauses that apply write
different types at that column, the variable has no one type, and the load refuses the rule or the
query that has the goal. The program then writes a clause for each type, and in each it passes the
variable through `narrowAndFill` in front of the goal.

If the rule that a goal calls has a type parameter, the goal fixes it (kernel-language §5.3: "Each
citation fixes the parameter"). The column's type is then compared as the goal fixed it: over
`rule isList[E](?l: List[E]) :- true`, the goal `isList([1, 2])` fixes `E` as `Int64`, and the
column's type is `List[Int64]`. An argument whose type is a type parameter of the clause that has
the goal is case 3 at a column of another type (the third example).

**Cases 1 and 2: an example.**

```anthill
rule p(?x: Int64, ?y: String) :- ?y <=> "Int"         -- clause 1
rule p(?x: String, ?y: String) :- ?y <=> "String"     -- clause 2

rule q(?y: String) :- p(5, ?y)
```

For the goal `p(5, ?y)` in `q`:

| clause | the column's type | the goal's argument | decided at load |
|---|---|---|---|
| 1 | `Int64` | `5`, an `Int64` | case 1: clause 1 applies |
| 2 | `String` | `5`, an `Int64` | case 2: an `Int64` is never a `String`, so clause 2 does not apply |

So `q(?y)` answers `"Int"`. Clause 1 gives the answer. Clause 2 gives none, and its body does not
run.

| goal | answers | the clauses that apply |
|---|---|---|
| `p(5, ?y)` | `"Int"` | clause 1 |
| `p("a", ?y)` | `"String"` | clause 2 |
| `p(?x, ?y)`, where `?x` is new | refused at load | both, and they write `Int64` and `String` at the column of `?x` |

The last row is the rule `pBoth`. The program writes `pAny` in its place:

```anthill
rule pBoth(?y: String) :- p(?x, ?y)                                      -- refused at load

rule pAny(?v, ?y: String) :- narrowAndFill[Int64](?v, ?n), p(?n, ?y)     -- loads
rule pAny(?v, ?y: String) :- narrowAndFill[String](?v, ?s), p(?s, ?y)    -- loads
```

In `pBoth`, `?x` is new, and the two clauses of `p` write `Int64` and `String` at its column. In
the first clause of `pAny`, `?n` is an `Int64` before the goal `p(?n, ?y)`, so clause 1 of `p`
applies there. In the second clause, `?s` is a `String`, and clause 2 applies. `pAny(?v, ?y)`
answers `"Int"` and `"String"`, and `pAny(5, ?y)` answers `"Int"`.

**Case 3, first example: the argument has no type.**

```anthill
fact seed(5)
fact seed("a")
rule which(?v, ?y: String) :- seed(?v), p(?v, ?y)        -- refused at load
```

`?v` comes from `seed`, and `seed`'s column has no type. So nothing is known of `?v` at load: it
may be an `Int64`, a `String`, or anything else. No clause of `p` can be chosen, and `which` is
refused. The program says more: it writes a clause for each type, and narrows the value in each
(§3).

```anthill
rule whichC(?v, ?y: String) :- seed(?v), narrowAndFill[Int64](?v, ?n), p(?n, ?y)
rule whichC(?v, ?y: String) :- seed(?v), narrowAndFill[String](?v, ?s), p(?s, ?y)
```

In the first clause, `?n` is an `Int64`. So for `p(?n, ?y)` there, clause 1 of `p` applies. In the
second clause, `?s` is a `String`, and clause 2 applies. `whichC(?v, ?y)` answers `(5, "Int")` and
`("a", "String")`.

**Case 3, second example: the argument's type is wider than the column's.**

```anthill
sort Figure
end
enum Square requires Figure
  entity square(s: Int64)
end
enum Disc requires Figure
  entity disc(r: Int64)
end

rule kind(?f: Figure, ?k) :- ?k <=> "figure"     -- clause 1
rule kind(?q: Square, ?k) :- ?k <=> "square"     -- clause 2
```

`Square` refines `Figure`: every `Square` is a `Figure`. Every `Disc` is a `Figure` too. No `Disc`
is a `Square`.

| goal | the argument's type | clause 1, at `Figure` | clause 2, at `Square` | answers |
|---|---|---|---|---|
| `kind(square(s: 2), ?k)` | `Square` | applies: every `Square` is a `Figure` | applies: the same type | `"figure"`, `"square"` |
| `kind(disc(r: 1), ?k)` | `Disc` | applies: every `Disc` is a `Figure` | does not apply: no `Disc` is a `Square` | `"figure"` |
| `kind(?f, ?k)`, where `?f` is a `Figure` | `Figure` | applies: the same type | case 3: some `Figure`s are `Square`s, and some are not | refused at load |

The third row is this rule:

```anthill
rule viaFig(?f: Figure, ?k) :- kind(?f, ?k)      -- refused at load
```

The program says more by writing the choice itself, as a pattern in a body:

```anthill
rule kindP(?f: Figure, ?k) :- ?k <=> "figure"
rule kindP(?f: Figure, ?k) :- ?f <=> square(s: ?), ?k <=> "square"

rule viaP(?f: Figure, ?k) :- kindP(?f, ?k)       -- loads
```

Both clauses of `kindP` are at `Figure`, so both apply to the goal `kindP(?f, ?k)`. The second
clause asks in its body whether `?f` is built by `square`. `viaP(square(s: 2), ?k)` answers `"figure"`
and `"square"`, and `viaP(disc(r: 1), ?k)` answers `"figure"`. A pattern is the ordinary match of
two terms. It is not a test of a type.

"Every `Square` is a `Figure`" holds because `Figure` writes no domain of its own (§8). If `Figure`
wrote one by hand, it would not be known that every `Square` is in it. A `Square` passed at
`Figure` would then be case 3. The clause narrows it: `narrowAndFill[Figure](?q, ?f)`.

**Case 3, third example: the argument's type is a type parameter of its own clause.**

```anthill
rule viaT[T](?x: T, ?y: String) :- p(?x, ?y)          -- refused at load
```

`?x` is a `T`, and `T` is a type parameter of `viaT`. Inside `viaT` the load does not know `T`:
each citation of `viaT` fixes it later (kernel-language §5.3). So it is not known at load whether
clause 1 of `p` applies, and the same holds for clause 2. `viaT` is refused. The program says more
as `pAny` does: a clause for each type, with `narrowAndFill` in front of the goal.

## 5. Facts

A fact is a clause with no body, and it has the same mechanism as a rule. A fact with no declared
type is untyped, as an untyped rule's columns are. So a value that a goal takes from it has no
proof (§3).

```anthill
fact seed(5)
fact seed("a")
rule isInt(?x: Int64) :- true

rule ints(?v) :- seed(?v), isInt(?v)                           -- refused at load
rule intsC(?v) :- seed(?v), narrowAndFill[Int64](?v, ?n), isInt(?n)   -- loads
rule seedInt(?v: Int64) :- seed(?v)                            -- loads
```

Nothing proves that the value from `seed` is an `Int64`, so `ints` is refused. `intsC` narrows the
value: `?n` is an `Int64`. `seedInt` writes the type on its own column, and each value that `seed`
gives is tested before `?v` gets it. `intsC(?v)` and `seedInt(?v)` each answer `5`.

A fact of an entity has the types that its entity's fields declare. Over `entity person(name:
String, age: Int64)` and `fact person(name: "ann", age: 30)`, the goal `person(name: ?n, age: ?a)`
gives `?a` at `Int64`.

## 6. The rule head as a term

The head of a clause is one kernel term with three parts:
`anthill.kernel.TypedHead(relation, argument types, arguments)`.

| the program | its head |
|---|---|
| `rule p(?x: Int64, ?y: String) :- …` | `TypedHead(p, types(Int64, String), args(?x, ?y))` |
| `rule u(?x, ?y: String) :- …` | `TypedHead(u, types(?, String), args(?x, ?y))` |
| `rule r(?a, ?b) :- …` | `TypedHead(r, types(?, ?), args(?a, ?b))` |
| `fact seed(5)` | `TypedHead(seed, types(?), args(5))` |
| `fact person(name: "ann", age: 30)` | `TypedHead(person, types(String, Int64), args(name: "ann", age: 30))` |

A goal is the same term. Its argument types hold what the load knows of each argument, and `?`
where the load knows nothing.

| the goal | its term |
|---|---|
| `p(5, ?y)`, where `?y` is new (§3) | `TypedHead(p, types(Int64, ?), args(5, ?y))` |
| `p(?n, ?y)` in `rule viaN(?n: Int64, ?y: String) :- p(?n, ?y)` | `TypedHead(p, types(Int64, String), args(?n, ?y))` |
| `seed(?v)` in §4's `whichC` | `TypedHead(seed, types(?), args(?v))` |

A goal reaches a clause if the two terms match. `Int64` matches `Int64`, and does not match
`String`. A `?` on either side matches anything. So the choice of §4, the untyped column of §2 and
the fact of §5 are one rule. Nothing about a type is kept beside the term.

The load writes a goal at the column type of each clause it has chosen: a `Square` passed to a
column at `Figure` is written at `Figure`. So when the program runs, two types are compared only
for being the same.

A goal's argument types are written at load. A `?` in a goal stands at a typed column only where
the argument is a new variable: any other argument with no type is refused there at load (§3). The
spellings `types(…)` and `args(…)` stand in for names not chosen yet.

## 7. A requirement at a rule's type parameter

A rule declares a requirement as a goal after `:-`, as proposal 079 writes it:

```anthill
rule cmp[A](?a: A, ?b: A, ?c: Int64) :- requires WeakOrd[A], WeakOrd.compare(?a, ?b, ?c)
```

Each citation passes a provider of `WeakOrd` at the type it fixes for `A`. The load finds the
provider, or refuses the citation. A requirement at a type no citation fixes is refused at load. No
provider is chosen when the program runs (058 §3.10). The keyword may be left out. The spellings
`require[X]`, `?d = require[X]` and `requires(X)` are not goals.

A typed column at a type parameter is such a requirement too: each citation passes the
`SortDomain` of the type it fixes (077 §4).

**Which goal reads that `SortDomain`.** A goal that the translation adds names a type:
`SortDomain[E].fill(?x)`, `narrow[List[E]](?v, ?l, ?open)`. Where that type has a type parameter
of the rule, the load does not know the type: each citation fixes it. So the added goal reads the
`SortDomain` that the citation passed. The `SortDomain` of a type that is built from other types
is put together at the goal that names the type: `List`'s with the element's, `Two`'s with those
of its two fields. If a part is a type parameter of the clause that has the goal, the part is the
`SortDomain` that this clause was passed.

Written:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Two[A, B]
    entity two(a: A, b: B)
  end

  rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x]
  rule dupTwos[F](?l: List[Two[F, Bool]]) :- dup[Two[F, Bool]](?l)
  rule colourDups(?l: List[Two[Colour, Bool]]) :- dupTwos[Colour](?l)
end
```

Translated, by hand. This is what the load makes of the three rules. It is not a program to write.
A bracket at a rule head says that the clause is passed the `SortDomain` of that type parameter. A
bracket at a goal says which `SortDomain` the goal passes.

```anthill
  rule dup[E](?l) :- ?l <=> [?x, ?x], SortDomain[E].fill(?x)
  rule dupTwos[F](?l) :- dup[Two[F, Bool]](?l)
  rule colourDups(?l) :- dupTwos[Colour](?l)
```

| goal that the translation adds | item | why |
|---|---|---|
| `SortDomain[E].fill(?x)` at the end of `dup` | 2 | `?x` is an `E`: `<=>` joins it with an element of `?l`, a `List[E]`. `dup` writes `?x` only in its body |
| nothing in `dupTwos` and `colourDups` | 1, 2 | their `?l` is in the rule head |

| goal in the translated text | `SortDomain` | where it comes from |
|---|---|---|
| `dupTwos[Colour](?l)`, in `colourDups` | it passes `Colour`'s | the load finds it |
| `dup[Two[F, Bool]](?l)`, in `dupTwos` | it passes `Two[F, Bool]`'s | put together from `Two`'s, the one that `dupTwos` was passed for `F`, and `Bool`'s |
| `SortDomain[E].fill(?x)`, in `dup` | it reads `E`'s | the one that `dup` was passed for `E`: the goal in `dupTwos` passed it |

The query `colourDups(?l)` answers six lists, one for each pair of a colour and a boolean. The
first is `[two(a: red, b: true), two(a: red, b: true)]`. A `narrow` goal reads its `SortDomain`
in the same way.

## 8. A value the program writes

`fill` and `check` are the two rules of a type's `SortDomain` (proposal 077). "`v` is a `T`" means
that `SortDomain[T].check(v)` holds.

For a sort with constructors the load derives the domain. Its check asks for a constructor of the
sort and for the types of the parts, and for nothing more. A sort may write its domain instead
(077 §1). It then says which of the values that its constructors build are values of the sort:

```anthill
sort Pair
  entity pair(a: Colour, b: Colour)
  provides SortDomain[Pair] where
    rule fill(pair(a: ?a, b: ?b))
      :- SortDomain[Colour].fill(?a), SortDomain[Colour].fill(?b), ?a != ?b
  end
end

rule isPair(?p: Pair) :- true
```

The constructor builds nine pairs. `isPair(?p)` answers six: the pairs of two different colours.

**The load runs the check on each value the program writes at a typed position.**

| the program writes | the check, run by the load | what the load does |
|---|---|---|
| `isPair(pair(a: red, b: green))` | holds | the value is proven; nothing runs later |
| `isPair(pair(a: red, b: red))` | fails | a load error |
| `isPair(pair(a: red, b: ?c))`, with `?c` a `Colour` | waits on `?c` | no proof: the clause narrows the value (§3) |

```anthill
rule withRed(?c: Colour) :- narrowAndFill[Pair](pair(a: red, b: ?c), ?p), isPair(?p)
```

`withRed(?c)` answers `green` and `blue`. At a derived domain the check never waits once the parts
are proven, so a construction of proven parts is always proven there.

**An operation body has no goals, so it cannot narrow.** So a value that the load cannot prove
there is a load error:

```anthill
operation mk(c: Colour) -> Pair = pair(a: red, b: c)       -- refused at load
```

Whether the result is a `Pair` depends on `c`. A typed rule builds such a value: `rule mkPair(?c:
Colour, ?p: Pair) :- ?p <=> pair(a: red, b: ?c)`. The load cannot prove the value, so it is tested
before `?p` gets it.

A written domain should come to mean a constructor with a proof: `entity pair(a: Colour, b: Colour)
requires a != b` (proposal 072, not built). An operation then proves the condition where it builds
the value.

## 9. What was weighed

- **The test: in the callee, or at the caller.** Before, a clause tested each value it was given,
  with tests nobody wrote. Decided: the caller proves (§3). A value a rule cannot take is then a
  load error, and not a missing answer. The cost: more is written. The order of a typed goal and
  an untyped goal does not decide whether a clause loads (§3).
- **What gives a value with no type a type: a written check, or a typed column.** Weighed: a check
  proves its variable in the goals written after it. Decided: a typed column, and nothing else;
  `narrow` is the rule that has one (§3). A variable then has one type in the whole clause, and
  the load follows no order of goals for a check.
- **A list, in this proposal, of what proves a value.** Weighed: §3 lists each way a value gets
  its type. Decided: no list. How a clause is typed is written once, in kernel-language §5.3, and
  §3 points to it.
- **A short sign for `narrow`.** Weighed: `?x ?: A`, the value of `?x` tested as an `A`. Decided:
  no sign. `narrow` is written by its name. `?: A` already reads as a variable with a type and no
  name, so `?:` is not one sign.
- **When a value that nothing proves is tested: after the body, or before the typed variable gets
  it.** Decided: before (the rule, item 1). After the body, a goal that waits for the variable
  would be given the value before the test.
- **Which values a typed column tests: every value that its variable gets, or only a value that
  nothing proves.** Decided: only that (the rule, item 1). A test of every value walks again what
  typed code has built, and it stands in front of the body of the rule that is called.
- **A typed column of the clause that a goal of its body has at an untyped column: refused, or
  proven.** Decided: proven (§3). A value from that goal is tested before the variable gets it, so
  a refusal would protect nothing.
- **Where a typed variable gets its values: in the rule that is called, or at the end of the body
  or the query that writes the variable.** Decided: at the end (the rule, item 2). A goal of the
  body may then give the value first. A rule that is called gives no values that its caller would
  drop, and for a list type those values have no end.
- **A variable that only one side of `|` writes: its `fill` goal at the end of the body, or at the
  end of that side.** Decided: at the end of the side (the rule, item 2; §1). The side that does
  not write the variable would get values that it says nothing of.
- **A `fill` goal and a variable that has a value: the goal goes through the value, or does
  nothing.** Decided: nothing. A value that a typed variable has is proven, or was tested before
  the variable got it (the rule, item 1).
- **The parts with no value, in a value that comes from an untyped rule: a hidden list, or an
  argument that the program writes.** Decided: an argument, the third column of `narrow`, and
  `fillEach` is a rule of the library (§3). The program then says where the parts get their
  values, and `narrow` is passed to a rule as any rule is.
- **A cut: no goal added, or a `fill` goal in front of it.** Decided: a `fill` goal in front (§3).
  A cut is there to keep the first answer. Without that goal, the first answer would have a
  variable with no value.
- **A new variable at clauses of different types: each clause gives the values of its own type,
  the translation writes the body once for each type, or the load refuses.** Decided: refused
  (§4). The program writes a clause for each type, with `narrowAndFill` in front of the goal. So
  every variable has one type, known at load.
- **An operation called with a new variable: refused at load, or a rule about the order in which
  waiting goals run.** Decided: refused (§3). An operation computes its result from the values of
  its arguments, so its parameter takes no new variable. The goal that gives the variable its type
  is written before the call, and a typed rule around the call does what the refused clause
  wanted.
- **An untyped rule: hidden type parameters, or no knowledge of its columns.** Decided: the second
  (§2).
- **Clauses at different types: chosen by a test in front of each body, by a name per type, or by
  the goal's type.** Decided: by the goal's type (§4). A goal whose type is not fully known cannot
  spell a name per type.
- **A value whose type only the run could tell.** Weighed: the fact that held it passes its type
  on, or its constructor is read. Decided: neither. The call is a load error (§4).
- **A goal that knows only a wider sort, and a clause at a sort that refines it.** Weighed: the
  clause is left out with no message, or it tests the value when the program runs. Decided: a load
  error (§4). One value then gets the same answers at every goal.
- **An argument whose type is a type parameter of its own clause, at a column of another type: the
  choice made for each citation of the clause, or refused.** Decided: refused (§4). The typing of
  a clause then does not depend on the rules that cite it.
- **A fact with no declared type: typed by its value, or untyped.** Decided: untyped (§5).
- **A sort's constructors and its written domain: which decides.** Weighed: the constructors, with
  no written domain at such a sort. Decided: the written domain, and the load reads it too (§8).
  So a sort can say that only some of the values its constructors build belong to it.
- **An operation body that builds a value of a sort with a written domain.** Weighed: the
  operation writes a test, or the construction tests itself when the operation runs. Decided: a
  load error for now (§8). The lasting answer is the proof at the construction, proposal 072.
- **Where a head's types are kept: beside the head, on each variable, in a pair per argument, or in
  one term.** Decided: one kernel term (§6).

**Unchanged.** A provider is never a head argument. A rule body chooses no provider. A sort's and
an operation's `requires` stay as they are. A typed pattern on a `@[simp]` head stays as it is.

## 10. Not decided

1. **A refined type over another sort.** `OddInt` is the odd `Int64`s, with no constructors of its
   own. This proposal has no rule that makes an `OddInt` an `Int64`: the two are unrelated types.
   A later proposal (`060-rewrite.md` §2.20).
2. **A written domain and a constructor's `requires`.** A written domain should come to mean a
   constructor with a proof (proposal 072, not built). Until then a sort with constructors writes
   its domain by hand, as `Pair` does in §8. How the two become one is settled when 072 is built
   (`060-rewrite.md` §2.22).
3. **How many programs these rules refuse.** Not counted. The count needs the rules built behind a
   switch.
3a. **A goal that no clause applies to.** `p(true, ?y)`, over §4's `p`: `true` is a `Bool`, and no
   clause of `p` applies to it. The goal has no answer, and this proposal adds no refusal at load
   for it. Whether the load refuses such a goal is not decided here.
4. **An explicit bridge from untyped code to a typed rule.** A later proposal. One goal stands for
   the clauses that the program writes by hand in §4, one for each type at which the rule has a
   clause: `untype(p)(?v, ?y)`, or `bridge(p, ?v, ?y)`, in place of the two clauses of `pAny`
   (`060-rewrite.md` §2.14).
5. **Where `narrow` is declared.** The namespace of the standard library that declares `narrow`,
   `narrowAndFill` and `fillEach` is not chosen (`060-rewrite.md` §2.34, point 3).
6. **A variable that no answer holds.** Over `rule anyList(?l: List[Bool]) :- true`, the body of
   `rule hasList() :- anyList(?m)` is translated to `anyList(?m), SortDomain[List[Bool]].fill(?m)`.
   One list is enough to say that `hasList()` holds, and the `fill` goal gives every list, so
   `hasList()` answers `true` once for each, without end. Not decided. The direction: where no goal
   has the variable together with a variable of the rule head, its `fill` goal gives values until
   one passes the goals that wait, and then no more. The goal is not left out: it is what makes a
   waiting test run (`060-rewrite.md` §2.48, point 28).
7. **A rule that an operation reads.** Over `rule colour(?c: Colour) :- true`, `colour.takeN(2)`
   reads two answers of the rule. Item 2 of the rule says where a clause and a query get a `fill`
   goal. It does not say where such a reading gets one. Not decided (`060-rewrite.md` §2.48,
   point 17).
8. **A column at which one clause writes a type and another writes none.** Over `rule u(?x:
   Colour) :- true` and `rule u(?x) :- palette(?x)`, a new variable in the goal `u(?x)` gets a
   type from the first clause and none from the second. Not decided: whether the load refuses the
   goal, as it does where two clauses write different types (§4).
9. **The type of the third column of `narrow`.** The column holds the list of the parts with no
   value, each with its `SortDomain`. The type has no name yet. A program writes a variable there,
   and item 2 of the rule gives a typed variable of a body a `fill` goal, so the `fill` of that
   type gives no values (`060-rewrite.md` §2.48, point 19).

---

# Changes to proposal 077 that go with this text

`SortDomain` is proposal 077's (the user, 2026-12-20: "about SortDomain - we have 077 proposal").
So what this rewrite decides about `SortDomain` is written into 077, and not into a new part of
060. Thirteen passages of `docs/proposals/077-rule-members-and-domain-provisions.md` change.
Changes 7 to 11 have the numbers of the review of 077 (`077-review-after-060.md` §6), and its
change 11, the amendment on a cut, is in change 4. Each is shown as "077 now" (word for word),
"New", and "Why". The list was gone through after decisions 38 to 47 (`060-rewrite.md` §2.48,
point 29), and it is approved as a whole, with change 14 (the user, 2026-12-23; `060-rewrite.md`
§2.36, reading 5). Applied to proposal 077 on 2026-12-23.

**Change 1. §9, "The rule": a first bullet after the code.**

- *077 now:* no such sentence.
- *New:* "**A type is its check** (user, 2026-12-20). "`v` is a `T`" means that
  `SortDomain[T].check(v)` holds. It means the same when the program is loaded and when it
  runs. Where a program writes a value at a typed position, the load runs the check on it. If the
  check holds, the value is proven. If it fails, the load refuses the program. If it waits on a
  variable, the value has no proof there, and the program narrows it (060, "The caller proves what
  it passes")."
- *Why:* decision 23. Before, "is a `T`" had two meanings at a sort that writes its domain: the
  constructors' for the load, and the domain's for a typed column.

**Change 2. §9, the bullet "A written domain's `check` is derived from its `fill`".**

- *077 now:* "`rule all(?x: Colour) :- true` answers `red` and `green`, and `all(blue)` answers
  nothing."
- *New:* "`rule all(?x: Colour) :- true` answers `red` and `green`, and a goal `all(blue)` is
  refused at load: the load runs the check on `blue`, and it fails."
- *Why:* decision 23. "Answers nothing" was the test in front of the body, which is removed.

**Change 3. §9, the table "What each use becomes": the row of the guard.**

- *077 now:* "| the guard `__domain_guard` in front of a body | the deep `check` at a call that is
  not trusted, nothing at a trusted one (open question 8, decided); the guard stays at an unbound
  argument (amended 2026-12-11); the guard and `domain` itself are removed after S3b's step 6e, and
  the `check` is the one type test (amended 2026-12-14) |"
- *New:* "| the guard `__domain_guard` in front of a body | nothing in the callee: the caller
  proves each value it passes, and a value that nothing proves is refused at load, where the
  program narrows it (060, "The caller proves what it passes"; user, 2026-12-20 and 2026-12-21).
  The `check` runs where a typed variable takes a value that nothing proves, before the variable
  gets it: at an untyped column of a goal of the body, or at `<=>` with a value that has no proof
  (060, "The rule", item 1; user, 2026-12-21). Until that is built, open question 8's design is
  what runs |"
- *Why:* decisions 1 and 7: a walk of a value is written in the program, and the test moves to the
  caller. Decision 38: only a value that nothing proves is tested, before the typed variable gets
  it.

**Change 4. Open question 8, after its decision.**

- *077 now:* "**DECIDED (user, 2026-11-27): a trusted call runs nothing; a call that is not trusted
  runs the deep `check` in front of its body and the `fill` after it.**"
- *New:* the same sentence, and after it: "**SUPERSEDED IN PART (user, 2026-12-20; 060, "The caller
  proves what it passes").** No check is run on a value in front of a body. A call that passes a
  value which nothing proves is refused at load, and the program narrows the value,
  `narrowAndFill[X](?x, ?y)`. A call that passes a proven value runs nothing, as a trusted
  call does. A call that passes a new variable runs no `check` and no `fill` in the rule that it
  calls. The translation adds the `fill` goal at the end of the body, or the query, that writes
  the variable (060, "The rule", item 2; user, 2026-12-22). A `fill` goal does nothing for a
  variable that has a value, and it does not go into a value. The `check` runs where a typed
  variable takes a value that nothing proves, before the variable gets it (user, 2026-12-21). The
  amendment of 2026-12-10 stays in this form: in front of each cut, the translation adds a `fill`
  goal for each typed variable that a goal written before the cut has (060, "A cut"; user,
  2026-12-22). No `check` runs there: the value is proven. What follows describes what is built,
  until the new rule is."
- *Why:* decisions 7 and 38, and for the `fill` decisions 39, 40 and 45.

**Change 5. §9, "What it gives".**

- *077 now:* "**What it gives.** YFD7F's S4 becomes buildable: an inferred concrete column gets
  `check` and no `fill`, so a value from a query is checked where it enters (row 1's junk list
  refused) and nothing generates — the 33 rows the fill moved stay as they are."
- *New:* the same paragraph, and after it: "*SUPERSEDED (user, 2026-12-20; 060, "A column with no
  written type"): a column with no written type has no type, and gets no check. A rule that passes
  such a column to a typed position is refused at load.*"
- *Why:* decisions 6 and 8.

**Change 6. §1, the bullet "A sort that defines its own domain writes its provision".**

- *077 now:* "A written provision REPLACES the derivation for its carrier; a second provision of
  `SortDomain` at one carrier is refused at load (§5.1)."
- *New:* the same sentence, and after it: "A written domain may say which of the values that its
  constructors build belong to the sort: over `entity pair(a: Colour, b: Colour)`, a `fill` whose
  body ends in `?a != ?b` gives the pairs of two different colours. This should come to mean a
  constructor with a proof, `entity pair(a: Colour, b: Colour) requires a != b` (proposal 072, not
  built; user, 2026-12-20). Until 072 is built a sort writes such a domain by hand, and an
  operation body that builds a value of the sort from a part the load cannot decide is refused at
  load (060, "A value the program writes")."
- *Why:* decision 25.

**Change 7. §4, "A typed column is a requirement": the equation.**

- *077 now:* "`rule p(?x: T) :- body      ≡      rule p(?x) :- body, SortDomain[T = T].fill(?x)`", and
  after it: "060 §2.3 already writes this equation; it now holds literally. The generated goal is
  the member call, and its dictionary comes from the ordinary requirement machinery:"
- *New:* the equation and its first sentence go. In their place: "**SUPERSEDED (060, "The rule";
  user, 2026-12-22): a typed column gives its own clause no `fill` goal.** When a program is
  loaded, the translation adds the goal `SortDomain[T = B].fill(?b)` at the end of the body, or
  the query, that writes a typed variable `?b` which the rule head does not write. Where a typed
  variable of the rule head gets a value that nothing proves, it adds the goals `narrow` and
  `fillEach` (060 §3). Each added goal reads a `SortDomain`, and its dictionary comes from the
  ordinary requirement machinery:". The three bullets and the closing paragraph of §4 stay.
- *Why:* decision 40. The right-hand side of the equation is a clause with a `fill` goal for the
  variable of its own rule head.

**Change 8. §7, "What stays".**

- *077 now:* "The derived cases and their order (YR3N7, WI-743's two rules), generation by size
  (09E6M), the type guard in front of the body (its form: open question 8) and the fill after it,
  and every answer every row gives today — except, if 060.1 §9 is approved, the rows it moves on
  purpose (its *What it costs*: a citation that leaves a type for a value to decide is refused at
  load)."
- *New:* the same paragraph, and after it: "*SUPERSEDED IN PART (060's rewrite; user, 2026-12-20
  and 2026-12-22): the type guard in front of the body goes, and so does the fill after it. The
  caller proves each value that it passes, and a `fill` goal stands at the end of the body or the
  query that writes the variable (060, "The rule"). The derived cases, their order and generation
  by size stay. Which answers change is not counted yet (060 §10, item 3).*"
- *Why:* decisions 7 and 40. "Every answer every row gives today" cannot be said of the rewrite
  before the answers are counted.

**Change 9. §8, the row of stage S3b: the third of its results.**

- *077 now:* "row 1's junk list refused by a `check`-only column"
- *New:* the same words, and after them: "*(built in step 5; taken back, user, 2026-12-20: a
  column with no written type has no type, and gets no check. 060, "A column with no written
  type".)*"
- *Why:* decisions 6 and 8. It is the same case as change 5, at another passage of 077.

**Change 10. Open question 9: the reason of its decision.**

- *077 now:* "Two decisions of the same day need a dictionary at every typed column: trusted
  always wraps one (060.1 §8.18 — "trusted with no dictionary is not representable"), and it is
  what names the type to a goal over a parametrized relation (060.1 §8.16)."
- *New:* the same sentence, and after it: "*SUPERSEDED IN PART (060's rewrite; user, 2026-12-20
  to 2026-12-22): the decision stands, and its first reason goes. No call is trusted or not
  trusted: the caller proves each value that it passes, and the rule that is called runs nothing
  for its columns (060 §3). What needs a provision at every type is this: the goals that the
  translation adds read a `SortDomain`. They are a `fill` goal, for a typed variable that no rule
  head writes, and `narrow`, for a value that nothing proves (060, "The rule"). With a provision
  at every type, such a goal has one whatever the type is, and nothing asks, while the program
  runs, whether a type has a domain (user, 2026-12-19).*"
- *Why:* decision 7. Every call runs nothing in the rule that it calls, so no call is marked as
  trusted. The second reason is proposal 060.1's, and the note says nothing of it.

**Change 11.** The review's change 11, open question 8's amendment on a cut, is in change 4.

**Change 12. §1, the bullet "The cases stay one clause per constructor".**

- *077 now:* "**The cases stay one clause per constructor, the constructor in the head** (YR3N7): a
  bound value selects its one clause, an unbound one matches every head in clause order."
- *New:* the same bullet, and after it: "*SUPERSEDED IN PART (060's rewrite; user, 2026-12-22): a
  `fill` goal runs these clauses only for a variable that has no value. For a variable that has a
  value the goal does nothing, and it does not go into the value. So `fill` tests no value that a
  variable has: `check` is the one test (§9). Some types have a `fill` that gives no value: an
  infinite primitive such as `Int64`, a function type, a spec, an abstract sort. Such a `fill`
  leaves the variable with no value, and it leaves no test waiting. A value that the variable
  gets later is proven, or is tested before the variable gets it (060 §1). This note holds where
  §9 and open questions 9 and 10 say that `fill` checks a bound value, that it is the outer-type
  test, or that it waits.*"
- *Why:* decision 39. In 077 a `fill` goal goes into a value that is there, clause by clause. How
  a provision's clauses say "nothing for a variable that has a value" is the build ticket's
  (`060-rewrite.md` §2.48, point 29, piece 3).

**Change 13. §9, "The rule": a new bullet, after "`check` WAITS where `fill` GENERATES".**

- *077 now:* no such sentence.
- *New:* "**`narrow` runs this `check`** (060 §3; user, 2026-12-22). A value that nothing proves
  is tested by the goal `narrow[T](?v, ?x, ?open)`, which runs the `check` of `T` on the value of
  `?v`. `?x` gets the value only if the check holds. Where the check waits on a part that has no
  value, `narrow` also puts that part into the list `?open`, with the `SortDomain` whose `check`
  waits on it. `fillEach(?open)` runs the `fill` of that `SortDomain` on each such part. `narrow`
  has no clause written in Anthill: it is given for every type, as `check` and `fill` are."
- *Why:* decisions 41 to 43. 060 §3 says that `narrow` is given "as `check` and `fill` are
  (proposal 077)", so 077 says what `narrow` adds to `check`.

**Change 14. §9, "A goal at a rigid is a requirement": the first of its two consequences.**

- *077 now:* "*WITHDRAWN in part (user, 2026-11-27; 060.1 §8.18): trusted always WRAPS the
  dictionary, as YFD7F delivered it, so `has[X](v)` runs no check but does need `requires
  SortDomain[T = X]` — the dictionary is also what names `X` to a goal over a parametrized
  relation (060.1 §8.16). "Needs no check" stands; "keeps loading without the requirement" does
  not.*"
- *New:* the same note, and after it: "*SUPERSEDED IN PART (060's rewrite; user, 2026-12-20 to
  2026-12-22): no column is trusted or not trusted. The caller proves each value that it passes,
  and the rule that is called runs nothing for its columns; a value that nothing proves is
  refused at load (060 §3). "Needs no check" stands, and so does "does need `requires
  SortDomain[T = X]`": each citation passes the `SortDomain` of the type that it fixes (060
  §7).*"
- *Why:* decision 7. It is the same case as change 10, at another passage of 077: the bullet says
  that a column "is TRUSTED", by a slot that the rewrite has no use for. What the bullet concludes
  stands.

---

*Not part of the proposal text.* What became of the text of 060 as it stood before the rewrite
("the present 060" below; kept whole in [`060-before-the-rewrite.md`](060-before-the-rewrite.md)):

| the present 060 | in this draft |
|---|---|
| "The rule" and its table | "The rule", rewritten |
| §1, `require[X]` | §7, as 079 writes it; the old spellings are load errors today |
| §2, the typed head and its table by mode | §1 and §3 |
| §2.1, the form with no `?` | §1, "A second spelling"; how it was built is left out |
| §2.2, the generator; a sort that defines its own domain | §1; the written domain is 077's, and §8 points to it |
| §2.3, `SortDomain` through the requirement channel | 077; §7 has one sentence. Left out: how a domain is derived, the dictionary examples, the rounds. They are implementation. The whole text is kept in `060-before-the-rewrite.md`, so nothing is lost |
| §3, the anchor; §4, determinism | §7, one sentence each |
| §5, non-goals | "Unchanged" |
