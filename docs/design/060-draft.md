# 060: A type in a rule head — draft of the new text

**Status.** Draft, 2026-12-20. When approved, it replaces the text of
`docs/proposals/060-clause-level-requirements-and-typed-heads.md`. It states what is decided. Each
decision, with the user's words, is in [`060-rewrite.md`](060-rewrite.md) §2.1. What is not decided
is in §10. Built today: §1, and §7 with the keyword `require`. Not built: §2 to §6, and §8.

**Size.** A proposal is at most about 2 000 words. This text has about 4 900 (counted 2026-12-21).
When it is applied it becomes three files, each with its own lines of §9 and §10:

| file | sections of this draft | words, about |
|---|---|---|
| 060 | the rule, §1, §2, §7, §8: what a type in a rule head is | 1 650 |
| 060.2 | §3: the caller proves what it passes | 1 580 |
| 060.3 | §4 to §6: which clause a goal takes, facts, the rule head as a term | 1 910 |

The split changes no sentence of a section. It changes the section numbers, and the pointers from
one section to another. `SortDomain` itself is proposal 077's. The changes to 077 that go with
this text are listed after §10.

**Words.** Bound, unbound, ground, column, goal, caller, callee, fill, check, walk, provider and
refines are defined in [`docs/terms.md`](../terms.md).

**Relates to:** 052 (a rule's columns), 058 (providers), 060.1 (a rule's written requirement), 072
(a constructor's `requires`), 077 (`SortDomain`), 079 (the keyword `requires`).

## The rule

> A rule head may write a type on a column: `rule p(?x: T) :- body`.
>
> 1. **The type tests and lists.** A value that `?x` gets is tested at the moment it gets it. If
>    `?x` has no value when the body ends, the column's fill gives it each value of `T`, one
>    answer per value.
> 2. **The type selects.** The clause speaks only of the values of `T`. A goal whose argument is of
>    another type gets no answer from it. Which clauses apply to a goal is decided when the program
>    is loaded. Where it cannot be decided then, the goal is refused.
> 3. **A value is proven before it is passed.** A value reaches a typed column only with a proof of
>    its type. If nothing proves it, the load refuses the clause, and says to narrow the value (§3).
> 4. **A type is its check.** "`v` is a `T`" means that `T`'s check holds of `v` (proposal 077). The
>    load runs that check on each value the program writes.
> 5. **Nothing is hidden.** While the program runs, a value is walked only where the program writes
>    it: a type on a head column, or a written check. A column with no written type has no type,
>    and nothing runs there.
> 6. **Types are decided at load.** While the program runs, no type is found: no value is looked at
>    for its type, and no type is passed from one goal to the next.

## 1. A typed column

```anthill
sort Colour
  entity red
  entity green
  entity blue
end

rule colour(?x: Colour) :- true
rule fromBody(?x: Colour) :- ?x <=> red
rule twoColours(?l: List[Colour]) :- true
```

A typed column `?x: T` does two things when a goal of the rule runs. It tests: a value that `?x`
gets is tested with the check of `T` at the moment `?x` gets it. It lists: if `?x` has no value
when the body ends, the fill of `T` gives it each value of `T`. `check` and `fill` are the two
rules of the type's `SortDomain` (proposal 077).

| goal | answers | what the typed column does |
|---|---|---|
| `colour(?x)` | `red`, `green`, `blue` | `?x` has no value when the body ends, so the fill lists |
| `fromBody(?x)` | `red` | the body gives `?x` the value `red`, and it is tested then |
| `twoColours([red, ?c])` | `?c` is `red`, `green`, `blue` | `red` is tested, and the fill lists `?c` |

The fill stands after the body. In front of the body it would list a recursive type without end,
before the body could refuse anything.

The fill lists by size, smallest first. So a reader can take part of an infinite domain:
`colour.takeN(2)` reads two colours. A type with too many values to list, such as `Int64`, has a
fill that lists nothing. It leaves the variable with no value, and a value that the variable gets
later is tested at that moment.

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

`anyColour`'s column has no written type, so it has no type. No fill runs there, and nothing tests
the value. A value that comes out of `anyColour` has no proof of a type (§3).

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
of the clause. The load types a clause as it does today (kernel-language §5.3): one typing over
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
it, or a value built of it. The one exception is a variable that the rule head types.

**A variable that the rule head types is proven in the whole body.** A goal of the body may have
such a variable at an untyped column, and `<=>` may join it with a variable that has no proof.
Every value the variable gets is tested at the moment it gets it (§1), so no goal after it is
given a value of another type.

A *new* variable is one that is not in the rule head and in no earlier goal of the body. Nothing
can have given it a value. At a typed column of a rule it needs no proof, if no goal has it at an
untyped column: the rule's fill gives it values. Over `rule hasColour() :- colour(?c)`, `colour`'s
fill lists the colours for `?c`.

An operation has no fill, and no test in front of its body. So a new variable is not passed to an
operation. The load refuses the call, and says to write first the goal that gives the value.

**`narrow` gives a value a type.** The standard library has this rule:

```anthill
rule narrow[A](?x, ?y: A) :- ?y <=> ?x
```

Its first column has no type, so it takes any value. Its second column is typed. The body gives
`?y` the value of `?x`, and the value is tested at that moment (§1). If it is not an `A`, the goal
has no answer. After the goal, `?y` is proven an `A`: it stands at a typed column. `?x` has no
type, as before. So no variable changes its type inside a body.

A written check, `SortDomain[A].check(?x)`, is a goal that tests a value. It proves nothing to the
load: after it, `?x` has no type, as before.

A value with no proof is not passed at a typed position. The load refuses the clause, and says to
narrow the value.

```anthill
rule isInts(?l: List[Int64]) :- true

rule src(?l) :- ?l <=> [1, 2]                -- an untyped column
rule src(?l) :- ?l <=> "junk"

rule viaSrc() :- src(?l), isInts(?l)                                              -- refused at load
rule viaSrcLate() :- isInts(?l), src(?l)                                          -- refused at load
rule viaAliasLate() :- isInts(?m), ?m <=> ?l, src(?l)                             -- refused at load
rule viaSrcChecked() :- src(?l), SortDomain[List[Int64]].check(?l), isInts(?l)    -- refused at load
rule viaSrcNarrowed() :- src(?l), narrow[List[Int64]](?l, ?ints), isInts(?ints)   -- loads
```

`src`'s column has no type, and `src` gives a list and a string. Nothing proves that the value it
gives is a list of integers. `viaSrcLate` writes the two goals the other way round. `?l` still
gets its value from `src`, so it is refused too. `viaAliasLate` gives the value a second name,
`?m`, with `<=>`. `?m` is the value of `?l`, so it is refused too. `viaSrcChecked` writes a check.
The check tests the value, and `?l` has no type after it, so that clause is refused too.

`viaSrcNarrowed` passes the value through `narrow`. `?ints` gets it at a typed column, where it is
tested: every element of the list is looked at, and `"junk"` fails. So `?ints` is proven, and
`isInts` is passed it. `viaSrcNarrowed()` is true.

A type in the rule head proves its variable in the whole body:

```anthill
rule own(?l: List[Int64]) :- src(?l), isInts(?l)        -- loads
rule ownLate(?l: List[Int64]) :- isInts(?l), src(?l)    -- loads
```

`src` has `?l` at an untyped column, and gives a list and a string. The rule head types `?l`, so
each value is tested at the moment `src` gives it. `"junk"` fails that test, and `isInts` is never
passed it. `own(?l)` and `ownLate(?l)` each answer `[1, 2]`.

A new variable is not passed to an operation:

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

In `opFirst`, `?n` is new at the call `inc5(?n)`: no goal before the call gives it a value, and
nothing would test a value before the call gets it. In `opLast`, `ownI` gives `?n` at a typed
column before the call. In `opInRule`, the call is inside the typed rule `useInt`. There `?n` is
new at a typed column of a rule, and that column tests each value before the call gets it.
`opLast(?x)` and `opInRule(?x)` each answer `6`.

A host operation's result is proven at its declared type, as any operation's is. A host function
that returns another value is a fault of the host. A debug switch, off by default, tests each host
result, and stops the run at a wrong one.

A call that passes a proven value runs no test in the callee. Over `rule outer(?x: Colour) :-
colour(?x)`, the goal `outer(?x)` answers the three colours. `outer`'s fill lists them once:
`colour` is passed one of `outer`'s own typed columns, and runs no fill.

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
   The clause gives this goal no answer. It is as with a head that does not match a goal: `fact
   colour(red)` gives no answer to the goal `colour(blue)`. The goal is not false by that: another
   clause may answer it. Example: an `Int64` at a column typed `String`.
3. *It is not known at load.* Then the choice cannot be made. The load refuses the rule that has
   the goal, and the program must say more.

A goal gets its answers from the clauses that apply. An argument that is a new variable with no
type (§3) is matched with every clause, and each clause's fill gives it values of its own type.

In a rule with a type parameter, the citation fixes the type. So the choice is made for each
citation.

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
| `p(?x, ?y)` | `"Int"` and `"String"` | both: `?x` is new and has no type |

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
rule whichC(?v, ?y: String) :- seed(?v), narrow[Int64](?v, ?n), p(?n, ?y)
rule whichC(?v, ?y: String) :- seed(?v), narrow[String](?v, ?s), p(?s, ?y)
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
`Figure` would then be case 3. The clause narrows it: `narrow[Figure](?q, ?f)`.

## 5. Facts

A fact is a clause with no body, and it has the same mechanism as a rule. A fact with no declared
type is untyped, as an untyped rule's columns are. So a value that a goal takes from it has no
proof (§3).

```anthill
fact seed(5)
fact seed("a")
rule isInt(?x: Int64) :- true

rule ints(?v) :- seed(?v), isInt(?v)                           -- refused at load
rule intsC(?v) :- seed(?v), narrow[Int64](?v, ?n), isInt(?n)   -- loads
rule seedInt(?v: Int64) :- seed(?v)                            -- loads
```

Nothing proves that the value from `seed` is an `Int64`, so `ints` is refused. `intsC` narrows the
value: `?n` is an `Int64`. `seedInt` writes the type on its own column, and each value is tested
at the moment `seed` gives it. `intsC(?v)` and `seedInt(?v)` each answer `5`.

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
rule withRed(?c: Colour) :- narrow[Pair](pair(a: red, b: ?c), ?p), isPair(?p)
```

`withRed(?c)` answers `green` and `blue`. At a derived domain the check never waits once the parts
are proven, so a construction of proven parts is always proven there.

**An operation body has no goals, so it cannot narrow.** So a value that the load cannot prove
there is a load error:

```anthill
operation mk(c: Colour) -> Pair = pair(a: red, b: c)       -- refused at load
```

Whether the result is a `Pair` depends on `c`. A typed rule builds such a value: `rule mkPair(?c:
Colour, ?p: Pair) :- ?p <=> pair(a: red, b: ?c)`. The value is tested at the moment the body gives
it to `?p`.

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
- **When a typed column tests a value: after the body, or at the moment its variable gets the
  value.** Decided: at that moment (§1). After the body, a goal that waits for the variable would
  be given the value before the test.
- **A typed column of the clause that a goal of its body has at an untyped column: refused, or
  proven.** Decided: proven (§3). Its value is tested at the moment it gets it, so a refusal would
  protect nothing.
- **An operation called with a new variable: refused at load, or a rule about the order in which
  waiting goals run.** Decided: refused (§3). Whether a clause is sound is then decided at load,
  and a typed rule around the call does what the refused clause wanted.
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
- **A fact with no declared type: typed by its value, or untyped.** Decided: untyped (§5).
- **A sort's constructors and its written domain: which decides.** Weighed: the constructors, with
  no written domain at such a sort. Decided: the written domain, and the load reads it too (§8).
  So a sort can say that only some of the values its constructors build belong to it.
- **An operation body that builds a value of a sort with a written domain.** Weighed: the
  operation writes a test, or the construction tests itself when the operation runs. Decided: a
  load error for now (§8). The lasting answer is the proof at the construction, proposal 072.
- **Where a head's types are kept: beside the head, on each variable, in a pair per argument, or in
  one term.** Decided: one kernel term (§6).

**Unchanged.** A dictionary is never a head argument. A rule body chooses no provider. A sort's and
an operation's `requires` stay as they are. A typed pattern on a `@[simp]` head stays as it is.

## 10. Not decided

1. **A refined type over another sort.** `OddInt` is the odd `Int64`s, with no constructors of its
   own. Today the load takes `OddInt` and `Int64` for unrelated types. A later proposal
   (`060-rewrite.md` §2.20).
2. **A written domain and a constructor's `requires`.** A custom domain should come to mean a
   constructor with a proof (proposal 072, not built). Until then a sort with constructors writes
   its domain by hand, as `Pair` does in §8. How the two become one is settled when 072 is built
   (`060-rewrite.md` §2.22).
3. **How many programs these rules refuse.** Not counted. The count needs the rules built behind a
   switch: stage S1 of ticket `WI-20261221-KRBX3`.
3a. **A goal that no clause applies to.** `p(true, ?y)`, over §4's `p`: `true` is a `Bool`. It has
   no answer. Decided 2026-12-21: this proposal adds no refusal at load for it; what such a goal
   answers is the search's matter. Today it answers nothing ("no solutions").
   Where all clauses of a rule have one type at the column, today such a goal is a load error if
   its argument is a literal, and it loads and answers nothing if its argument is an entity of
   another sort (ticket `WI-20261207-BGPXB`, which asks for the refusal;
   `060-068-ticket-review.md` §3.4).
4. **An explicit bridge from an untyped value to a typed rule.** A later proposal. One goal stands
   for a check and a call for each variant of the rule: `seed(?v), untype(p)(?v, ?y)`, or
   `bridge(p, ?v, ?y)`, in place of §4's two clauses of `whichC` (`060-rewrite.md` §2.14).
5. **Where `narrow` is declared.** The namespace of the standard library that declares `narrow`
   is not chosen (`060-rewrite.md` §2.34, point 3).

---

# Changes to proposal 077 that go with this text

`SortDomain` is proposal 077's (the user, 2026-12-20: "about SortDomain - we have 077 proposal").
So what this rewrite decides about `SortDomain` is written into 077, and not into a new part of
060. Six passages of `docs/proposals/077-rule-members-and-domain-provisions.md` change. Each is
shown as "077 now" (word for word), "New", and "Why". Nothing is applied yet.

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
- *New:* "| the guard `__domain_guard` in front of a body | for a value, nothing in the callee:
  the caller proves each value it passes, and a value that nothing proves is refused at load,
  where the program narrows it (060, "The caller proves what it passes"; user, 2026-12-20 and
  2026-12-21).
  For a variable that has no value, the `check` waits in front of the body, and runs at the
  moment the variable gets a value (060, "A typed column"; user, 2026-12-21). Until that is built,
  open question 8's design is what runs |"
- *Why:* decisions 1 and 7: a walk of a value is written in the program, and the test moves to
  the caller. Decision 29: a value that a typed column gets is tested at the moment it gets it.

**Change 4. Open question 8, after its decision.**

- *077 now:* "**DECIDED (user, 2026-11-27): a trusted call runs nothing; a call that is not trusted
  runs the deep `check` in front of its body and the `fill` after it.**"
- *New:* the same sentence, and after it: "**SUPERSEDED IN PART (user, 2026-12-20; 060, "The caller
  proves what it passes").** No check is run on a value in front of a body. A call that passes a
  value which nothing proves is refused at load, and the program narrows the value,
  `narrow[X](?x, ?y)`. A call that passes a proven value runs nothing, as a trusted
  call does. A call that passes a variable with no value sets the `check` to wait in front of the
  body, so that a value the variable gets is tested at that moment, and runs the `fill` after the
  body (user, 2026-12-21). What follows describes what is built, until the new rule is."
- *Why:* decisions 7 and 29.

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
  body ends in `?a != ?b` lists the pairs of two different colours. This should come to mean a
  constructor with a proof, `entity pair(a: Colour, b: Colour) requires a != b` (proposal 072, not
  built; user, 2026-12-20). Until 072 is built a sort writes such a domain by hand, and an
  operation body that builds a value of the sort from a part the load cannot decide is refused at
  load (060.2, "A value the program writes")."
- *Why:* decision 25.

---

*Not part of the proposal text; to delete when it is applied.* What became of the present 060:

| the present 060 | in this draft |
|---|---|
| "The rule" and its table | "The rule", rewritten |
| §1, `require[X]` | §7, as 079 writes it; the old spellings are load errors today |
| §2, the typed head and its table by mode | §1 and §3 |
| §2.1, the form with no `?` | §1, "A second spelling"; how it was built is left out |
| §2.2, the generator; a sort that defines its own domain | §1; the written domain is 077's, and §8 points to it |
| §2.3, `SortDomain` through the requirement channel | 077; §7 has one sentence. Left out: how a domain is derived, the dictionary examples, the rounds. They are implementation, and move to a design file when this text is applied, so that nothing is lost |
| §3, the anchor; §4, determinism | §7, one sentence each |
| §5, non-goals | "Unchanged" |
