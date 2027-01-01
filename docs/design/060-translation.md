# 060: how a typed clause is translated into an untyped one

**Status.** A chapter to read, 2026-12-22. It says in one place what decisions 38 to 43 give
([`060-rewrite.md`](060-rewrite.md) §2.1). It is not approved, and it is not part of the draft
([`060-draft.md`](060-draft.md)) yet. Nothing in it is built: `narrow` with three columns and
`fillEach` do not exist, and today's build translates in another way (§7).

**Changed since (proposal 077.1, 2026-12-27). The text below is not rewritten.**

- A `fill` goal reads `SortDomainFill`: `SortDomainFill[E].fill(?x)`, where this chapter writes
  `SortDomain[E].fill(?x)`.
- For each type parameter `E` of a rule, the compiler adds the requirement `SortDomainFill[E]`,
  and each goal that calls the rule passes the `SortDomainFill` of the type that it gives for `E`.
- A rule that tests a value at its type parameter writes the requirement `SortDomain[E]`. The rule
  `take` of §6 is then written `rule take[E](?l: List[E]) :- SortDomain[E], srcAny(?l)`.
- `narrow[A]` has the requirement `SortDomain[A]`. A `narrow` goal at a type that provides no
  `SortDomain` is refused at load.
- An entry of `?open` holds the `SortDomain` of its part, as §6 says. `fillEach` reads the `fill`
  from it, through `requires SortDomainFill`.

Proposal 060 has these corrections. Proposal 077.1 §4 shows the translation of a rule with a type
parameter, written and translated by hand.

**Words.** Clause, goal, body, rule head, column, caller, query, answer, type parameter,
`SortDomain`: [`docs/terms.md`](../terms.md). A *typed variable* is a variable that the typing of
the clause gives a type (kernel-language §5.3). This chapter has three kinds:

- a variable at a typed column of the rule head;
- a new variable that a goal of the body has at a typed column of the rule that the goal calls;
- a new variable that `<=>` joins with a part of a typed value. In `?l <=> [?x, ?x]`, with `?l` a
  `List[E]`, `?x` is an `E`.

## 1. What the translation is for

A program writes types in rule heads. The search that answers a query knows no types: it runs
untyped clauses, and it compares terms. So each typed clause is translated into an untyped clause
when the program is compiled. The types of the columns become data in the head term, where they
say which goals the clause applies to (draft §6). The search runs nothing for them. Where a type
has work to do while a query is answered, the translation adds a goal that does this work.

A type has two kinds of work:

- **to give values.** A typed variable that no goal gave a value gets the values of its type;
- **to test.** A value that comes from untyped code is tested before a typed variable gets it.

## 2. Two moments

| when | what is done |
|---|---|
| the program is compiled (the load) | the translation adds goals to the text of a clause. Nothing runs |
| a query is answered (the search) | the added goals run, as every other goal of the clause does |

## 3. What the translation does with a clause

1. It adds no goal for the types of the rule head. They become data in the head term (draft §6).
   For a typed variable `?h` that the rule head writes, it adds no `fill` goal to this clause. The body may write `?h` too: there is still no `fill`
   goal for it. `?h` is the caller's variable. Step 2 adds the `fill` goal for it, in the clause
   or the query where that variable is in no rule head.
2. For each typed variable `?b`, of type `T`, that the rule head does not write, it adds the goal
   `SortDomain[T].fill(?b)` at the end of the body. The clause writes `?b` in its body only: a
   goal of the body has `?b` at a typed column of the rule that the goal calls.
3. Where a goal gives a typed variable `?h`, of type `T`, a value from untyped code, it adds two
   goals. After that goal it adds `narrow[T](?v, ?h, ?open)`. At the end of the body it adds
   `fillEach(?open)`. `?v` and `?open` are new variables, and the untyped goal has `?v` where the
   program wrote `?h`.
4. It changes nothing else. A goal that passes a proven value to a typed rule stays as written.

A query is translated as a body is: step 2 adds its goals at the end of the query.

**A clause that holds a cut** (decision 45). In front of each cut, the translation adds a `fill`
goal for each typed variable that a goal written before that cut has. A typed variable of the
rule head is one of them: this is the one exception to step 1. A cut keeps the first answer of
the goals before it, so the values are given before it. `rule firstBool(?b: Bool) :-
anyBool(?b), !` is translated to `rule firstBool(?b) :- anyBool(?b), SortDomain[Bool].fill(?b),
!`, and `firstBool(?b)` answers `true`.

**A side of `|`** (decision 47). If the body writes a typed variable only inside a `|`, step 2
adds its `fill` goal at the end of each side that writes it, and not at the end of the body. `rule
orTrue() :- (anyList(?m) & isOne(?m) | true)` is translated to `rule orTrue() :- (anyList(?m) &
isOne(?m) & SortDomain[List[Bool]].fill(?m) | true)`.

A type parameter of the rule is passed on when a query is answered: §6.

The translated texts of §5 and §6 show the goals. They write a head without the types of its
columns: `rule colour(?c)` stands for the head term `TypedHead(colour, types(Colour), args(?c))`
of draft §6.

In step 3, "a value from untyped code" is one of two things. A goal of the body has `?h` at an
untyped column of the rule that it calls. Or `<=>` joins `?h` with a value that has no proof. The
typed variable at such a place is always a typed variable of the rule head. A variable of the
body that stands at an untyped column has no type (draft §3): to give its value to a typed
variable, the program writes `narrow` itself.

## 4. What each added goal does when a query is answered

| goal | what it does |
|---|---|
| `SortDomain[T].fill(?b)`, and `?b` has a value | nothing. It does not go into the value |
| `SortDomain[T].fill(?b)`, and `?b` has no value | it gives `?b` the first value of `T`. Each time one more answer is read, it gives `?b` the next value. After the last value it gives no more answers |
| `narrow[T](?v, ?h, ?open)`, and `?v` has a value | it tests the value of `?v` with the check of `T`. If the test fails, the goal fails. If the test holds, `?h` gets the value. `?open` gets the list of the parts of the value that have no value, each with its type |
| `narrow[T](?v, ?h, ?open)`, and `?v` has no value | it tests nothing, and `?open` is empty. `?h` and `?v` are then one variable, and a value that it gets later is tested when it is there. `?h` gets the values of `T` from its own `fill` goal (draft §3) |
| `fillEach(?open)` | for each part in the list, what `fill` does for a variable: nothing if the part has a value by then, and the values of its type if it has none |

"A variable is listed" means the second line of this table.

## 5. An example

Written:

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
  rule pass(?c: Colour) :- colour(?c)
  rule hasRed() :- colour(?c), isRed(?c)

  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule ownOpen(?l: List[Bool]) :- srcOpen(?l)
end
```

Translated, by hand. Three goals are added. The heads are written without their types (§3). The
sort is as written.

```anthill
  rule colour(?c) :- true
  rule isRed(?c) :- ?c <=> red
  rule pass(?c) :- colour(?c)
  rule hasRed() :- colour(?c), isRed(?c), SortDomain[Colour].fill(?c)

  rule srcOpen(?r) :- ?r <=> [true, ?]
  rule ownOpen(?l) :- srcOpen(?v), narrow[List[Bool]](?v, ?l, ?open), fillEach(?open)
```

The query `colour(?c)` is translated to two goals: `colour(?c)`, and then
`SortDomain[Colour].fill(?c)`.

| goal that the translation adds | step of §3 | why it is there |
|---|---|---|
| `SortDomain[Colour].fill(?c)` at the end of `hasRed` | 2 | `?c` stands at `colour`'s typed column, and `hasRed` writes `?c` only in its body |
| `SortDomain[Colour].fill(?c)` at the end of the query `colour(?c)` | 2 | the same, for a query |
| nothing in `colour`, `isRed` and `pass` | 1 | their `?c` is in the rule head |
| `narrow[List[Bool]](?v, ?l, ?open)` in `ownOpen` | 3 | `srcOpen` is untyped, and the program wrote the typed `?l` at its column |
| `fillEach(?open)` at the end of `ownOpen` | 3 | the parts with no value, in the value that `srcOpen` gave |

**The query `colour(?c)`.**

| | goal that runs | `?c` after it |
|---|---|---|
| 1 | `colour(?c)`: its body is `true` | no value |
| 2 | `SortDomain[Colour].fill(?c)`: `?c` has no value, so it gets the first value | `red`: the first answer |
| 3 | one more answer is read: the same goal gives the next value | `green`: the second answer |
| 4 | one more answer is read | `blue`: the third answer |
| 5 | one more answer is read: no value is left | the search ends |

The query `pass(?c)` runs in the same way. `pass` calls `colour`, neither gives `?c` a value, and
the query's `fill` goal gives the three colours.

**The query `hasRed()`.**

| | goal that runs | `?c` after it |
|---|---|---|
| 1 | `colour(?c)` | no value |
| 2 | `isRed(?c)`: its body is `?c <=> red` | `red` |
| 3 | `SortDomain[Colour].fill(?c)`: `?c` has a value, so the goal does nothing | `red`. The answer is `true` |

**The query `ownOpen(?l)`.** It is translated to `ownOpen(?l)`, and then
`SortDomain[List[Bool]].fill(?l)`.

| | goal that runs | after it |
|---|---|---|
| 1 | `srcOpen(?v)` | `?v` is `[true, ?]`: the second element of the list has no value |
| 2 | `narrow[List[Bool]](?v, ?l, ?open)`: it tests `true`. The second element has nothing to test yet | `?l` is `[true, ?]`. `?open` has one entry: the second element, with the type `Bool` |
| 3 | `fillEach(?open)`: the second element has no value, so it gets the first value of `Bool` | `?l` is `[true, true]` |
| 4 | the query's `SortDomain[List[Bool]].fill(?l)`: `?l` has a value, so the goal does nothing | the first answer: `[true, true]` |
| 5 | one more answer is read: `fillEach` gives the second element the next value, and goal 4 runs again | the second answer: `[true, false]` |
| 6 | one more answer is read: no value is left | the search ends |

## 6. Type parameters and nested types

**What this section is for.** An added goal names a type: `SortDomain[T].fill(?b)`,
`narrow[T](?v, ?h, ?open)`. If `T` is written with a type parameter of the rule, the compiler does
not know the type: each caller fixes it. This section says how the `SortDomain` of that type
reaches the added goal.

**The rule.** Kernel-language §5.3 has it already (and draft §7), and this chapter keeps it. The
user's wording of it (2026-12-22): "providers are instantiated at the call, and required
conditions should be resolved and instantiated at call place (or should be in requires in a place
of a call)". In three points:

1. **A provider is instantiated at the call.** The clauses of `SortDomain` are written once for a
   sort, or the loader derives them once: `List` has one `fill` and one `check`, for every `T`.
   No provider is kept for each type. A goal that names a type needs the provider of that type,
   and the compiler instantiates the provider at that goal.
2. **The conditions of the provision are found and instantiated at the same place.** `List`'s
   provision has one condition: `List provides SortDomain[List[T]] :- SortDomain[T]`. At a goal
   that names `List[Bool]`, the compiler instantiates `Bool`'s provider too. The provider of
   `List[Bool]` has it as a part. So a goal that has the provider of `List[T]` is passed nothing
   more for `T`.
3. **A condition that cannot be found there is a requirement of the clause that has the goal.**
   It cannot be found if its type is a type parameter of that clause. In `rule take[E](…)` below,
   the goal `narrow[List[E]](…)` names `List[E]`, and the condition is `SortDomain[E]`. That is a
   requirement of `take`: each goal that calls `take` passes a provider for it, by this same
   rule. A rule has the requirement with no line written, for each type parameter that its typed
   columns name (draft §7). An operation writes the line: `requires SortDomain[X]`. If the clause
   has no such requirement, the goal is refused at load.

A provider with no part from a requirement is complete when the program is compiled. A provider
with such a part is complete when a query is answered and the caller has passed the part.

| type that a goal names | its provider, instantiated at that goal |
|---|---|
| `Bool` | `Bool`'s clauses |
| `List[Bool]` | `List`'s clauses, with the provider of `Bool` |
| `Two[Colour, Bool]` | `Two`'s clauses, with the providers of `Colour` and of `Bool` |
| `List[Two[Colour, Bool]]` | `List`'s clauses, with the provider of `Two[Colour, Bool]` |
| `List[E]`, in a clause that has the type parameter `E` | `List`'s clauses, with the provider that the clause's requirement holds for `E` |

Proposal 060 §2.3 writes the provider of `Wrap[Colour]` as `Dictionary(…, D_Colour, impl: Wrap)`:
`Colour`'s provider is its condition. Below, "the `SortDomain` of a type" is the provider that a
goal has for that type, and "a clause holds it" says that the clause's requirement has it.

Kernel-language §5.3 writes `List`'s check so (as built today):

```
List provides SortDomain[List[T]] :- SortDomain[T]    -- derived
  rule check(?x) :- nonvar(?x), checkCase(?x)
  rule checkCase(nil)
  rule checkCase(cons(head: ?h, tail: ?t)) :- check(?t), SortDomain[T].check(?h)
```

The condition after `:-` is the part for `T`. `SortDomain[T].check(?h)` runs the check of that
part on the first element. `check(?t)` runs `List`'s check again, with the whole provider, on the
rest of the list. Today this check leaves a waiting test at a part with no value, and goes on.
The check of this chapter's `narrow` does the same, and it also puts that part into `?open`, with
the `SortDomain` that it has for the part at that place ([`060-rewrite.md`](060-rewrite.md)
§2.45, the table of point 11). So a part that a later goal gives a value is tested then (§8).

**What the translation changes** is the goal that reads the `SortDomain`. Today the called rule
reads it, for its own rule-head column. Here the clause that writes the variable reads it: in the
`fill` goal at the end of its body (step 2 of §3), or in `narrow` (step 3).

**How the translated text shows it.** The heads are written without the types of their columns
(§3), and the brackets stay. A
bracket at a rule head, `rule dup[E](?l)`, says that the clause holds the `SortDomain` of `E`. A
bracket at a goal, `dup[Two[F, Bool]](?l)`, says which `SortDomain` the goal passes. Where the
program leaves a bracket out, the typing fixes the type (kernel-language §5.3), and the
translated text has the bracket.

Written:

```anthill
namespace m
  import anthill.prelude.{List, Bool}

  sort Colour
    entity red
    entity green
    entity blue
  end
  import m.Colour.{red, green, blue}

  sort Two[A, B]
    entity two(a: A, b: B)
  end
  import m.Two.{two}

  rule dup[E](?l: List[E]) :- ?l <=> [?x, ?x]
  rule dupTwos[F](?l: List[Two[F, Bool]]) :- dup[Two[F, Bool]](?l)
  rule colourDups(?l: List[Two[Colour, Bool]]) :- dupTwos[Colour](?l)

  rule srcAny(?r) :- ?r <=> [two(a: red, b: ?), ?]
  rule take[E](?l: List[E]) :- srcAny(?l)
end
```

Translated, by hand. Three goals are added. The sorts are as written.

```anthill
  rule dup[E](?l) :- ?l <=> [?x, ?x], SortDomain[E].fill(?x)
  rule dupTwos[F](?l) :- dup[Two[F, Bool]](?l)
  rule colourDups(?l) :- dupTwos[Colour](?l)

  rule srcAny(?r) :- ?r <=> [two(a: red, b: ?), ?]
  rule take[E](?l) :- srcAny(?v), narrow[List[E]](?v, ?l, ?open), fillEach(?open)
```

| goal that the translation adds | step of §3 | why it is there |
|---|---|---|
| `SortDomain[E].fill(?x)` at the end of `dup` | 2 | `?x` is an `E`: `<=>` joins it with an element of `?l`, a `List[E]`. `dup` writes `?x` only in its body |
| nothing in `dupTwos` and `colourDups` | 1 | their `?l` is in the rule head |
| `narrow[List[E]](?v, ?l, ?open)` in `take` | 3 | `srcAny` is untyped, and the program wrote the typed `?l` at its column |
| `fillEach(?open)` at the end of `take` | 3 | the parts with no value, in the value that `srcAny` gave |

Who passes which `SortDomain`, and who reads it:

| goal in the translated text | `SortDomain` | where it comes from |
|---|---|---|
| `dupTwos[Colour](?l)`, in `colourDups` | it passes `Colour`'s | the compiler finds it when the program is compiled |
| `dup[Two[F, Bool]](?l)`, in `dupTwos` | it passes `Two[F, Bool]`'s | put together from `Two`'s, the one that `dupTwos` holds for `F`, and `Bool`'s |
| `SortDomain[E].fill(?x)`, in `dup` | it reads `E`'s | the one that `dup` holds for `E`: its caller passed it |
| `narrow[List[E]](?v, ?l, ?open)`, in `take` | it reads `List[E]`'s | put together from `List`'s and the one that `take` holds for `E` |

`dup` gives `?x` its values before `dup` ends. So `dupTwos`, `colourDups` and the query get a list
with no part that has no value. Nothing goes up with `?l` but its value.

**The query `colourDups(?l)`.** It is translated to `colourDups(?l)`, and then
`SortDomain[List[Two[Colour, Bool]]].fill(?l)`.

| | goal that runs | after it |
|---|---|---|
| 1 | `colourDups` calls `dupTwos[Colour](?l)` | `dupTwos` holds `Colour`'s `SortDomain` for `F` |
| 2 | `dupTwos` calls `dup[Two[F, Bool]](?l)` | `dup` holds the `SortDomain` of `Two[Colour, Bool]` for `E` |
| 3 | in `dup`, `?l <=> [?x, ?x]` | `?l` is a list of two elements. Both are `?x`, and `?x` has no value |
| 4 | in `dup`, `SortDomain[E].fill(?x)`: `?x` has no value. The fill is `Two`'s: it builds `two(a: ?a, b: ?b)`, gives `?a` the first value with `Colour`'s fill and `?b` the first value with `Bool`'s. Both are parts of the `SortDomain` that `dup` holds | `?l` is `[two(a: red, b: true), two(a: red, b: true)]` |
| 5 | the query's `SortDomain[List[Two[Colour, Bool]]].fill(?l)`: `?l` has a value, so the goal does nothing | the first answer |
| 6 | one more answer is read: the goal of line 4 gives `?x` the next value | `[two(a: red, b: false), two(a: red, b: false)]`: the second answer |
| 7 | each time one more answer is read, the same | six answers: three colours, two booleans. Then the search ends |

**The query `take[Two[Colour, Bool]](?l)`.** It is translated to that goal, and then
`SortDomain[List[Two[Colour, Bool]]].fill(?l)`.

| | goal that runs | after it |
|---|---|---|
| 1 | the query calls `take[Two[Colour, Bool]](?l)` | `take` holds the `SortDomain` of `Two[Colour, Bool]` for `E` |
| 2 | `srcAny(?v)` | `?v` is `[two(a: red, b: ?), ?]`. The field `b` of the first element has no value. The second element has no value |
| 3 | `narrow[List[E]](?v, ?l, ?open)`. `List`'s check goes through the list, with `E`'s check for each element. First element: `Two`'s check finds `two`, tests `red` with `Colour`'s check, and finds no value at `b`. Second element: no value | `?l` is `[two(a: red, b: ?), ?]`. `?open` has two entries: the field `b` with `Bool`'s `SortDomain`, and the second element with the `SortDomain` of `Two[Colour, Bool]` |
| 4 | `fillEach(?open)`: the field `b` gets the first value of `Bool`, and the second element gets the first value of `Two[Colour, Bool]` | `?l` is `[two(a: red, b: true), two(a: red, b: true)]` |
| 5 | the query's `fill` goal: `?l` has a value, so the goal does nothing | the first answer |
| 6 | each time one more answer is read, `fillEach` gives the next value | twelve answers: two values for the field `b`, six for the second element. Then the search ends |

Each entry of `?open` has the `SortDomain` of its own part. `narrow` has them because the check
goes down the value and down the type together: `List`'s check has `E`'s for an element, and
`Two`'s check has `Colour`'s for the field `a` and `Bool`'s for the field `b`.

## 7. Today's build

Today's build translates too, in another way. Every typed rule gets a test in front of its body
and the fill after its body, for the typed columns of its own head. So a rule gives its head
variable the values itself, where this chapter leaves that to the caller. And today's fill, for a
variable that has a value, goes through the whole value. Decisions 38 to 40 take these away.

## 8. What this chapter leaves out

- Which clause a goal takes when two clauses differ in a type of the rule head: draft §4 to §6.
- A part with no value is tested when it gets a value (draft §3). `fillEach` gives it values of
  its type, and a later goal of the body may give it a value before that.
- Step 3 is written for a `?h` that has no value at that goal. If `?h` has a value there, the
  value goes to the untyped goal as it is (draft §3). How the translated text writes that is not
  settled. It belongs to the build ticket, WI-20261221-KRBX3.
- A program may write `narrow[T](?v, ?h, ?open)` and `fillEach(?open)` itself, or
  `narrowAndFill[T](?v, ?h)`, which is the two together (decisions 42 and 43). They are goals as
  any other.
