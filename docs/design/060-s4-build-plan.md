# Stage S4 of the rewrite of proposal 060: build plan

The ticket is `WI-20261221-KRBX3`. The rules are those of proposal 060, "The rule", §1 and §3; the
translation, goal by goal, is in [`060-translation.md`](060-translation.md). Steps 4a to 4f are
built, and the switch they were built behind is gone. The stage lands together with S3.2: without it the refusal of S3.2 stops tests that have no other way to
get a value, and without S3.2 a rule could pass on a value that nothing tests.

## What the stage does

| | today | after the stage |
|---|---|---|
| a typed column of the called rule | the test in front of the body and the `fill` after it, both in the called rule | nothing in the called rule |
| a variable that a body writes and its head does not | nothing: the called rule gives it values | a `fill` goal at the end of that body, side of `\|` or query |
| a typed variable of the head at an untyped column, or joined by `<=>` with a value that has no proof | nothing: the test in front of the body waits | `narrow` after that goal, `fillEach` at the end of the body |
| a cut | nothing | a `fill` goal in front of it for each typed variable of the goals before it |
| `fill` of a variable that has a value | walks the value and tests it | does nothing |

## How the goals are added

**The load writes them as a program would.** An added goal is the goal
`SortDomainFill[B].fill(?b)`, `SortDomain[T].narrow(?v, ?h, ?open)` or `SortDomain.fillEach(?open)`,
with the mark that the load added it. The passes that read such a goal in a program read an added one
too: at a concrete type, at a type parameter of the rule or of its sort, at a type built of one. So
no second way to find a provider is built. Not taken: goals that carry a provider built in the pass
that adds them, as today's typed columns do; it is a second copy of that reading.

**`fill` goals are added after the typing of the clause**, for the typing gives a variable of the
body its type. **`narrow` goals are added before it**: a typed variable of the head has its type
written, and whether a column of a goal is typed is read from the heads of the rules. The typing then
reads `?v` and `?open` as it reads a program's own.

**A value that the variable already has goes to the untyped goal as it is** (060 §3). So the
translation of `rule own(?l: List[Bool]) :- src(?l)` is

    given(?l, ?v), src(?v), SortDomain[List[Bool]].narrow(?v, ?l, ?open), SortDomain.fillEach(?open)

where the kernel goal `given(?l, ?v)` (built as `copy_open`, which also names `?open`) makes `?v` the value of `?l`, if `?l` has one, and else does
nothing. Without it `src` is asked for all its values where the caller gave one, and a `src` with no
end does not stop. Not taken: `src(?l)` with the test after it. `?l` would then have the value before
the test, and a goal that waits for `?l` would run on it.

## Steps

Each was built behind a switch first, and measured with it on and off.

| step | what is built | how it is checked |
|---|---|---|
| 4a | `fill` goals for the variables of a body, a side of `\|`, a query, and the reading of a rule by an operation (decision 55); `fill` does nothing for a variable with a value; no `fill` in the called rule | the tables of 060, "The rule" and §1; `colourDups` of §7; `firstTwo` |
| 4b | `narrow`, `fillEach` and `given` for a typed variable of the head | `own`, `ownLate`, `ownOpen` of 060; `viaPart` and `viaPartFirst` of `077-review/part.anthill`, which call `len2` with a string today |
| 4c | the `fill` goals in front of a cut | `firstBool` |
| 4d | the test in front of the body is removed, and with it the mark of a trusted call and the kernel's own type test | the tests that wait (below); the steps of a recursion over a list do not grow |
| 4e | the switch that tests each result of a host operation | a host function that returns a string at `Int64` stops the run |
| 4f | the values that the program writes, at a sort that writes its own `fill` rules (060 §8): the load runs the `check` | a value that holds loads, one that does not is refused, one that waits is to be narrowed |

4d is last of the four that change answers: while the test stands, a wrong value that 4b misses is
refused and does not pass unseen.

**The switch of 4e** is off by default. `ANTHILL_CHECK_HOST_RESULTS=1` in the environment, or
`KnowledgeBase::set_check_host_results(true)` before the host functions are registered, turns it on. Then
the result of each host function goes through the `check` of the operation's declared result, and a value
that fails stops the program with a panic that names the operation, the value and the type. A result
that the `check` waits on, a type with a variable, and a type that provides no `SortDomain` are not
tested.

## What a value needs once no goal tests it

The test in front of the body also refused values that the load let through. Each of these is now a
refusal of the load, by a rule that is approved already; the last column names it.

| the program | what the load says | rule |
|---|---|---|
| `a4(other())` over `rule a4(?x: Leaf)` | the argument is of another sort | kernel-language §5.3, a goal's argument fits its column |
| `two((red, red))` over `rule two(?x: (Colour, Size))` | the tuple is of another type | the same |
| `isInts(?p)`, where `?p` comes from `Held(b: ?p)` over `entity Held(b: Box)` | `?p` has no proof at `Box[Int64]`: narrow it | 077.1 §5, a type argument that a field leaves out is one unknown type |
| `isInts(mkBox(1))`, `?p <=> mkBox(1)` over `operation mkBox(n: Int64) -> Box` | the same for a result | the same |
| `fact item(c: blue)`, `isColour(blue)`, where nothing declares `blue` | the name is no `Colour` | 060 §3, a value at a typed position has a proof |

A typed variable of the rule head that gets such a value is narrowed by the load, as at an untyped
column: `rule ints(?p: Box[Int64]) :- Held(b: ?p)` lists the boxes of `Int64` alone. At
`rule anys[A](?p: Box[A]) :- Held(b: ?p)` the test needs the requirement `SortDomain[A]`.

More of the same kind:

- **A typed variable in a pattern of the head**, `rule a1(box(?v: Colour)) :- true`: the column has
  no written type, so the load puts a `check` of `?v` at the start of the body and `fillEach` at its
  end. An untyped one, `rule a3(box(?v)) :- colour(?v)`, gets nothing.
- **A pattern in the head of a provider's rule has the type of its column**, where the provision
  gives one: the sort at its own parameters for the sort's `fill`, and the type that the spec
  declares for the column of another rule. In `sort LBox[E]`, `?v` of `rule fill(lbox(?v)) :- …` is
  an `E`. So it gets its `fill` goal, the `check` that the load makes from that rule tests it, and
  `rule fill(lbox(?v)) :- ints(?v)` is refused, as with `?v: E` written.
- **A requirement that the sort writes** (`sort LBox[E] requires SortDomain[E]`) gives the provider
  for such a goal in a block of any spec, as a condition of the provision does.
- **A goal beside its own rule stands at the sort's own parameter**: in `sort Pair[T]`, `?w` of
  `rule counted(1) :- dom(?w)` over `rule dom(?w: Wrap[T])` is a `Wrap[T]` and gets its `fill` goal.
  `Pair[T = Colour].counted` has one answer for each `Wrap[Colour]`.
- **The list of the open parts that a `check` gives** (`List[SortDomainTask]`) gets no `fill` goal,
  nor does a variable at `Nothing`.
- **A type that leaves a requirement with a name open**, `MySet[Int64]` over `sort MySet[T] requires
  O: WeakOrd[T]`, is filled without it: the value chooses it where it is built.
- **A made `check` tests each part once.** A part that the rule's own goals test gets no second test:
  one that `check` is called on, and one passed to a helper of the block whose every rule tests it
  (`sub(?x)` over `rule sub(?t: KTree) :- fill(?t)`). Two tests of a part double the work at each
  level of a value. And a typed head of a `fill` rule, `rule fill(?x: Bx) :- ?x <=> bx(?v), …`, is
  built of such parts in the made `check`, so it gets no `narrow` there.
- **A rule takes the `SortDomainFill` of each type variable that the types of its head name**, with
  no line written (060 §7). Its goal `fill` of a variable at such a type reads it, and a caller passes
  it.
- **A narrower sort is no proof at a sort that writes its own `fill` rules** (decision 26 of
  [`060-rewrite.md`](060-rewrite.md)). `Shape` has no constructors and lists `circle(r: 1)`, and `Circle` requires `Shape`: the
  load runs the `check` of `Shape` on a `Circle` that the program writes there, and a variable at
  `Circle` is to be narrowed. The positions are those of a rule, and in an operation or a constant
  also the value of a `let` that writes its type, the constant's own, and what each branch of an `if`
  or a `match` gives. Each part is judged by its own type: `[?s, circle(r: 2)]` is a `List[Shape]`,
  and its second element is refused. A function that gives a `Circle` is none that gives a `Shape`,
  and one that takes a `Shape` is none that is given a `Circle`: nothing tests what a function gives
  or takes when it is called.
- **A provider's rule has the types of the declaration that it answers** (2027-01-01). A goal on the
  rule reads the declaration, `sort Pick[T] rule pick(?x: T)`. So over `sort Can`, which provides
  `Pick[Can]`, `rule pick(?x) :- src(?x)` means `?x: Can`, and `rule pick(?x: Colour) :- …` is
  refused. Where the declaration writes no type, `rule pick(?x)`, the provider's rule writes none:
  `rule pick(?x: Can) :- true` is refused, for `rule seven(?x) :- src(?x), Pick[Can].pick(?x)` would
  pass on a value that nothing tests. The library declares `rule fill(?x)`, so the head of a `fill`
  rule writes no type for its value.
- **A `fill` rule gives values of its sort, each with a proof** (2027-01-01). In the block of `Hue`,
  `rule fill(?x) :- src(?x)` over `fact src(7)` is refused, for a typed variable at `Hue` would get
  `7`. No goal can narrow the value: the `check` of `Hue` is made from this rule. The program writes
  the type of the column, `entity Src(h: Hue)` and `rule fill(?x) :- Src(?x)`, or the constructors,
  `rule fill(hr) :- src(hr)`. A part in the head is narrowed, as in any rule: `rule fill(box(?w)) :-
  src(?v), SortDomain[Colour].narrowAndFill(?v, ?w)`. A value of another sort, `rule fill(?x) :- ?x
  <=> red`, is refused.
- **A `fill` goal gives values of the type that it names**, so `rule p(?x: Colour) :-
  SortDomainFill[Hue].fill(?x)` is refused, in a side of `|` too. For a variable with no type that
  has a value the goal does nothing (060 §1).
- **The open parts of a tested value have their values in front of a cut** (060 §3, "A cut"). Over
  `fact one([?])`, `rule first(?l: List[Bool]) :- one(?l), !` answers `[true]` alone.
- **A test under a quantifier has new variables in each run of the body**, for the test of one run
  says nothing of the next: `rule likesAll(?c: Colour) :- (forall ?n in [1, 2]: likes(?c, ?n))`.
- **A `fill` goal that the program writes** takes the place of the added one only on the way it
  stands on: written in one side of `|`, or under `not`, it leaves the other ways to the added one.
- **A query that writes the type of a variable** tests it after the goal where the goal's own column
  proves nothing: over `fact seed(red)` and `fact seed(7)`, `seed(?x: Colour)` answers `red`. At a
  column of that type it adds no test.
- **A requirement in a rule of a block** is asked of the conditions of the provision, which are in
  scope there (kernel-language §8.7), and the rule is refused where the provision states none.
- **The `check` made from a `fill` rule** tests each part of the value, also one that no goal of the
  rule gives a value: `rule fill(bx(?v)) :- true` over `entity bx(v: Hue)` gives a `Hue` for `?v`, and
  the made `check` tests it. Where one side of an `a | b` gives a part a value and the other does not, the
  test is in the other side, so a part is tested, and listed, once.
- **A value inside a fact** at a typed field is tested, whether the fact's own column has a type or
  not: `fact p(bx(v: hb))` is refused where `hb` is no value of the sort's `fill`.
- **One fault is said once.** A value of which the load cannot tell is not named beside an error at
  the same goal for a type that the goal leaves open.
- **A call that waits or fails beside a variable of an endless type** leaves the search with no end:
  `?r` of `loads(1) :- KB.loaded(…) <=> ?r` gets the values of `?r`'s type, one after another, each
  beside the call that did not give it. It is the rule for a variable of a body (item 2 of 060).
- **One condition is said once** in a conditional answer, though the rule and its caller both wait
  for it.
- **A goal of another type under `not` or in a side of `|`** counts as a goal with no answer: no rule
  of the relation is asked.
- **Facts beside a rule of the same entity** keep their types, and the rule is kept at the type that
  its typing finds. So a goal over them at the rule's own type parameter needs `SortDomain[E]`, as a
  goal over facts alone does (060.1 §9). The goal passes the rule the requirement that it writes, at the
  type that the goal selects by: `rule bx(id: 5, v: some(?x)) :- SortDomain[E], bx(id: 6, v: some(?x))` in
  `Cell2[E]` answers `Cell2[Int64].bx(id: 5, v: ?v)`, and a rule of the sort with that goal and no
  requirement is refused. The type of the rule is read from the values inside its head too: a rule that
  gives `some(?x)` for an `Int64` answers no goal at `Cell2[String]`.
- **A variable that stands only at columns with no written type has no type**, so it gets no `fill`
  goal (060, "The rule", item 6): over `fact seed(red)`, `rule any(1) :- nonvar(?x), seed(?x)` has a
  conditional answer. A goal reads only the types that the heads of its relation write (060 §3,
  2027-01-01). An operation that reads the rows of a relation reads them at the types that the typing
  works out from the rules.
- **A later fact changes nothing for an earlier goal** (2027-01-01): a fact writes no type, so a goal is
  matched against every fact of its relation. An entity's facts are looked up by the type parameters of
  its sort, which no fact changes.
- **A value that comes out of a position at `Term` has no proof at another type** (2027-01-01): `Term`
  takes every value. Over `rule tv(?x: Term) :- raw(?x)`, `tv(?x), colour(?x)` is refused, and
  `rule q(?x: Colour) :- tv(?x)` tests the value, as it does one of an untyped column. The same holds
  for an entity's field, an operation's result and the rule's own head at `Term`. The same holds for a part of a value
  at a type that holds `Term`, taken out by `<=>`, by a quantifier, or behind a type parameter: over
  `operation same[A](l: List[A]) -> List[A]`, a part of `same(?y)` has no proof where `?y` is a
  `List[Term]`. A value built of such a part is accepted where the type has `Term` at that part.
- **A goal names the rule's own type parameter in its square brackets** (2027-01-01; kernel-language
  §5.3), `rule hasAny[T](?w: Wrap[T]) :- SortDomain[T], tag[T](?)`, and takes the rule's requirement
  there. Not built: at a type built of the parameter, `tag[List[T]](?)`, a requirement that a provision
  builds from the rule's own (060.1 §1, "A goal at a larger instance"); and in a rule of `sort U[T]`
  that writes `SortDomain[T]` itself, a goal on a rule with a type parameter of its own (the sort writes
  `requires SortDomain[T]` instead).
- **A variable of `forall(?x), … -: …`** stands at a constant when the goal runs, and a `fill` goal
  does nothing there, as for any value: `forall(?x), nat(?x) -: nat(s(?x))` holds, and its negation
  does not.
- **A side of `a | b` that gives a variable a value of another type** is refused at load: `(ints(?m) |
  ?m <=> "x"), same(?m, ?n)` over `rule same(?y: List[Int64], ?z: List[Int64])`, and a variable at
  `List[Int64]` in a side of one `|` and at `String` in a side of the next. The load reads each side
  with the goals around its `|`.
- **A constraint's typed variable is tested after the goal that gives it a value**: over `fact
  pl("s")`, `no ?x: pl(?x: Int64), q(?x)` holds, for `"s"` is no `Int64`. Its type with an argument
  left out, `?x: List`, proves no `List[Int64]`: `pl(?x: List), q(?x)` at such a column is refused,
  and the message says to write the argument.
- **A variable at a type that provides no `fill`** waits for a value: one at a constructor's own
  type, `rule p(?x: Buf.buf[Int64]) :- true`. So the query `p(?x)` has a conditional answer.
- **A construction with a variable in the head of a provider's rule** is tested at the type of the
  column, where the sort writes its `fill` rules: `rule mk(pair(red, ?b)) :- true` for `rule mk(?x:
  T)` gives `pair(red, green)`, as `rule mk(?p: Pair) :- ?p <=> pair(red, ?b)` does.
- **A value of a sort that writes its `fill` rules, at a type with no test** (077.1 §7): the load
  runs the goals of the `fill` rule that are no `fill` goals. `two(lo: inc, hi: inc)` at
  `Two[(Int64) -> Int64]` is refused, and `two(lo: inc, hi: dec)` loads.
- **A side of `a | b`** gets a `fill` goal for a variable only if that side gives it a type: in
  `(box(v: ?c), …) | (same(?c), …)` the second side gives none.
- **An equation** gets `fill` goals for its guard and no `narrow`: its typed variables are tested
  where it is matched.
- **An operation that reads a rule** makes a query of it, and a constraint is read as a query; both
  get the `fill` goals of a query.

## What waits for it

- The tests listed in `docs/measurements/060-rewrite/s32-count/waits.md`; `waits.txt` names the 63. They pass when 4a to 4d are on.
- `rule s(?l: List[Symbol]) :- HS(l: ?l)` over a typed fact has no answer today, and has one after 4d.
- `!(forall(?x), nat(?x) -: nat(s(?x)))` holds today, for the test in front of the body refuses the
  constant that stands for `?x`. After 4d the forall holds.
- A sealed load's goal on a relation whose rules wrote no types is asked at none. A rule with a type
  that a later load adds is kept from it by the test in front of the body alone. 4d has to keep it.

## Not decided in it

A part that an operation's own equation leaves open. `rule value(?l: List[Int64]) :- firstOf(?l, 9) =
9`, where `firstOf` gives the head of a list and 9 for `nil`, is solved by the arms of `firstOf`:
`value(?l)` answers a list with the head 9 and any tail, and `nil`, both unconditional. The first is
true for every tail. A rule that writes the same, `?l <=> cons(9, ?t)`, lists the tails.

Which `fill` goal runs first. `append(?a, [3]) === append(tailOf(?c), [3])` ends where `?c`, a colour,
gets its values first, and does not end where the list `?a` does.

A variable that no answer holds (060 §10, item 6): `hasList()` answers `true` once for each list, as
today.
