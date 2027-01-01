# Proposal 060, stage S2: the build plan

2026-12-30. The ticket is `WI-20261221-KRBX3`. The design is proposal 060, §4 to §6. The count of stage S1
is in `docs/measurements/060-rewrite/s1-count/README.md`.

## What the stage does

1. The load chooses, for each goal on a relation, the rules that apply to it (§4), and refuses a goal
   where the choice is not known at load.
2. The head of every rule and fact is stored as one term with its column types, and a goal is asked
   with its argument types (§6). The search finds the rules of a goal by that term.

The test in front of a rule's body stays until S4. So no answer of a program that still loads moves
in this stage.

## Steps

| step | what is built | how it is checked |
|---|---|---|
| 2a | the choice, made after a rule or a query is typed, from the argument types that the typing already writes on each goal, and compared with the types that the rule heads write | behind a switch, the search compares the choice with the test in front of the body: a rule left out must be one whose test fails |
| 2b | the refusals of §4: a wider type; a type parameter of the goal's own rule; a new variable at rules of different types; no type, where the rules write different types | the examples of §4, each with its control |
| 2c | the head as one term, for rules and for facts; it replaces the type kept beside the fact's term | no verdict and no answer moves: the full suite, and the two other load recipes |
| 2d | the search asks with the argument types; the choice of 2a is read from the term | the number of rules opened for a goal, over a relation with rules at two types |

2a and 2b come before 2c, because they change what loads, and 2c changes only how it is stored.

A goal with an argument that nothing proves still loads in S2 where all the rules write one type at
that column. S3.2 refuses it.

## Built

All four steps.

- The head of every rule and fact is stored as the one term of 060 §6, and the search tree files that
  term. No type is kept beside it. A fact of a relation whose facts are at several types has the type
  of each column there too, in place of a list of the relation's open type arguments.
- The head as the program wrote it, `p(?x, ?y)`, is kept with the term, because most readers of a head
  ask for it. It is made from the same parts at the same moment, and cannot be changed alone.
- A fact that the loader makes itself, such as a sort's description, has `?` at each column. An
  entity's fact written in a program has its field types.
- A goal is asked at the types of the rules that the load chose, and the search opens those rules
  alone. Over `rule p(?x: Int64, …)` and `rule p(?x: String, …)`, the goal `p(5, ?y)` opens one rule,
  and `p(true, ?y)` none.
- Two rules of different types may both apply: a `Square` at rules that write `Figure` and `Square`. The
  goal is then asked at each of the two.
- Answers that moved, each at a rule that does not take the argument's type: a function value or `[]`
  that the test in front of the body let through, or left as a conditional answer. `viaInts([], ?k)`
  over the two list rules below answers `"ints"` alone.
- A relation whose rules all write the same types is stored and asked as before. So is a goal that the
  host program asks without its being typed: it reaches every rule.
- A rule that a later load adds: an earlier rule that calls the relation is typed again, and calls the
  new rule where it applies. Where the earlier rule is not typed again, for it was built with its
  providers or its load is sealed, the later load is refused. The library, the examples and
  `anthill-todo` have no relation whose rules write different types (counted 2026-12-30).

- A type argument that the goal writes fixes the column's type before the rules are compared:
  `tag[T = Int64](?x)`, `Box[Int64].twin(?x)`. So does another argument: over `rule same[A](?x: A, ?y:
  A)` and `rule same(?x: Int64, ?y: Int64)`, the goal `same(5, ?y)` finds `Int64` in both.
- "New" is read in the order of the text: a goal after this one, and the other side of `|`, give the
  variable no type here.
- An operation's name is a function at its signature. A lambda written at a column where the rules
  write different types has no type there, and is refused.

Tests: `wi_krbx3_choice_at_load_test`; ten older tests had such goals.

## For later stages

- What S3.2 refuses is counted in `docs/measurements/060-rewrite/s32-count/README.md`.
- The step after S2, in which the library, the examples and the tests write their types, is in
  `docs/measurements/060-rewrite/types-step/README.md`, with the tests that S3.2 has to change by hand.
- For S4: `rule s(?l: List[Symbol]) :- HS(l: ?l)` loses the value of a typed fact, by the test in front of
  the body (`types-step/list-of-symbols.anthill`). It has an answer when that test goes.
  Two test rules wait for it with no type written: `subject_row` and `subject_ops` of `wi_gmg6n_metadata_slot_drift_test`.
- For S4, when the test in front of the body goes: a sealed load's goal on a relation whose rules
  wrote no types is asked at none, and a rule with a type that a later load adds is kept from it by
  that test alone.
- For S4: a rule that an operation reads gets the `fill` goal of a query at the end of the reading
  (decision 55 of `060-rewrite.md`). `Pair[T = Colour].counted.takeN(9).length()` of
  `wi_v69ps_s3b6p_implicit_domain_test` is `3` with it, from an operation, and stays so.

## Decided in this stage

- **A new variable at a column where one rule writes a type and another writes none is refused at
  load** (2026-12-30; 060 §4). Over `rule u(?x: Colour) :- true` and `rule u(?x) :-
  palette(?x)`, the query `u(?x)` is refused, and `u(red)` loads: both rules apply. The variable has
  no one type, as where two rules write different types (§4). Not taken: the variable has no type and
  the query loads; the answers of the typed rule would then have no value. Program:
  `docs/measurements/060-rewrite/mixed-column.anthill`.

- **A rule at `List[String]` does not apply to an argument of type `List[Int64]`** (2026-12-30), though
  `[]` is a value of both. Two types with one sort and different type arguments do not match, as §6
  says. The same holds of `Option` and `none`. So over `rule l(?l: List[Int64], ?k)` and `rule l(?l:
  List[String], ?k)`, a goal at a `List[Int64]` calls the first rule alone, for `[]` too. The goal `l([], ?k)`, with `[]` written in it, calls both: that `[]` has no element
  type. Not taken: the load refuses the goal, for it cannot tell; a relation with these two rules
  could then not be called with a typed list. Program:
  `docs/measurements/060-rewrite/list-element-types.anthill`.
- **The two inner parts of the head term are `anthill.kernel.HeadTypes` and
  `anthill.kernel.HeadArgs`** (2026-12-30; 060 §6): the head of `rule p(?x: Int64, ?y: String)` is
  `TypedHead(p, HeadTypes(Int64, String), HeadArgs(?x, ?y))`.
