# Proposal 060, stage S1: what the new rules refuse, counted

2026-12-30, over ed1a9a7f8 with WI-20261105-MP9C8 in the tree. The counter is `count.patch`; it changes no
verdict (the full suite ran with it on: 14 171 passed, 0 failed). `sum.py` reads its output.
`known.anthill` holds the examples of the proposal, whose answers are known; the counter gives them.

Counted: rules and facts with a body that load today. Not counted: equations, the rules the load
makes (`SortDomain`, induction), files the load refuses today, and queries, which the counter does
not see. A rule that stands in two tests with the same text is counted once in the table of
rules, and for both tests in the table of tests.

## Rules

| | rules | (a) passes its own untyped column | (b) passes a value with no proof from a goal | (c) operation with a new variable | dot on a variable with no proof | refused by any of these |
|---|---|---|---|---|---|---|
| standard library | 43 | 10 | 4 | 0 | 0 | 10 |
| `classic-mini` | 8 | 2 | 1 | 0 | 0 | 2 |
| `github-todo` | 8 | 8 | 5 | 0 | 0 | 8 |
| `sql-store` | 7 | 6 | 7 | 0 | 0 | 7 |
| `guardians/lib` | 16 | 4 | 0 | 0 | 0 | 4 |
| `webots-modelling/lf1` | 35 | 24 | 20 | 19 | 1 | 29 |
| `anthill-todo` | 11 | 10 | 5 | 0 | 0 | 10 |
| tests | 8 883 | 2 398 | 261 | 295 | 48 | 2 767 |

Left out of (a) and (b): a position typed `Term`, and the argument of a constructor at its type
parameter (`[?p]`), where the value that is built has no proof either.

Today's load finds a type for the variable at every such place in the library and the examples, and
at 3 106 of 3 548 places in the tests. So the type to write is mostly known.

## Tests

4 327 tests in 781 files load a rule with a body. 2 053 of them, in 469 files, have a refused one:

| cause | tests | files |
|---|---|---|
| (a) without the next line | 1 376 | 385 |
| (a) at an operation's result, `rule r(?n) :- f(3, ?n)` | 713 | 119 |
| (b) | 220 | 65 |
| (c) `?x = …` with a new variable | 67 | 23 |
| (c) another operation | 178 | 40 |
| (d) the choice of a rule not known at load | 7 | 3 |
| (e) no rule applies | 21 | 9 |

500 tests have only the second cause.

## The other questions

- (b), a written check stands in the body: 17 places in the tests, none elsewhere.
- (d) and (e): none in the library and the examples. In the tests, the counter also reports a value
  passed to a column of `NodeOccurrence`, which is quoted and not refused; those are left out. The
  counter cannot type a lambda or a function name, so it says "open type" there, 65 places; they are
  not refusals and are left out.
- (f), goals that take today a type found in another rule's body: 23 in the library; 3 097 goals of
  the tests at a relation of rules or facts.
- (g), rules that get a `fill` goal at the end: 15 in the library, 51 in the examples and
  `anthill-todo`, 1 024 in the tests. Cuts: none in the library and the examples; 17 in the tests,
  16 of them with a `fill` goal in front.
- (h), types at which a value is narrowed: `Set` at 4 places and `Map` at 1, all in tests; `Stream` at
  none.

## `=` with a new variable

19 rules of `lf1` give a new variable to an operation, mostly in `?dx = ?p1.position.x - …`. `=` is
an operation, so §3 refuses it. In `new-variable.anthill`, the query `boundEq(1.0, 2.0, 0.5)` has a
conditional answer today, and `boundUnify(1.0, 2.0, 0.5)`, written with `<=>`, answers `true`. A copy of
`lf1` with `<=>` on 28 such lines loads, and its 14 proofs pass.

`<=>` does not help where the operation is a comparison: `lower_violation` writes `?d_prev <=
?d_high_bound` with `?d_prev` in no head and in no earlier goal. The prover reads such a variable as any
number.
The repair is a typed variable of the head: `rule lower_violation(?d_next: Float, ?d_prev: Float,
?step: Float)`. Tried in the copy on `lower_violation` and `upper_violation`: the 14 proofs pass, and
the counter reports only `?delta` there, which needs a type in the head of `step_distance_bound`.
