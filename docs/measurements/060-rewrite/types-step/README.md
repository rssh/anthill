# Proposal 060: the step in which programs write their types

2026-12-31. It stands between S2 and S3 of `WI-20261221-KRBX3`. Nothing is refused by it. The rules of
S3.2 would refuse a rule that passes its own column with no type at a typed column, a typed field, or
an argument or result of an operation. So the library, the examples and the tests write that type now.

`count_060.patch` is the counter of S1 (`../s1-count/`), which now also names each column that needs a
type and the type that today's load finds. `need.py` prints its result for the library and the
examples; `typ.py` writes the types into the tests.

## What is written

| | rules that S1 counted as refused | left |
|---|---|---|
| standard library | 10 of 43 | 0 |
| examples and `anthill-todo` | 60 of 85 | 5, all in `sql-store` |
| tests | 2 767 of 8 883 | about 1 800, see below |

- **A pattern in a rule head has no place for a type.** It moves into the body: `rule
  all_deps_satisfied_rest(?deps: List[String]) :- ?deps <=> nil()`.
- **The five rules of `sql-store`** read facts of a relation that declares no type (`audit_db(…)`).
  They need `narrow` (S3.1), or an entity for the relation.
- **`lf1`** also writes `<=>` where a rule computes a new variable, and the variables that only a
  comparison has are columns of the rule head. S3.2 refuses the older forms.
- **The prover** asked a column's type before the rule's body gave the column its value, so a column at a
  record (`?p1: Pose`) was refused. It asks after the body now.

## The tests that keep their rules without types

They change with S3.2, by hand:

- files that test such rules, or a type that the load finds by itself (`typ.py`, `SUBJ` and `WORDS`);
- a rule for whose column the load finds no type, a relation some of whose rules would stay without one,
  and a rule whose text the test builds from pieces;
- **tests of a goal that waits for a variable with no value.** With a type, the variable gets the values
  of its type, and the goal does not wait. Over `sort C entity red entity green`, `rule tagr(?c) :-
  C.tag(?c) = 1` gives one conditional answer, and `rule tagr(?c: C)` gives an answer for each colour that
  holds. At a list the search has no end. Files: `wi_2hx69`, `wi_p1tpe`, `wi_k4jgc`, `wi_vpewk`,
  `wi_0qv5a`, `wi_4kxpd`, `wi_g8e02`, one rule of `push_choice_test` and one of `wi879`.

## What was checked beyond the results of the tests

- Every load error of every test, before and after the types were written: no test has a new one. So no
  test that expects a refusal passes because of a type name that the program does not import. In three
  tests an error about a column with no type went away.
- The documents that `anthill prove` sends to z3 for `lf1`: the same but for names of variables, and the
  follower's offset, which is a named value now. With the offset -0.4 `safety_min_distance` has a
  counterexample.

## Found on the way

`list-of-symbols.anthill`: over `entity HS(l: List[Symbol])` and `fact HS(l: [Thing])`, `rule s(?l:
List[Symbol]) :- HS(l: ?l)` has no answer; `rule s(?l) :- HS(l: ?l)` has one. The same holds of
`List[Term]` and `Option[Symbol]`, and not of `?s: Symbol`. The test in front of the rule's body refuses
the value. It is older than S2. S4 removes that test, so this program is a test of S4.
