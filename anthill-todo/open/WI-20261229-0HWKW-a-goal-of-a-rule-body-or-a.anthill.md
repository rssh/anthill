## Attributes

- id: WI-20261229-0HWKW-a-goal-of-a-rule-body-or-a
- created: 2026-12-29T14:50:11Z

- status: Open
- status_agent: user
- status_at: 2026-12-29T14:50:11Z

- acceptance: cargo-test

- tags: rustland

## Description

A GOAL OF A RULE BODY OR A QUERY FINDS NO FACT THAT HOLDS `none()` OR `[]` AT A FIELD TYPED BY A TYPE PARAMETER, though the goal is the fact word for word, and nothing is reported.

PROGRAM. `sort Bag[T] entity bag(id: Int64, v: T) end`, `fact bag(id: 1, v: none())`, `rule found(1) :- bag(id: 1, v: none())`.

MEASURED 2026-12-29 with the anthill CLI on 272f2047b. No solutions: that rule; the same with `[]`; the same with `some(none())`; the query `Bag.bag(id: 1, v: none())`; the goal with its type written, `Bag[T = Option[T = String]].bag(id: 1, v: none())` and `… v: ?v)`; and `two(id: 2, v: none(), w: some("x"))` over `sort Two[T, U]`, where one open field hides the whole fact. Found: `5`, `some("x")` and `[2]` in the same field; `none()` in a field declared `Option[T = String]`; and the same goal in a contract, `requires bag(id: n, v: none())`, which a call at 1 meets and a call at 2 does not. A bracket on the fact, `fact Bag[T = Option[T = String]].bag(…)`, is refused, so the author has no way to write its type.

CAUSE, by reading: a goal over facts selects them by their type (proposal 060.1 §9). The type of a stored `none()` or `[]` leaves its element open, and the fact is filed under a key that no goal's key equals (`constructor_value_type` in kb/typing/value_type.rs, `entity_fact_key` in kb/typing/fact_goals.rs).

TO DECIDE WITH THE USER: what the type of such a fact is. Either the fact is one of every type its open part can be, and a goal at any of them finds it; or a fact whose type nothing fixes is refused at load, as a goal whose type nothing fixes is, and the fact may write its type. What it does now, a fact that loads and that no goal finds, is neither.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; each row resolves the goal): the programs above answer as decided, in a rule body and in a query. CONTROLS: the found rows as before; a goal at another type, `Bag[T = Int64].bag(id: 1, v: ?v)`, does not find the fact.

