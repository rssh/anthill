## Attributes

- id: WI-20261201-XWFKK-a-query-s-map-operation-over-a
- created: 2026-12-01T09:54:13Z

- status: Open
- status_agent: user
- status_at: 2026-12-01T09:54:13Z

- acceptance: cargo-test

## Description

A QUERY'S MAP OPERATION OVER A BOUND VARIABLE ANSWERS AS IF THE MAP WERE EMPTY: in a top-level query, ?m bound to a map by an earlier goal and then Map.size(?m) answers 0, Map.contains(?m, k) false, and Map.get(?m, k) does not answer; the same goals in a rule body answer right.

MEASURED 2026-12-01, through the debug CLI, at HEAD 10c51c3f4 (a CLI built at it) and again on WI-20261129-ZY2BQ's tree, over `operation mk() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "b", 2), "a", 1)` and `rule sz(?n) :- mk() <=> ?m, Map.size(?m) <=> ?n`: the query `mk() <=> ?m & (Map.size(?m) <=> ?n)` answers ?n = 0; `mk() <=> ?m & (Map.size(?m) = 2)` answers no solutions, with no warning; `mk() <=> ?m & (Map.contains(?m, "a") <=> ?n)` answers false; `mk() <=> ?m & (Map.get(?m, "a") <=> ?n)` did not answer within 120 s. `mk() <=> ?m & (Map.keys(?m) <=> ?n)` answers ["b", "a"], `Map.size(mk()) <=> ?n` answers 2, and the rule `sz(?n)` answers 2. Over a fact's map (`zb.HoldsM(m: ?a) & (Map.size(?a) = 2)`) the query answered no solutions too. READ, not measured: the operations that misanswer are the ones with a @[simp] law over `empty` in map.anthill (`size(empty) <=> 0`, `contains(empty, ?) <=> false`, `get(empty, ?) <=> none()`, and get's `get(put(?m, ?k2, ?v), ?k) = get(?m, ?k) :- neq(?k, ?k2)`); keys has none. As if the query read ?m as the free variable it is before `mk() <=> ?m` binds it, and the law matched it.

WHY IT MATTERS. A wrong definite answer, silently: `Map.size(?m) = 2` refutes a true goal. anthill-traces runs its checks as queries over values (WI-20261129-ZY2BQ's consumer).

WHAT IS ASKED. A query's goal over a variable an earlier goal binds answers as the same goal in a rule body does: a law fires on a redex its pattern matches, never on a variable that stands for a value the law does not match.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): the four queries above answer 2, a definite yes, true and some(value: 1), through a typed query (common::query_goals + resolve) and the CLI; CONTROLS: their rule-body twins, keys, and `Map.size(Map.empty())` answering 0 by the law.

