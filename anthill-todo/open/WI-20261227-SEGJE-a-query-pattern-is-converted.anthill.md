## Attributes

- id: WI-20261227-SEGJE-a-query-pattern-is-converted
- created: 2026-12-27T06:07:27Z

- status: Open
- status_agent: user
- status_at: 2026-12-27T06:07:27Z

- acceptance: cargo-test

- tags: rustland

## Description

A query pattern is converted by the clause's own walk, and the query converter (`convert_query_node` and its helpers, load.rs) is deleted.

WHO NEEDS IT. Everyone who writes a query: `anthill query`, a query file, a test's pattern. A query is a rule body with no head (kernel-language §5.3, 060.1 §9 item 2), but its text is read by a second converter, about 930 code lines that copy the loader's walk by hand. Each rule the loader's walk learns is written twice or missed. The survey of 2026-12-19 found the copy; this ticket was measured before it was filed (2026-12-27, agreed with the user).

WHAT DIFFERS TODAY, MEASURED with the CLI, each the same goal as a query | in a rule body:
  `?y <=> tk.q.red`, a name that names nothing: answers `field_access(field_access(tk, q), red)` | refused, "names nothing" (WI-20261210-DNNN6)
  `?x <=> tw.g()` over `operation g(n: Int64 = 4)`: refused, "a query has no typer to fill a parameter's default" | 4
  `tw.idv(3, result: ?x)`: refused, "a query reads no `result:` column" | 3
Two more were found by this measurement and fixed on 2026-12-27, before the ticket's work: a mixed application `bag([1, 2], tag: 1)` answered as a query and not in a rule body (`pos_plan` in `convert_term_inner`), and a bare value for an `Option` field was wrapped in `some` by the clause's walk and not by the query's (`query_bare_option_value`, a helper this ticket deletes with the rest).

THE MEASUREMENT. In a scratch clone of 176d844ac, `convert_query_term_unrouted` ran both converters, the clause's through `lend_to_loader` and `build_body_atom_occurrence` with the state a rule body's goal has, over every query of 215 modules of anthill-core's suites, its unit tests, guardians, sql_store and the CLI's tests. 3,182 conversions: 2,766 the same tree; 346 another node form that the view reads the same (`TypeValue` for `Ref`, `ListLit` for an application); 24 another tree; 24 refused by the clause's walk alone; 12 by the query converter alone; 10 by both, worded otherwise; no panic. Then the clause's walk answered the queries: of about 3,630 tests, 25 failed:
  8  an ambiguous or unresolved name, refused by the walk instead of by `report_unknown_functor_name`, or in other words
  7  a const whose body is computed: a query runs after the load and evaluates it (`query_slot_const`), a clause that loads cannot
  3  the term store grows at every query (WI-20260904-J0RM4)
  2  a default left out and a `result:` label, accepted: the two rows above
  2  a refusal worded otherwise
  1  `?b.peek()` over a variable with no type, no longer refused
  1  a test that reads the tree's shape
  1  the mixed application above, fixed since
Not measured: the other crates' tests, and the converse of each `same` row, that is, queries no test writes.

STEPS.
  1. An entity's application is built as an occurrence with no term. `entity_ctor_expr` calls `convert_term` on the whole application first and reads its slots off the term, which interns it: 2 terms for `QI(n: ?n)` at every query. The query converter already builds the occurrence natively (`entity_slots::complete_named_slots::<entity_slots::Occurrence>`). This is a gain for rules on its own: the double walk ends, and `lowered_child_occurrence` with it if nothing else needs it.
  2. The clause's walk lent to a query evaluates a computed const, where a clause that loads refuses it: the two readings at `goal_const_value` / `data_slot_const_value`, by `lent_to_query`.
  3. The dot on a variable with no type is refused by the typing of a query, as `LoadError::QueryDotOnVariable` says it now.
  4. Queries take the walk, and the converter goes: `convert_query_node`, `convert_query_term_expecting` and 16 helpers. What stays is the query's own: its typed variables (`with_typed_variable_goals`), `convert_query_terms`, `convert_patterns_untyped`, the refusals.

A QUESTION FOR THE USER, before step 4: a query then accepts a call that leaves a default out, and a `result:` label, as a rule body does. Recommended yes.

NOT IN THIS TICKET. The typer's half: `route_goals` and `walk_query_goals` (typing/rule_goal_routes.rs) order the same steps `type_rule_bodies` orders for a clause. The constraint collection, the dispatch walk and the disagreement report are shared already. To be looked at when this is done.

DONE WHEN. The converter is deleted and each goal of the table above answers alike as a query and in a rule body, with DNNN6's rows if the walk gives them (else DNNN6 stays); the term store does not grow over repeated queries (the J0RM4 and N20EZ rows, unmoved); a query still evaluates a computed const (the FTP2S rows, unmoved); each test whose wording moves is listed in the commit.

