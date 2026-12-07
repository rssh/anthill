## Attributes

- id: WI-20261207-50795-a-clause-s-typing-reads-its
- created: 2026-12-07T13:55:49Z

- status: Open
- status_agent: user
- status_at: 2026-12-07T13:55:49Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing, proposal-060.1

## Description

A CLAUSE'S TYPING READS ITS RELATION GOALS IN ORDER, so a conjunction is not commutative for typing: a variable a spec's column fixes first is refused at a later goal's provider column, where the other order loads (found by 077 S3.5c item 6, WI-20261127-DAPCN; filing agreed with the user 2026-12-07). MEASURED on the item 6 working tree, over `sort Sp` (a spec, `Car provides Sp`), `rule dflted(?s, ?x) :- Sp.dflt(?s, ?x)` and `fact carSrc(car(n: 1))`: `rule concreteFirst(?r) :- carSrc(?s), dflted(?s, ?r)` loads and answers 43; `rule abstractFirst(?r) :- dflted(?s, ?r), carSrc(?s)` is refused, 'type mismatch in carSrc._1 (rule-column): expected Car, got Sp'; `rule abstractCall(?r) :- Sp.dflt(?s, ?r), carSrc(?s)` is refused alike; `rule late(?r) :- Sp.dflt(?s, ?r), ?s <=> car(n: 1)` loads, a `<=>`'s sides being compared after the goals (`LatePosition::EqualitySides`). The first goal's column fixes `?s` at `Sp` (`typing::rule_constraints::settle_late_positions`, the `RuleGoal` arm, each goal met with its columns on a trial and committed in turn), and the later `Car` column cannot widen it back; `fits_once_parameters_vary` varies only the clause's parameters. Since item 6 a query is typed as a rule body is, so the query `dflted(?s, ?r), carSrc(?s), dflted(?s, ?r)` is refused the same way, where it answered 43 before item 6 (`wi_cbrd2_no_typed_caller_test::a_query_variable_at_a_column_that_holds_instances_is_refused` asserts both orders, citing this ticket). ASKED: a variable met at a spec's column and at a provider's column is at the provider whichever goal is read first, as `<=>` already gives it; both rule orders above load and answer 43, and so do both query orders; a variable met at two unrelated concrete columns (`Car` and `Van`) stays refused in either order; the row above asserts one answer in both orders.

