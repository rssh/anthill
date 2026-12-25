## Attributes

- id: WI-20261207-50795-a-clause-s-typing-reads-its
- created: 2026-12-07T13:55:49Z

- status: Open
- status_agent: user
- status_at: 2026-12-07T13:55:49Z

- acceptance: cargo-test, scaland-sbt-test

- depends_on: WI-20261221-KRBX3-proposal-060-rewritten-the

- tags: typing, proposal-060.1

## Description

A CLAUSE'S TYPING READS ITS RELATION GOALS IN ORDER, so a conjunction is not commutative for typing: a variable a spec's column fixes first is refused at a later goal's provider column, where the other order loads (found by 077 S3.5c item 6, WI-20261127-DAPCN; filing agreed with the user 2026-12-07). MEASURED on the item 6 working tree, over `sort Sp` (a spec, `Car provides Sp`), `rule dflted(?s, ?x) :- Sp.dflt(?s, ?x)` and `fact carSrc(car(n: 1))`: `rule concreteFirst(?r) :- carSrc(?s), dflted(?s, ?r)` loads and answers 43; `rule abstractFirst(?r) :- dflted(?s, ?r), carSrc(?s)` is refused, 'type mismatch in carSrc._1 (rule-column): expected Car, got Sp'; `rule abstractCall(?r) :- Sp.dflt(?s, ?r), carSrc(?s)` is refused alike; `rule late(?r) :- Sp.dflt(?s, ?r), ?s <=> car(n: 1)` loads, a `<=>`'s sides being compared after the goals (`LatePosition::EqualitySides`). The first goal's column fixes `?s` at `Sp` (`typing::rule_constraints::settle_late_positions`, the `RuleGoal` arm, each goal met with its columns on a trial and committed in turn), and the later `Car` column cannot widen it back; `fits_once_parameters_vary` varies only the clause's parameters. Since item 6 a query is typed as a rule body is, so the query `dflted(?s, ?r), carSrc(?s), dflted(?s, ?r)` is refused the same way, where it answered 43 before item 6 (`wi_cbrd2_no_typed_caller_test::a_query_variable_at_a_column_that_holds_instances_is_refused` asserts both orders, citing this ticket). ASKED: a variable met at a spec's column and at a provider's column is at the provider whichever goal is read first, as `<=>` already gives it; both rule orders above load and answer 43, and so do both query orders; a variable met at two unrelated concrete columns (`Car` and `Van`) stays refused in either order; the row above asserts one answer in both orders.

## Changes

### 2026-12-21T08:31:23Z — feedback — claude

REVIEWED 2026-12-21 AGAINST THE REWRITE OF PROPOSAL 060 (docs/design/060-068-ticket-review.md §3.3 and §5.2). THIS TICKET NOW WAITS ON WI-20261221-KRBX3 (agreed with the user 2026-12-21).

WHY. Its program changes under the rewrite (my reading, not run; decisions 8, 9 and 18 of docs/design/060-rewrite.md §2.1). `rule dflted(?s, ?x) :- Sp.dflt(?s, ?x)` passes its own untyped column to an operation, so it writes `?s: Sp`. `fact carSrc(car(n: 1))` has no declared type, so it proves nothing about `?s`. And the draft's rule of proof reads a body in order ("a value an earlier goal gives"). So the question asked here, whether the order of two goals may change what loads, is open in the draft: docs/design/060-rewrite.md §2.26, points 2 and 3.

MEASURED 2026-12-21 for that question (docs/measurements/060-rewrite/tickets/late.anthill, late-rule, late-then, late-fill-only, today.txt), over `fact src(5)`, `fact src("junk")` and `rule isInt(?n: Int64) :- true`. At an operation's parameter today's build refuses both orders, `src(?y), ?x <=> Int64.add(?y, 1)` and the reverse, with one message: "expected Int64, got a value of some type: `src._1` has no type its clauses share; a test narrows `y` first". At a rule's typed column both orders load and answer 5: `src(?y), isInt(?y)` and the reverse.

The question is decided in WI-20261221-KRBX3's stage S0. This ticket is then built, or closed by the answer.

### 2026-12-23T14:32:44Z — feedback — claude

2026-12-23. THE QUESTION IS DECIDED, AND THE TEXT IS APPROVED (docs/design/060-rewrite.md §2.1, decision 28; the user, 2026-12-21: "yes"; proposal 060 §3). A variable that a goal has at an untyped column has no proof, wherever that goal is written. So the order of the two goals does not change what loads: both orders are refused at load, with one message, and the program narrows the value that `carSrc` gives. This ticket asked that both orders load. It stays open until step S3.2 of WI-20261221-KRBX3 builds the rule: its two clauses are a test there, and it is delivered with that step.

