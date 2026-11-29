## Attributes

- id: WI-20261129-EFDJ6-a-query-does-not-fire-a-simp
- created: 2026-11-29T20:06:41Z

- status: Open
- status_agent: user
- status_at: 2026-11-29T20:06:41Z

- acceptance: cargo-test, scaland-sbt-test

## Description

a query does not fire a `@[simp]` defining equation: over `g(?a) <=> QI(n: seven) @[simp]`, the query `?x <=> g(1)` answers only conditionally, with the residual `unify(?x, g(1))`, where the same goal in a rule body fires the equation, and the query `g(1) = QI(n: 7)` fails, definitely
WHO NEEDS IT. A query that asks for the value of an operation a `@[simp]` equation defines, or hands such a call to a relation: `anthill query`, and a goal built by `query_pattern_term`. A query evaluates the operands of a comparison as a rule body does (kernel-language §6.6, WI-20261127-ZMT3F).
WHAT HAPPENS. MEASURED 2026-11-29 with the CLI on 62973762d and on the WI-20261128-XFD17 tree, the same on both, over `sort K { const seven: Int64 = 7 }`, `import …K.{seven}`, `entity QI(n: Int64)`, `operation g(a: Int64) -> QI`, `rule ri: g(?a) <=> QI(n: seven) @[simp]`, `operation h(a: Int64) -> QI = g(a)` and `fact heldi(q: QI(n: seven))`. Each row: the query | the same goal in a rule body.
  `?x <=> g(1)`: conditional, residual `unify(?x, g(1))` | `QI(n: seven)`, the equation fired (the name, not 7, is WI-20261126-GSTYS's)
  `heldi(q: g(1))`: conditional, residual `heldi(q: g(1))` | no solutions (GSTYS)
  `g(1) = QI(n: 7)`: no solutions, definite | no solutions (GSTYS)
  CONTROL `?x <=> h(1)`, through an operation body: `QI(n: 7)` | `QI(n: 7)`
WHY IT MATTERS. One goal answers by where it is asked: a query leaves the call unreduced where a rule body runs the equation, and a comparison over the unreduced call fails with nothing said, a definite wrong answer where 068 §2.2 has an UNREDUCED operand give UNREDUCED.
WHAT IS ASKED. A query fires a `@[simp]` defining equation wherever the same goal in a rule body does. What the fired replacement binds is GSTYS's; this ticket is that it fires. Scaland fires no `@[simp]` equation, so has nothing to port.
DONE WHEN. Rows driving each query beside its rule-body twin give the same answers, for `?x <=> g(1)`, `heldi(q: g(1))` and `g(1) = QI(n: 7)`; the `?x <=> h(1)` control unmoved; each row's back-out measured at its site.

