## Attributes

- id: WI-20261226-NRG0D-does-not-work-in-a-rule-that
- created: 2026-12-26T10:27:32Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:32Z

- acceptance: cargo-test

## Description

`!=` DOES NOT WORK IN A RULE THAT Z3 PROVES, and neither does `not (… = …)`; three spellings give three unrelated messages. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED, each with `proof r by z3(logic: "LIA") end` over `Int64`:
  rule r: ?a >= 0, ?a != 0 -: ?a > 0          "rule call arity mismatch for 'anthill.prelude.PartialEq.neq': the call has 2 argument(s), and its clauses have 3"
  rule r: ?a >= 0, not(?a = 0) -: ?a > 0      "v0: unhandled body goal functor 'anthill.kernel.not'"
  rule r: ?a > 0 -: ?a != 0                   refused at load: "operation 'anthill.prelude.PartialEq.neq' has BOTH a body and 1 hand-written clause at its own arity"
`neq(?a, 0)` in a body answers as `!=` does. `=`, `<`, `<=`, `>`, `>=` all work.

WHY. `PartialEq.eq` has a row in smt-gen's table of built-ins and `neq` has none. `neq` is an operation with a body, `Bool.not(eq(a, b))`, so its call is read as a call of a rule, whose clauses have one more argument (presumably the result). In a conclusion, `?a != 0` is read as a new clause that defines `neq`.

PROPOSED. A row for `neq`, at the carriers where `eq` has one. `not` over a comparison the solver knows becomes `(not …)`; over anything else it stays refused, since `not` there is negation as failure. For the conclusion: a labelled rule with `-:` states a claim and does not define `neq`; if it stays refused, the message should say what to write.

ACCEPTANCE. The first two rules prove; `?a >= 0 -: ?a > 0` still gives a counterexample. The third proves, or is refused with a message about claims.

