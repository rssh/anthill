## Attributes

- id: WI-20261226-FHCQB-by-z3-cannot-look-inside-an
- created: 2026-12-26T10:27:12Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:12Z

- acceptance: cargo-test

## Description

`by z3` CANNOT LOOK INSIDE AN OPERATION THAT HAS ANY `requires`, and the message does not say why. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED:
  operation take(a: Acc, n: Int64) -> Acc requires n >= 0 = Acc(cents: a.cents - n)
  rule r: ?before >= ?n, take(Acc(cents: ?before), ?n, ?x), ?after = ?x.cents -: ?after >= 0
  proof r by z3(logic: "LIA") end
"error: S.r: v0: unhandled body goal functor 'S.take'". Control: without `requires n >= 0` it proves.

WHY. `kb/body_specialize.rs` `defining_equations` declines when `info.requires` is not empty, silently and on purpose: "a `requires` body owes a dictionary this increment cannot thread as an equation antecedent". That is the reason for `requires Ord[T]`. `n >= 0` owes no dictionary; it is a condition on values, kept in the same list. smt-gen then meets a call with no clauses and reports the functor.

TWO PARTS.
1. The message. Say that the operation was not unfolded and which reason applies: it has a `requires`, it has effects, or it has no body.
2. Value preconditions. An operation whose `requires` are all conditions on values can be unfolded. TO DECIDE: the equation holds only where the precondition holds, so either the proof must also establish the precondition at the call, or the equation is given to the solver under it. Dropping it silently would be wrong.

ACCEPTANCE. The rule above proves. A rule that calls `take` where `n >= 0` does not follow is not proved by ignoring that. The three declined cases each name their reason.

