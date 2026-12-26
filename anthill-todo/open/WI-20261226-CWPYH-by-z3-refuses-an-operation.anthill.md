## Attributes

- id: WI-20261226-CWPYH-by-z3-refuses-an-operation
- created: 2026-12-26T10:27:26Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:26Z

- acceptance: cargo-test

## Description

`by z3` REFUSES AN OPERATION WHOSE `if` RETURNS WHOLE VALUES, or whose result is an `Option` — the two most ordinary ways to write "do it or refuse". Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED, over `entity Acc(cents: Int64)` and the rule "zero or more before, so zero or more after":
  = if a.cents >= n then Acc(cents: a.cents - n) else a                  "v0: unhandled arithmetic op 'Acc'"
  = if a.cents >= n then some(Acc(cents: a.cents - n)) else none()       "v0: unhandled arithmetic op 'anthill.prelude.Option.some'"
  = Acc(cents: if a.cents >= n then a.cents - n else a.cents)            proves (the control)
The first and the third are the same function.

WHY. The message comes from smt-gen's term emitter (`anthill-smt-gen/src/lib.rs`), which meets a constructor where it expects a number. Only an `if` between scalars is lowered.

PROPOSED. For one constructor on both sides, push the `if` to the fields: `if c then C(x) else C(y)` is `C(if c then x else y)`, and a branch that is a variable of an entity type is read by its fields. For several constructors (`some` / `none`) either split the proof by branch, or use an SMT datatype. WI-20261013-PR8SP is near this ground.

The message is worth fixing whatever is decided: a constructor is no "arithmetic op".

ACCEPTANCE. The first form proves, and gives a counterexample with the check removed. The `Option` form proves for a rule that takes the result as `some(?x)`.

