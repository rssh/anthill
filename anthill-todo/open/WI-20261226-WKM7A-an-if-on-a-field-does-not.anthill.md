## Attributes

- id: WI-20261226-WKM7A-an-if-on-a-field-does-not
- created: 2026-12-26T10:27:06Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:06Z

- acceptance: cargo-test

## Description

AN `if` ON A FIELD DOES NOT SATISFY A `requires` ON THE SAME FIELD — the check that makes the call safe is written, and the call is still refused. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED:
  entity Acc(cents: Int64)
  operation take(a: Acc, n: Int64) -> Acc requires a.cents >= n
  operation caller(a: Acc, n: Int64) -> Acc = if a.cents >= n then take(a, n) else a
Refused at load: "type mismatch in take.requires: expected precondition `gte(field_access(a, cents), n)` provable at the call site, got unsatisfied precondition".

CONTROLS, all of which load: the same with an operation in place of the field (`cents_of(a) >= n` in both places); and the field bound first, `let k = a.cents`, then `if k >= n then take(k, n)` over `take(k: Int64, n: Int64) requires k >= n`. That second `take` called as `take(a.cents, n)` under `if a.cents >= n` is refused, so it is the field access and not the entity parameter.

SUSPECTED, not confirmed: the condition and the precondition hold the field access in two different forms, so the assumed condition does not match the goal.

WHY IT MATTERS. This is the first thing a reader writes: "check the balance, then withdraw". The refusal says the check is missing when it is there.

ACCEPTANCE. `caller` loads. It is still refused with the `if` removed, with the branches swapped, and with the check on another field or another parameter.

