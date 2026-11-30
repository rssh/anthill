## Attributes

- id: WI-20261130-NM5PG-the-member-rule-cannot-read-a
- created: 2026-11-30T15:25:14Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T15:25:14Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

THE MEMBER RULE CANNOT READ A SPEC'S PROJECTION AT A PARAMETERIZED PROVIDER'S BINDING. With `Wrap provides Storage[C = Wrap, Val = T]`, `sort Sp { sort P = ?  requires Storage[C = P]  operation op(s: Self, x: P.Val) -> P.Val }` and `sort Car { sort X = ?  entity car(w: Wrap[T = X])  provides Sp[P = Wrap[T = X]]  operation op(s: Self, x: X) -> X = x }` is refused at load "'Car' provides 'Sp' but its own member 'op' does not fit 'Sp.op': parameter 2 (`x: X`) takes less than the spec's … the spec's `Wrap[T = X].Val` admits arguments the member's `?X` does not" — though `Val` at `Wrap[T = X]` is `X` — while the concrete twin `provides Sp[P = Wrap[T = Int64]]` with `op(s: Self, x: Int64) -> Int64` loads and `Sp.op(car(w: mkw()), 5)` runs to 5. MEASURED on the WI-20261104-G36KK tree (found by its review; refused on a build of 2026-11-27 too). The member rule reads the spec side at the provision's bindings through the requirement's goal (`ProjectionReader::at_provision`, typing/signature.rs, to `goal_member`), where the provider's own parameter is still the sort-parameter symbol `X`, which reads as no type, so the spec side stays the neutral `Wrap[T = X].Val`. EXPECTED: the spec side read at the provision's own parameters as the rigids the member side is checked at, so `P.Val` there is `X` and the member fits; a member typing `x: Int64` behind it is still refused. ACCEPTANCE: rows; back-outs measured; full gate green.

