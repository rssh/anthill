## Attributes

- id: WI-20261229-S2CM9-a-value-in-a-contract-s-goal
- created: 2026-12-29T14:50:23Z

- status: Open
- status_agent: user
- status_at: 2026-12-29T14:50:23Z

- acceptance: cargo-test

- tags: rustland

## Description

A VALUE IN A CONTRACT'S GOAL THAT NEEDS `some(…)` WRITTEN AROUND IT IS STORED WITHOUT IT AND WITHOUT A MESSAGE, where only another goal of the contract fixes the type.

PROGRAM. `sort Bx[E] entity bx(v: Option[T = E]) end`, `operation opt(n: Int64) -> Option[T = String] = some("x")`, `operation sameb[A](a: A, b: A) -> Bool = true`, `rule rel2(?b: Bx[E = Option[T = String]]) :- ?b = bx(v: some(some("x")))`, `operation q(n: Int64) -> Int64 requires rel2(?k), sameb(?k, bx(v: opt(1))) = 1`.

`rel2` puts `?k` at `Bx[E = Option[T = String]]`, `sameb` puts `bx(v: opt(1))` at the same type, and there the field is an option of an option: `opt(1)` is what the field's option holds, and needs `some(…)` around it.

MEASURED 2026-12-29 with the anthill CLI on 272f2047b: `q` loads, `opt(1)` is stored bare, and nothing is said. CONTROL: with `k` a parameter of that type, `operation q(k: Bx[E = Option[T = String]]) requires sameb(k, bx(v: opt(1)))`, it is refused, "write `some(…)` around it where the field holds options".

CAUSE: the check types each goal of a contract alone (`refuse_payloads_in_a_stored_goal` in kb/typing/op_bodies.rs, whose doc says so), so a type that one goal gives to a variable of another is not known.

WANTED. The goals of one contract are typed together, as the goals of a rule's body are, and the program is refused as the control is.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): the program is refused with the control's message, with the two goals in either order; written `bx(v: some(opt(1)))` it loads. CONTROLS: the typed parameter's refusal as before; a contract whose goals leave the type open loads or is refused as it is now.

