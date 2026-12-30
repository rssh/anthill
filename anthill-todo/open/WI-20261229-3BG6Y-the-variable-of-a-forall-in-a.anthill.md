## Attributes

- id: WI-20261229-3BG6Y-the-variable-of-a-forall-in-a
- created: 2026-12-29T14:50:17Z

- status: Open
- status_agent: user
- status_at: 2026-12-29T14:50:17Z

- acceptance: cargo-test

- tags: rustland

## Description

THE VARIABLE OF A `forall` IN A CONTRACT HAS NO TYPE, so a comparison over it is refused at the declaration, though the list it ranges over gives its type.

PROGRAM. `operation g(xs: List[T = Int64]) -> Int64 requires (forall ?x in xs: ?x = 1) = 1`.

MEASURED 2026-12-29 with the anthill CLI on 272f2047b; each is refused at the declaration.
(1) That program: "expected `eq(?x, 1)` to compare two values of one type, got ambiguous dispatch of `anthill.prelude.PartialEq.eq`: 130 instances provide `anthill.prelude.PartialEq`".
(2) Over `entity item(id: Int64)` and `xs: List[T = item]`, `(forall ?x in xs: ?x.id = 1)`: "cannot dispatch `.id`: the receiver's type is unresolved".
(3) The same inside a call, `(forall ?x in xs: idt(?x.id) = 1)`: as (2).
`(forall ?x in xs: ?x.id > 0)` and `?x > 0` load, because an ordering comparison is not typed at the declaration.

WANTED. The variable has the element type of the list, as it has in a rule's body, and the three load.

SEPARATE: that a `forall` precondition is not checked at the call at all is WI-20261116-3D05F. Until that is done, the programs here load and refuse no call, so the rows of the two belong together, and it is best to do them together.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): (1) to (3) load, each comparison at the member its type selects, a `Float` list among them. CONTROLS: a comparison of the variable with a value of another type is refused, naming both types; the same `forall` in a rule's body answers as before.

