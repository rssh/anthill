## Attributes

- id: WI-20261226-4SPY7-a-conclusion-that-compares-a
- created: 2026-12-26T10:27:39Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:39Z

- acceptance: cargo-test

## Description

A CONCLUSION THAT COMPARES A FIELD IS REFUSED BY THE TYPER: "expected Acc, got NodeOccurrence" — with `<`, `>=` and the like, though `=` works and so does the same comparison as a premise. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED, over `entity Acc(cents: Int64)` and `operation take(a: Acc, n: Int64) -> Acc`:
  rule r: ?b >= 0, take(Acc(cents: ?b), 0, ?x) -: ?x.cents >= 0      "type mismatch in take.return (op-return): expected Acc, got NodeOccurrence"
  rule r: take(Acc(cents: ?b), 1, ?x) -: ?x.cents < ?b                the same
  rule r: take(Acc(cents: ?b), 0, ?x) -: ?x.cents = ?b                loads and proves
  rule r: take(Acc(cents: ?b), 0, ?x), ?x.cents >= 0 -: ?b >= 0       loads and proves
  rule r: ?b >= 0, take(…, ?x), ?after = ?x.cents -: ?after >= 0      loads and proves (the way round it)
Without a call it is the same: `?x = Acc(cents: ?b), ?b >= 0 -: ?x.cents >= 0` gives "expected NodeOccurrence, got Acc" and a second error about `PartialEq` for `anthill.reflect.NodeOccurrence`.

WHAT IT LOOKS LIKE. In a conclusion the receiver of the field access gets the type `anthill.reflect.NodeOccurrence`, a type of the reflection interface the program never mentions, and the clash is then reported at the premise, which is correct. The cause was not traced.

WHY IT MATTERS. The page's example needs an extra line, `?after = ?account.cents`, only because of this, and the message points at the wrong place.

ACCEPTANCE. The first two rules load; the first proves, and the second proves over `Int64` as the solver reads it. A conclusion that names a field the entity does not have is still refused.

