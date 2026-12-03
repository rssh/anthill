## Attributes

- id: WI-20261203-7R2VR-a-fact-holds-a-collection-as-a
- created: 2026-12-03T10:48:08Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:48:08Z

- acceptance: cargo-test

- depends_on: WI-20261203-KGJJV-persistentmap-has-no-data

- tags: library-001-map

## Description

A FACT HOLDS A COLLECTION AS A CALL, NOT A VALUE: `fact Ints(s: HashSet.insert(HashSet.empty[T = Int64](), 2))` holds a call as data (proposal 068 §1.3), which a goal computing the call does not meet, and a fact's set at `Set` is undecided in a rule body (measured on dd8189749: `Ints(?s), Set.contains(?s, 2)`) — decided with the user 2026-12-03: a fact holds a collection as data that is its value (docs/design/stored-collection-values.md §4 'Facts', decision C).

WORK. A fact writes a stored map with WI-20261203-KGJJV's constructor and a stored set as its provider's data; decide with the user what a set literal `{…}` written in a fact holds — the default provider's data at the field's type, or the `SetLiteral` data it holds since WI-20260926-QCJ0B. A call in a fact stays a law (068 §1.3).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): a fact holding a map and one holding a set, each read in a rule body and through a host call, answer as the running values with the same contents; the set literal's row as decided. CONTROLS: a call written in a fact is still held as written (068 §1.3's rows).

