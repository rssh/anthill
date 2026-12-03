## Attributes

- id: WI-20261203-KGJJV-persistentmap-has-no-data
- created: 2026-12-03T10:47:37Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:47:37Z

- acceptance: cargo-test

- depends_on: WI-20261015-01QWM-library-proposal-001-map-phase

- tags: library-001-map

## Description

`PersistentMap` HAS NO DATA SPELLING: a value of it is a host handle, which no term can hold, so a map in a fact or a decoded one is a call chain (`Map.put(Map.empty[K = …, V = …](), k, v)`, WI-20261129-ZY2BQ) that does not run — decided with the user 2026-12-03 to replace it with data that is the value (docs/design/stored-collection-values.md §3.2, decisions B and C).

MEASURED on dd8189749: a decoded map handed to an operation by a host call is refused, 'TypeMismatch { expected: "Map", got: "Term" }'; a decoded set over it (`HashSet`) meets 'field_access: entity has no field m'.

WORK. A constructor of `PersistentMap` (today's `Map` after library/001 phase 3) over its canonical entries — each key once, sorted by key — which is data, not a call; its host operations accept it as a value, building the `imbl` body on first use (and may keep it), as from a handle; writing a running map into a term writes its entries. `HashSet`'s stored form is `hashSet(m: <that>)`, its operations inheriting the acceptance. Source writes a stored map with the constructor (decision C).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): a map written with the constructor in a fact and in an operation body answers `get` / `contains` / `size` / `=` as the running map with the same entries does, through an operation body, a host call and a rule body; two entry orders of one map are one term; a `HashSet` over it answers `Set.contains` and `=`. CONTROLS: a map built by `empty` / `with` in an operation body unchanged.

