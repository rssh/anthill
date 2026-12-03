## Attributes

- id: WI-20261203-B7W00-the-value-codec-stores-a
- created: 2026-12-03T10:48:00Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:48:00Z

- acceptance: cargo-test

- depends_on: WI-20261203-KGJJV-persistentmap-has-no-data, WI-20261118-7ZGNY-library-proposal-001-map-phase

- tags: library-001-map

## Description

THE VALUE CODEC STORES A COLLECTION AS A CALL CHAIN: `decode_value` reads a set at `Set` as its provider's `insert` / `empty` chain (WI-20261130-DYA44) and a map as `Map.put` / `Map.empty[…]` (WI-20261129-ZY2BQ, WI-20261125-SCPW9), which do not run — decided with the user 2026-12-03 to store data that is the value, and at an interface the provider's value with its type (docs/design/stored-collection-values.md §3.1, §3.4, decisions A and D).

WORK. At `Set` and at a map interface (library/001's `MapReadable` / default map): the provider's value with its type — in a term the pair `Instance(dict, value)`, in JSON the type's text beside the provider's data, names resolved in the loaded program, so an ordering (`O = Descending`) and a provider are restored by name. A tree provider (`SortedSet`, `SortedMap`) stored as its tree, as built; rebuilt from its ascending elements only where one term per value is wanted. A host-implemented provider as WI-20261203-KGJJV's entries. The three chain forms retired, reader and writer, with `CollectionOrder::AsBuilt` kept only where a spelling is not canonical.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): `decode_τ(encode_τ(x)) = x` by τ's `=`, the result a value of τ whose operations run — at `Set[T = Int64]` for a `HashSet` and a `SortedSet[O = Descending]` (the ordering kept), at a map interface for a hash map and a `SortedMap`, and at each provider's own type; a type naming a sort the program lacks is refused, naming it; `wi_scpw9_set_map_spec_values_test`'s set and map rows restated. CONTROLS: List, Option, tuple and entity spellings unchanged.

