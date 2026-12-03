## Attributes

- id: WI-20261203-5AZ6W-a-mutablemap-has-no-stored
- created: 2026-12-03T10:48:23Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:48:23Z

- acceptance: cargo-test

- depends_on: WI-20261015-WTX15-library-proposal-001-map-phase, WI-20261203-B7W00-the-value-codec-stores-a

- tags: library-001-map

## Description

A `MutableMap` HAS NO STORED FORM: a value of it is an arena handle with reference semantics — decided with the user 2026-12-03 that it is serialized as its contents and recreated on read, and that a mutable map held in several places of one stored value is one map (docs/design/stored-collection-values.md §0, §3.3, decision E).

WORK. Encoding writes a `MutableMap`'s entries, in WI-20261203-KGJJV's spelling; reading creates a fresh map holding them, as `new()` then `setMany` builds one, with `new()`'s `Modify[result]` (proposal 027.1). One map held in several places of one stored value: the first place holds the contents, later places refer to it by an id the document mints, and a read creates one map per id. No identity is looked up outside the document, and each read creates fresh maps; a durable identifier is the program's own data (library/005).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): a mutable map read back has the stored entries and is not the stored map (a `set` on one does not reach the other); one map held in two fields of one stored value is one map after the read (a `set` through one field is seen through the other), and two maps with equal contents stay two; two reads of one document give unrelated maps. CONTROLS: a persistent map's round trip unchanged (WI-20261203-B7W00's rows).

