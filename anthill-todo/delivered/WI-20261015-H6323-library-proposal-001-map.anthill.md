## Attributes

- id: WI-20261015-H6323-library-proposal-001-map
- created: 2026-10-15T13:49:47Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-03T19:04:52Z

- acceptance: cargo-test, scaland-sbt-test

- tags: library-001-map

## Description

Library proposal 001-map, phases 1–2: declare MapReadable, the read-only map interface, and have today's Map provide it — the read half of the split into MapReadable / PersistentMap / MutableMap (docs/proposals/library/001-map.md).

WHY NOW: 001-map (Draft 2026-05-28) never had a work item. Its sibling 002 (Iterable / PersistentCollection / MutableCollection) was carried through, and 002's phase 4 (WI-364) took MutableStack as the first mutable carrier, so the map split stayed a draft. The stdlib's Map is the persistent half today (put -> Self, remove -> Self), with no mutable map.

EXPECTED (001-map §Read-only abstraction, §Why MapReadable has its own effect, §Batched access, Phase 1–2):
- stdlib/anthill/prelude/map_readable.anthill: sort MapReadable over a carrier M, K, V and its access effect E (`{}` for an in-memory carrier) with get, contains, keys, values, entries, size, getMany, and the contains law; reads return Stream[T, E] where 001-map says so.
- Map provides MapReadable (a provision, not a requires; 001-map Open Q 2), and every read goes through it.
- Value equality for the persistent map over its imbl body, as §Rust runtime backing says — first measured: what Map's eq answers today for two maps built apart with equal contents.
ROWS: a read through MapReadable on a Map value answers as Map's own read; getMany drops absent keys in input order; two maps built apart with equal contents are equal.

## Changes

### 2026-12-03T19:04:37Z — feedback — user

Delivered in bcc9b01c5. MapReadable (stdlib/anthill/prelude/map_readable.anthill): a carrier-parameter spec over M, K, V and the map's own access effect E, with get / contains / size (effects E), keys / values / entries (Stream[…, E = E]), getMany with a body over get (found entries in input order, an absent key dropped) and the contains law; Map provides it at E = {} (a provision, Open Q 2). Measured: Map's = compares entries — two maps built apart are equal. Found by the rows and fixed: a read as a rule-body goal answered nothing where it holds (bare, arity+1, generic rule body, open type), its not(…) held. The body-less goal views admit a row of the spec's own effect parameters (spec, kernel-language §5.3, approved by the user 2026-12-03); the typer's weave keeps the strict reading (a widened weave broke wi_cbrd2's instance receiver, found by the gate); the Bool view asks a dictionary-classified goal's target (this closes WI-20261203-Y8V9P). Rows: wi_h6323_map_readable_test (9; back-outs 1–4 at each site). Gate 13255 / 0 / 26; families green; scaland 816 + 51 + 1; merged with origin's 077 S2 work, anthill-core 12178 / 0 / 9. Pre-existing, reported: a head column holding a carrier-parameter spec op's result is left open (FiniteCollection.collect too); a typed head's domain test over a Map value stays a residual; a map a fact holds reads undecided (KGJJV / B7W00 / 7R2VR).

