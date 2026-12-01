## Attributes

- id: WI-20261201-5Q5N1-a-set-of-sets-is-no-literal-1
- created: 2026-12-01T01:30:56Z

- status: Open
- status_agent: user
- status_at: 2026-12-01T01:30:56Z

- acceptance: cargo-test

## Description

A SET OF SETS IS NO LITERAL: `{{1, 2}, {3}}` is refused at load, because `HashSet` provides no `Hash`, and it cannot provide one usefully yet: a `HashSet` holds a running map, which the map arena keys by nothing.

MEASURED 2026-11-30 on WI-20260926-QCJ0B's tree (delivered b9f4adb17). With `HashSet` given `provides Hash[T = HashSet[T = T]]` (its hash order-independent: the elements' hashes put into a `SortedSet[T = Int64, O = Int64]`, hashed as `SortedSet` hashes, so equal sets hash alike whatever order their maps hold the keys in; `HashSet.hash({1, 2}) = HashSet.hash({2, 1})` held), the literal loaded and `{{1, 2}, {3}} = {{3}, {2, 1}}` failed at run time: "expected Map key (a value with a structure, not a variable or a runtime handle), got Entity". `MapKey::of_value` (eval/map_arena.rs) keys every value by its structural fingerprint first and refuses one with an opaque leaf — a closure, a stream, a map, a cell — so a `hashSet(m: <Map>)` is no key even where its `Hash` and `eq` would place it. The provision was taken back out, so today the literal is refused at load by the set-literal ladder ("a set literal of `HashSet[…]` has no provider of `Set` to build it"), and `Map[K = HashSet[…]]` is refused where it is written, `HashSet` providing no `Hash`.

WHAT IT NEEDS. (1) The map arena keys a value holding a runtime handle through the `Hash` instance the map keeps and the key type's `eq`, in its buckets, rather than by a structural fingerprint it cannot take — map_arena.rs's doc already says a key `eq` reaches "is hashed through the instance into `buckets`, and found by comparing it through `eq` with the keys of its bucket alone, under the fingerprint of the first key put there": the fingerprint is the part that refuses. (2) `HashSet` provides `Hash`, order-independent as measured above (or by a host combinator), and `Eq` beside it as now. Then the ladder admits a set of `HashSet`s, and a `Map` keyed by them.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): in an operation body and in a rule body, `{{1, 2}, {3}} = {{3}, {2, 1}}` holds and `{{1, 2}} = {{1, 3}}` fails; `Set.contains({{1, 2}, {3}}, {2, 1})` holds; `HashSet.hash({1, 2}) = HashSet.hash({2, 1})`; a `Map[K = HashSet[T = Int64], V = Int64]` finds an entry put under `{1, 2}` by the key `{2, 1}`. `wi625_eval_semantic_eq_test::eval_eq_nested_set_dispatches_elementwise`, which pins the refusal today, restated to its truth. CONTROLS: a map keyed by literals, tuples and structural entities keys as before (wi_pwk0x_map_keyed_through_hash_test, map_builtins_test); a value holding a closure or a stream is still no key.

