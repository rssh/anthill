## Attributes

- id: WI-20261202-MF32K-as-instance-refuses-a-map
- created: 2026-12-02T20:04:01Z

- status: Rejected
- status_agent: claude
- status_at: 2026-12-03T10:56:42Z

- acceptance: cargo-test

## Description

as_instance refuses a map chain whose `empty` names no type, so a caller that builds its values has no way to make a Map the codec accepts
WHO NEEDS IT. anthill-traces (private) generates arbitrary values of a spec's parameters and states on the carrier-neutral side (Values, as the interpreter builds them) and writes them in traces its reader reads back through decode_value. A Map[K = String, V = Int64] is drawn as its put chain: put(put(empty, "b", 2), "a", 1), each put a Value::Entity, `empty` the operation applied to nothing. Its spec values it holds through term_ser::as_instance (WI-20261129-5AZSK).
WHAT HAPPENS. Since WI-20261129-ZY2BQ (092ab0721) a stored map's chain starts from `empty[K = …, V = …]()`, the bracket node_occurrence::stored_bracket_slot builds (node_occurrence.rs:9036, pub(crate)) and Decoder::map_empty_at puts there. MEASURED 2026-12-02 through anthill-traces' test binary on 4a649977f: encode_value of the chain above at Map[K = String, V = Int64] is refused, '$: expected Map[K = String, V = Int64], a map whose `empty` names no type (a stored map starts from `empty[K = …, V = …]()`) has no spelling'. READ at 4a649977f: as_instance refuses the same chain, Unrepresentable (term_ser.rs, the map arm of the instance walk, MAP_EMPTY). Before ZY2BQ the chain from a bare `empty` was written and read back (measured on 0441d9975). Not found a public way to build the typed `empty`: stored_bracket_slot and map_empty_at are pub(crate) / private, and term_ser's public functions build none from a Value.
WHAT WAS TRIED. Encoding the drawn map's entries as JSON and decoding them gives the typed chain: the codec used as a constructor, which anthill-traces does not build on.
WHAT IS ASKED (the route decided with the user, 2026-12-02). as_instance, which holds a value as it is held at its type, holds a map chain's bare `empty` at its place: the `empty` the reader builds at that place's Map[K, V] (map_empty_at), so the result is the chain with that `empty`, its entries as they were and each held at its type as now. At any depth the walk reaches: a map at the top, in an entity's field, in a list, in a provider's field at a sort with abstract values. A typed `empty` already in the value is kept as it was.
DONE WHEN. (1) put(put(empty, "b", 2), "a", 1) built as Values with a bare `empty`, held at Map[K = String, V = Int64]: the result lowers to the term decode_value reads from [["b", 2], ["a", 1]] with CollectionOrder::AsBuilt, and encode_value writes it; (2) the bare `empty` alone, likewise ([]); (3) such a map in an entity's field and in a List's elements; (4) a chain whose `empty` is typed already comes back as it was; (5) refused, naming the place: a bare `empty` at a place whose K or V nothing binds (UnboundParameter), and a typed `empty` whose bracket is not the place's Map[K, V]; (6) a row for each, the back-out measured and said at the rows.

## Reason

Superseded by docs/design/stored-collection-values.md (decided with the user 2026-12-03): a collection in a term is data, not a construction, and the map chain this ticket's `empty` belongs to is retired (§3, §4); a value at a map interface is stored as its provider's value with its type (decision A, WI-20261203-B7W00), PersistentMap's data its canonical-entries constructor (decision B, WI-20261203-KGJJV). §7 lists this ticket as moot once the chain is retired. Rejected at the user's word, 2026-12-03; anthill-traces draws no Map until B7W00.

