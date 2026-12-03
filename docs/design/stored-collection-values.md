# Stored collection values — a set or a map held in a term

## Status

Draft for review, 2026-12-03. Raised by the user after WI-20261130-DYA44: "When we store a set
in a file, I think we need just store the underlying collection which implements the set", and
"Does storing the unevaluated form give us something?". This document lays out what a term holds
for a collection value today, what that buys and costs, and the decisions to make. It changes
no language rule by itself; where a decision reaches kernel-language or a proposal, that text is
agreed with the user first.

**Decided with the user 2026-12-03:** §5.1 — yes. A collection in a term is data that is its
value; the stored call chains of WI-20261129-ZY2BQ (`Map`) and WI-20261130-DYA44 (`Set`'s codec)
are retired. §5.2–5.6 are open.

## 1. Two places a value lives

A value lives either in **evaluation** — an operation body, a host call, the evaluator a rule
body's computation crosses into — or in a **term**: a fact's field, a binding, a data file's
row, `decode_value`'s result. A term is hash-consed, compared structurally, indexed and written
back to a file.

For most values the two are one thing. A `List` is `cons`/`nil` in both; an `Option`, a tuple,
an entity of the program's own sorts are their constructors in both. Evaluation builds the term
and a term is the value.

Two collections are not:

| Collection | In evaluation | In a term today |
|---|---|---|
| `Map[K, V]` | a host handle into the map arena (`Value::Map`) | the call chain `Map.put(Map.empty[K = …, V = …](), k, v)` (WI-20261129-ZY2BQ) |
| `HashSet[T]` | `hashSet(m: <map handle>)` | the call chain `HashSet.insert(HashSet.empty[T = …](), x)` (WI-20261130-DYA44) |
| `SortedSet[T, O]` | the tree `bin(n, elem, left, right)` / `tip` — plain constructors | the call chain `SortedSet.insert(SortedSet.empty[T = …, O = …](), x)` (DYA44) |
| a value at `Set[T]` | `Instance(dict, <provider's value>)` (proposal 073 §2) | a set literal written in a fact: `SetLiteral(…)`, data (QCJ0B); read by the codec: the provider's chain, paired (DYA44) |

A host handle cannot be in a term, and that is the root of the split: the chain was the term
spelling ZY2BQ found for a `Map`, and DYA44 followed it for `Set`. `SortedSet`'s tree needs no
handle and was given a chain only for uniformity.

**`Map` reads as an interface and is not one yet.** Its header calls it an "abstract key-value
association", and its laws are written over its operations as `Set`'s were; but no sort provides
it, its operations (`empty`, `put`, `get`, …) are `@[host_implemented]` on `Map` itself, and its
values are host handles — the state `Set` was in before WI-20260926-QCJ0B made it a spec its
providers implement. Whether `Map` takes the same step (§5.6) decides which of §3.2 and §3.3
applies to it.

## 2. What the stored chain is, by the language's own rules

Proposal 068 §1.3 (decided with the user 2026-11-29, WI-20261128-XFD17): **a head is data** — a
call written bare in a fact is "a law about the operation, stored as written … which a goal,
computing the call, does not meet". And §1.2: nothing stored in a binding is an unevaluated
call. So a fact `Ints(s: HashSet.insert(HashSet.empty[T = Int64](), 2))` does not hold a set: it
holds a call, as data. Every reader that wants the set must evaluate it, and the language has
no rule that says when.

What the chain gives:

1. **A term at all.** A running `HashSet` or `Map` holds a handle no term can hold.
2. **The text a hand-written fact uses.** A data file row and a fact written in source read to
   one term.
3. **The as-built round trip** of a data file (`CollectionOrder::AsBuilt`): the fact reloads as
   the same chain, insertion order and repeats included.

What it costs — each MEASURED:

1. **It does not run.** A decoded set handed to an operation by a host call meets the
   unevaluated `insert(…)` term ("field_access: entity has no field 'm'", dd8189749); a decoded
   map is refused at the same call ("TypeMismatch { expected: \"Map\", got: \"Term\" }",
   dd8189749). In a rule body a map chain is evaluated by the resolver where the bracket names
   its instance (ZY2BQ's `reduce_op_value` path); a set chain at `Set` is not paired, so
   `Ints(?s), Set.contains(?s, 2)` is undecided (dd8189749).
2. **One value, many terms.** `insert(insert(e, 1), 2)` and `insert(insert(e, 2), 1)` are one
   set and two terms, so term equality is not value equality, and the codec carries two orders
   (`Canonical`, `AsBuilt`) and a refusal for a chain its reader would read back otherwise
   (DYA44).
3. **The type rides in a bracket.** The instance must be in the `empty`'s bracket, which a fact
   cannot always write: `SortedSet.empty[T = Int64, O = Descending]()` is refused in a fact
   where `Int64`'s own ordering also exists (the bracket is not read as a selection), and
   `Map.empty[K = Int64, V = Unit]()` is refused ("binds a type a stored term cannot hold",
   dd8189749).

## 3. The direction: store data, not a construction

**A collection in a term is data that is its value**, in one canonical spelling per value, and
the step from that data to the running value is a conversion at the boundary — never the
evaluation of a stored call. This is how `List` already works, and it is what the user's
"store the underlying collection" asks.

### 3.1 `SortedSet`

Its underlying collection is its tree, which is plain data: stored as is, the stored term *is*
the running value, and there is no boundary. Two caveats:

- The tree's shape depends on insertion order (a weight-balanced tree), so one set has several
  trees. A canonical spelling is the tree built from the elements in ascending order — or the
  elements themselves (§3.3).
- The ordering `O` is in no tree: it is in the value's type. Held at its own type
  (`SortedSet[T = Int64, O = Descending]`) the type says it; held at `Set` nothing does (§3.3).

### 3.2 `Map`, and `HashSet` over it

As `Map` is today (§1), its underlying collection is a host structure, so it needs a data spelling
of its own:
its entries, in one canonical order (by key, as the codec's `Canonical` writer orders them),
under a data constructor that is not a call. Reading one (a fact's field, a binding, a decoded
value) at a place where it is evaluated builds the handle; writing a handle into a term writes
its entries.

`HashSet` is `hashSet(m: <map>)`, so with a map spelling its underlying collection is stored as
`hashSet(m: <map data>)`, and the same conversion serves it.

If `Map` becomes an interface with providers (§5.6) — a host-backed `HashMap`, perhaps a
`TreeMap` — a value at `Map` is a provider's, and §3.3's question is `Map`'s too: the provider's
data, or the entries alone, read back by a provider the place's type or a ladder selects. The
host-backed provider still needs §3.2's data spelling for its own structure.

### 3.3 A value at `Set`

`Set` has no implementation of its own; a value held at it is some provider's. Two spellings:

- **(a) The provider's data**, as §3.1–3.2: the constructor names the provider (`hashSet` /
  `bin`, `tip`), so the reader knows it. A `SortedSet`'s `O` must then be held beside the tree —
  in the pair's dictionary (`Instance(dict, tree)`), or in a wrapper.
- **(b) The elements**, canonical (ascending by the codec's order, each once), naming no
  provider — the data a `{1, 2}` written in a fact already is (`SetLiteral`, QCJ0B). Read back
  through the set literal's ladder (`HashSet` where the element type has a `Hash`, else
  `SortedSet` at its own `Ord`), or by the provider a place's type names. One term per set. The
  provider is not kept — and `Set`'s operations cannot observe which provider holds a set, save
  the order `elements` returns.

At a provider's own type the type names the provider, so (b) loses nothing there either: a
`SortedSet[T = Int64, O = Descending]` field could hold its elements too and rebuild the tree.

### 3.4 The boundary

A conversion from data to the running value is needed wherever a term enters evaluation:

- a host call's argument (`Interpreter::call`);
- the eval bridge, a rule body's computation (`reduce_op_value`);
- a value at a sort with abstract values, which must also be paired (proposal 073 §2) —
  WI-20261130-VB19N's shapes, where a rule body hands a provider's plain value to `Set`.

And the reverse wherever a running value becomes a term: a binding a rule body stores, a fact
asserted at run time, `encode_value`.

## 4. What it would change

- **The codec.** `decode_value` builds the data spelling, not a chain; `encode_value` reads
  it (and running values, as now); `AsBuilt` has nothing to keep for a collection whose
  spelling is canonical. DYA44's chain reader and SCPW9's chain spelling are retired; ZY2BQ's
  map chain too, with its `empty[K = …, V = …]` bracket in a fact.
- **Facts.** A fact holds a collection as data. How it is written in source: a set literal
  already is data (§3.3 (b)); a map needs a written spelling (a literal, or the constructor of
  §3.2). A call in a fact stays what 068 §1.3 says — a law, data, not a value.
- **The rule body and the host call.** One conversion at the boundary (§3.4), replacing the
  resolver's evaluation of bracketed map chains.
- **Equality.** With one canonical spelling per value, `=` over two stored collections of the
  same provider is decidable on the terms; across providers it stays the providers' (`Set`'s
  `sameElements`).

## 5. Decisions for the user

1. **Data, not a stored construction (§3)?** DECIDED 2026-12-03: yes; the chains of ZY2BQ and
   DYA44 are retired.
2. **A value at `Set`: the provider's data (§3.3 (a)) or its elements (§3.3 (b))?** (b) is
   one term per set and loses only which provider held it; (a) keeps the provider and needs the
   `SortedSet`'s `O` held beside its tree.
3. **`SortedSet` at its own type: its tree as is, or its elements (rebuilt)?** The tree is the
   running value; the elements are canonical.
4. **`Map`'s data spelling:** a data constructor over its entries, and how a fact writes one.
5. **Where the boundary conversion lives** (§3.4), and whether it is one place for the host
   call and the bridge (WI-20261015-ZPETZ made those one dispatch).
6. **Is `Map` an interface sort with providers, as `Set` became?** Its header and laws read as
   one; its implementation is the host's, on `Map` itself (§1). If yes, §3.3's decision 2 covers
   it, and the host map becomes one provider.

## 6. Tickets this reaches

- WI-20261130-VB19N — a rule body's provider value at `Set`, unpaired (§3.4).
- WI-20261203-HDZJ4 — that value reaching a host call through the bridge, an internal error.
- WI-20261202-MF32K — `as_instance` and a map chain whose `empty` names no type (moot if the
  chain is retired).
- The decoded-chain defect measured on dd8189749 (§2, cost 1) — held, not filed, until §5.1 is
  decided.
