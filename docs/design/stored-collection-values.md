# Stored collection values — a set or a map held in a term

## Status

Draft for review, 2026-12-03. Raised by the user after WI-20261130-DYA44: "When we store a set
in a file, I think we need just store the underlying collection which implements the set", and
"Does storing the unevaluated form give us something?". This document lays out what a term holds
for a collection value today, what that buys and costs, and the shape storage takes once `Map`
becomes an interface as [library proposal 001](../proposals/library/001-map.md) makes it. It
changes no language rule by itself; where a decision reaches kernel-language or a proposal, that
text is agreed with the user first.

**Decided with the user 2026-12-03:**

- **The requirement (§0)** — a round trip comes back at the type it started from, equal by that
  type's `=`. Separate plain types (`SetData`, `MapData`) were considered and rejected for it.
- **Data, not a construction (§3)** — a collection in a term is data that is its value; the
  stored call chains of WI-20261129-ZY2BQ (`Map`) and WI-20261130-DYA44 (`Set`'s codec) are
  retired.
- **`Map` is an interface** — library/001's split (`MapReadable`, `PersistentMap`, `SortedMap`,
  `MutableMap`), so `Set` and `Map` take one shape (§1.2), and storage builds on 001's phases
  (§6).
- **A `MutableMap` is serialized and recreated (§3.3)** — stored as its contents, read back as a
  fresh map with them.
- **§5's A–D**, each as §5 now states it: a value at an interface is stored as its provider's
  value with its type; a host-implemented provider's data is a constructor of its canonical
  entries, sorted by key, which its own operations accept as a value; source writes a stored map
  with that constructor; a tree is kept as built, and rebuilt from its ascending elements only
  where one term per value is wanted.

- **§5's E**: a mutable map held in several places of one stored value is one map, by an id local
  to that value; every read creates fresh maps; a durable identity is the program's own data
  (library/005).

Nothing is open; the work is §6's.

## 0. The requirement

At a declared type τ:

> `decode_τ(encode_τ(x)) = x`, by τ's own `=`, and the result is a value of τ.

By `=`, not by structural `===`: a set built in two insertion orders is one value and two terms,
and the round trip owes the value, not how it was built. And a value of τ: serializing a `Set`
and reading it back gives a `Set` again, whose operations run on it. A plain data type standing
in for a collection (`SetData[T]`, `MapData[K, V]`) fails the second half by construction — the
value read back is of another type — and was rejected for that.

**A resource is recreated.** A type with reference semantics — `MutableMap` (§3.3) — compares by
identity, and no identity survives a file. For it the round trip gives a fresh resource of τ with
the same contents: equal by contents, not identical (decided with the user 2026-12-03:
"MutableMap should be serialized and recreated").

## 1. Two places a value lives

A value lives either in **evaluation** — an operation body, a host call, the evaluator a rule
body's computation crosses into — or in a **term**: a fact's field, a binding, a data file's
row, `decode_value`'s result. A term is hash-consed, compared structurally, indexed and written
back to a file.

For most values the two are one thing. A `List` is `cons`/`nil` in both; an `Option`, a tuple,
an entity of the program's own sorts are their constructors in both. Evaluation builds the term
and a term is the value.

### 1.1 Today

| Collection | In evaluation | In a term |
|---|---|---|
| `Map[K, V]` | a host handle into the map arena (`Value::Map`) | the call chain `Map.put(Map.empty[K = …, V = …](), k, v)` (ZY2BQ) |
| `HashSet[T]` | `hashSet(m: <map handle>)` | the call chain `HashSet.insert(HashSet.empty[T = …](), x)` (DYA44) |
| `SortedSet[T, O]` | the tree `bin(n, elem, left, right)` / `tip` — plain constructors | the call chain `SortedSet.insert(SortedSet.empty[T = …, O = …](), x)` (DYA44) |
| a value at `Set[T]` | `Instance(dict, <provider's value>)` (proposal 073 §2) | a set literal written in a fact: `SetLiteral(…)`, data (QCJ0B); read by the codec: the provider's chain, paired (DYA44) |

A host handle cannot be in a term, and that is the root of the split: the chain was the term
spelling ZY2BQ found for a `Map`, and DYA44 followed it for `Set`. `SortedSet`'s tree needs no
handle and was given a chain only for uniformity.

Today's `Map` is host-realized: its header calls it an "abstract key-value association", but no
sort provides it and its operations are `@[host_implemented]` on `Map` itself.

### 1.2 After library/001

Library proposal 001 (draft, amended 2026-11-17, not yet landed) splits `Map` into an interface
and its providers, and picks the default map by `K` as `Set`'s literal picks its provider:

| Interface | Providers | Default, by the element or key type |
|---|---|---|
| `Set[T]` (QCJ0B) | `HashSet` (over a hash map), `SortedSet` (a tree, `O: WeakOrd[T]`) | `Hash` → `HashSet`, else `Ord` → `SortedSet` |
| `MapReadable[M, K, V]` (001) | `PersistentMap` (host, `imbl`), `SortedMap` (a tree, `O: Ord[T = K]`), `MutableMap` (the arena handle) | `Hash` → hash map, else `Ord` → `SortedMap` (001 §Key discipline; its Open Q 14 owns the spelling) |

So a value at either interface is a provider's value, and storage is one question for both.

**More providers to come** (the user, 2026-12-03): `PersistentHashMap` — the hash map, 001's
`PersistentMap` named for its key discipline — and `PersistentStoredMap`, a persistent map whose
entries live in a store (001's DB-backed `MapReadable`, access effect `{ Error, -Branch }`). The
design leaves room for both: §3.2 serves any host-implemented provider, and a store-backed one's
stored value is its own question (§3.5).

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

What it costs — each MEASURED on dd8189749:

1. **It does not run.** A decoded set handed to an operation by a host call meets the
   unevaluated `insert(…)` term ("field_access: entity has no field 'm'"); a decoded map is
   refused at the same call ("TypeMismatch { expected: \"Map\", got: \"Term\" }"). In a rule body
   a map chain is evaluated by the resolver where the bracket names its instance (ZY2BQ's
   `reduce_op_value` path); a set chain at `Set` is not paired, so `Ints(?s), Set.contains(?s,
   2)` is undecided.
2. **One value, many terms.** `insert(insert(e, 1), 2)` and `insert(insert(e, 2), 1)` are one
   set and two terms, so the codec carries two orders (`Canonical`, `AsBuilt`) and a refusal for
   a chain its reader would read back otherwise (DYA44).
3. **The type rides in a bracket.** The instance must be in the `empty`'s bracket, which a fact
   cannot always write: `SortedSet.empty[T = Int64, O = Descending]()` is refused in a fact where
   `Int64`'s own ordering also exists (the bracket is not read as a selection), and
   `Map.empty[K = Int64, V = Unit]()` is refused ("binds a type a stored term cannot hold").

## 3. Data, not a construction

**A collection in a term is data that is its value**, and nothing in the language evaluates a
stored call to get one. This is how `List` already works, and it is what the user's "store the
underlying collection" asks. What that data is depends on the provider.

### 3.1 A provider that is data: `SortedSet`, `SortedMap`

`SortedSet`'s underlying collection is its tree, plain constructors; so is `SortedMap`'s where it
is written as a tree in Anthill (library/001 leaves `imbl::OrdMap` or a tree of its own open; a
tree of its own makes it this case). Stored as is, the stored term *is* the running value: no
conversion, anywhere.

The tree's shape depends on insertion order, so one set has several trees and term equality is
not value equality; §0 asks only `=`, which both sorts give extensionally (WI-456), so the round
trip holds. A canonical spelling — the tree built from the elements in ascending order — is
available where one term per value is wanted (a data file's dedup, a fact's identity), and is
§5's small decision D.

### 3.2 A provider the host implements: `PersistentMap`, and `HashSet` over it

`PersistentMap`'s structure is the host's (`imbl::HashMap`, library/001 §Rust runtime backing).
Its data spelling is its **canonical entries** — each key once, in one order — under a data
constructor of `PersistentMap`, not a call. And **its own operations accept that spelling as a
value**: a host operation meeting it builds the `imbl` body (and may keep it), as it does from a
handle. The data is then a genuine `PersistentMap` value whose operations run, and no conversion
is needed in the language — not at a host call, not in the bridge, not when a rule body reads a
fact. Writing a running map into a term writes its entries.

`HashSet` is `hashSet(m: <PersistentMap>)`, so its stored form is `hashSet(m: <entries>)` and its
operations, which call `PersistentMap`'s, inherit the acceptance.

The constructor's name and the canonical order are §5's decision B.

### 3.3 `MutableMap` is serialized and recreated

A `MutableMap` has reference semantics (library/001; proposal 037: a modifiable resource, handle
identity). It is stored as **its contents** — its entries, in §3.2's spelling — and **recreated**
on read: a fresh map holding them, as `new()` followed by `setMany` builds one (decided with the
user 2026-12-03). The recreated map is equal to the stored one by contents and is not the same
map: the identity of a resource does not survive a file (§0).

Two consequences:

- **Recreating is an allocation.** `new()` declares `Modify[result]` (proposal 027.1), so the read
  that recreates a mutable map carries that effect, as the program's own `new()` would; a term
  holding the contents does not — it is data, and the map exists once something reads it into
  evaluation.
- **Aliasing within one stored value** — two fields, or two elements, holding one mutable map:
  recreated as one map, the stored value keeping a reference between its places, or as two?
  That is §5's decision E.

### 3.4 A value at an interface

A value held at `Set`, `MapReadable` or the default map is some provider's. It is stored as **the
provider's value with its type** — `SortedSet[T = Int64, O = Descending]` with the set's data,
`PersistentMap[K = String, V = Int64]` with its entries:

- **In a term** the pair `Instance(dict, value)` (proposal 073 §2) already names the provider and
  every witness it was built with through its dictionary, which is made of sort references; the
  value is §3.1's or §3.2's data.
- **In JSON** the codec writes the type as its text, as it writes any value of `Type` today
  (`type_text`), beside the provider's data; reading resolves the names in the loaded program
  (`type_from_text`, refusing a name that is absent, ambiguous or `internal`) and builds the
  provider's data at that type.

So an ordering and a hash are stored **by name**: a `SortedSet`'s `O` is the witness sort bound
at the slot; a `HashSet`'s hash is its element type's own `Hash` provision, and a provider that
took a hash witness in a named slot would store it as `O` is. No function is stored — a closure
has no data spelling, and none is needed.

The round trip then holds in the strong sense: the same provider, the same ordering, equal by
`=`. The cost is that a stored file depends on the program's names — rename `Descending` and the
file no longer loads, with an error naming the sort — as a data file already depends on its
constructors' names through their tags.

The alternative is to store **the elements alone** and read them back through the default ladder
(or the provider a place's type names). It meets §0 too — `=` at `Set` is `sameElements`, which
compares across providers — and needs no names, but loses which provider held the value and its
ordering. That is §5's decision A.

### 3.5 A store-backed map

A `PersistentStoredMap`'s entries live in its store, not in the value, so its contents are not
what it naturally serializes to: the store already holds them. Its stored form is the store's
durable identifier of the map, which library/005 puts in the row's ordinary value (a session
`FactRef` is never serialized); reading it back opens the map in the store. Whether a round trip
then also owes the contents — a snapshot — is the provider's to decide when it is designed.

## 4. What it changes

- **The codec.** `decode_value` builds §3's data — at an interface, the provider's value with its
  type — not a chain; `encode_value` writes it from data and from running values; at an
  interface it writes the type beside the data. DYA44's chain reader, SCPW9's chain spelling and
  ZY2BQ's map chain are retired. `AsBuilt` keeps a meaning only for a provider whose spelling is
  not canonical (§3.1).
- **Facts.** A fact holds a collection as data: a tree, or a host-backed provider's entries
  constructor (§3.2). How source writes a map's entries, and whether a set literal in a fact is
  read as the default provider's data or kept as `SetLiteral` data (QCJ0B), follow from A and B.
  A call in a fact stays what 068 §1.3 says — a law, data, not a value.
- **The rule body and the host call.** Nothing to convert (§3.2): the providers' own operations
  accept their data. What remains is pairing a provider's value at an interface —
  WI-20261130-VB19N's shapes and WI-20261203-HDZJ4 — which is about the dictionary, not the
  representation.
- **Equality.** `=` is each type's, as now. Structural equality of two stored values of one
  provider holds where its spelling is canonical (§3.2, and §3.1 under D).

## 5. Decisions for the user

- **A. A value at an interface** — DECIDED 2026-12-03: the provider's value with its type (§3.4);
  orderings and hashes by sort name, files depending on the program's names.
- **B. A host-implemented provider's data (§3.2)** — DECIDED 2026-12-03: a constructor of the
  provider over its canonical entries, sorted by key, each once; its host operations accept it as
  a value.
- **C. How source writes a stored map** — DECIDED 2026-12-03: with B's constructor; a literal may
  come later.
- **D. A tree provider's canonical spelling (§3.1)** — DECIDED 2026-12-03: the tree as built;
  rebuilt from its ascending elements only where one term per value is wanted (a data file's
  dedup, a fact's identity).
- **E. A mutable map held twice in one stored value (§3.3)** — DECIDED 2026-12-03: identity local
  to the stored value — the first place holds the contents, later places refer to it by an id the
  document mints, and a read creates one fresh map per id; nothing is looked up outside the
  document, and each read creates fresh maps. Rejected: a durable identity looked up at
  read ("reuse the map if one with this identity exists"): an arena handle is session-local and
  its slots are reused, so it needs a durable id minted at `new()` and a registry; a file whose
  contents differ from the live map's either loses to it in silence or writes into it, an effect
  the read does not declare; and it is a persistent heap, proposal 037's territory. Library/005's
  precedent: a durable identifier is the program's own data, never a serialized handle.

## 6. Order of work

Storage builds on library/001, not on today's `Map`:

1. 001's phases: `MapReadable`, `PersistentMap` (with `Hash`, phase 2a, already in the stdlib),
   `SortedMap`, the rename of today's `Map`, `MutableMap` (phase 4).
2. B: `PersistentMap`'s entries spelling, accepted by its host operations; `HashSet` over it.
3. A: the codec at an interface, and the retirement of the chains (ZY2BQ, DYA44, SCPW9); a
   `MutableMap` recreated on read (§3.3; E: one map per document-local id).
4. The facts' side: C, and what a set literal in a fact holds.

Filed with the user 2026-12-03, tagged `library-001-map`:

- **WI-20261203-KGJJV** — `PersistentMap`'s entries spelling, accepted by its host operations;
  `HashSet` over it (B, C). After WI-20261015-01QWM (001 phase 3).
- **WI-20261203-B7W00** — the codec at an interface: a provider's value with its type, a tree as
  itself, the chains retired (A, D). After KGJJV and WI-20261118-7ZGNY (001 phase 2b).
- **WI-20261203-7R2VR** — facts hold a collection as data; what a set literal in a fact holds.
  After KGJJV.
- **WI-20261203-5AZ6W** — a `MutableMap` serialized and recreated, one map per document-local id
  (§3.3, E). After WI-20261015-WTX15 (001 phase 4) and B7W00.

## 7. Tickets this reaches

- WI-20261130-VB19N — a rule body's provider value at `Set`, unpaired (§4).
- WI-20261203-HDZJ4 — that value reaching a host call through the bridge, an internal error.
- WI-20261202-MF32K — `as_instance` and a map chain whose `empty` names no type (moot once the
  chain is retired).
- The decoded-chain defect measured on dd8189749 (§2, cost 1) — not filed on its own: this design
  retires the chain it is about (KGJJV, B7W00).
