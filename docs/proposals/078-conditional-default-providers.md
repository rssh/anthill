# 078: A provision is a candidate where its conditions hold, and providers are ordered by preference facts — and a binder left out at a call is inferred

## Status: Draft (2026-12-03), written with the user after WI-20261015-H6323, while amending WI-20261203-JFXS6. REVISED with the user 2026-12-04: the `default` block of the first draft — ordered rows in the spec, each a provider under its requirements — is WITHDRAWN ("we don't need default sequence … how we can use existing mechanism of selection"), and a call chooses by the selection ladder 058 already has, with one step added: a PREFERENCE RELATION between two providers, written as facts, extended by writing facts beside a new provider where a list could not be extended ("with (a) we can add fact"). Nothing is built. Decided: the choice is declared in the stdlib, not a rule of the typer; no entity is added whose only role is to stand for "the obvious provider"; the spelling `O = Int64` — a named slot bound to the element type itself — is KEPT and DEFINED: it names `Int64`'s own provision, the provider of an own provision being its carrier, and the issue was cosmetic (the user, 2026-12-04, §4); where the provider silence takes at a type is defined outside it — a witness marked default, or one the preference relation chooses — a written type names it through a binder, and an operation's named binder the call leaves unfixed is inferred by the ladder, as a construction's omitted slot is: the gap is fixed here, with no proposal of its own (the user, 2026-12-04, §4.2–§4.3); `Default[X]`, proposed for that case, is WITHDRAWN, the inferred binder saying the same with no new construct (the user, 2026-12-04, §4.2); a notation for a sort's own provision (`Int64.Ord`) may come later; a provision's conditions are asked BEFORE candidates are ranked, so a provision whose condition fails is no candidate (§2); the ladder is the candidates whose conditions hold, then specificity — between provisions, as today — then the preference relation, under which a provider some fact names ranks above every provider no fact names (the user, 2026-12-04, §3). The first draft's decision that each default row writes the requirements it depends on is met by the provisions themselves: a requirement is written once, on its provision, and a fact names only the order (§3.1). A later load adds no preference fact for a spec a sealed load declares (the user, 2026-12-04, §3.3); every other fact is accepted as written, and an undecided answer at a call is an error there (the user, 2026-12-04, §3.3). 058's default rung comes before the preference step, and a default is preferred over a candidate that is not one: where one or more tied candidates are defaults the choice is made among them alone, and only where none is does every tied candidate go to the preference step (the user, 2026-12-04, §3.2). A provision that makes a condition hold is seen by every call it can change: within a load all is loaded before typing, an unsealed sequence types every body again, and behind a seal it is refused where it would change a sealed call (the user, 2026-12-04, §2). A value built by a call the ladder answers in silence has the INTERFACE's type, for every spec: the provider is an implementation detail, held in the value's dictionary, and knowing it statically is an optimization the program does not see (the user, 2026-12-04, §3.4). Open questions in §7.

## Tracked by: WI-20261204-HHHCD (S0), WI-20261204-41GH9 (S1), WI-20261204-DVHYW (S2), WI-20261204-CTY8H (S3), tagged `proposal-078`; S4 is WI-20261118-7ZGNY (001 phase 2b), which waits on S1, as WI-20261203-JFXS6 (`Set.empty()`) does.

## Amends: [058](058-modular-instances.md) §3.2 (the dispatch ladder: candidates whose conditions hold, §2, and the preference step, §3) and §3.4 (an operation's named binder left out at a call is inferred, §4.3), kernel-language §8.7 (*Which one a call gets*) and its named-slot section (*omitting it means two different things*).

## Relates to: library/[001-map](library/001-map.md) §Key discipline and Open Q 14 (the default map, decided for maps 2026-11-17), WI-20261203-JFXS6 (`Set.empty()`), WI-20261118-7ZGNY (001 phase 2b, `Map.empty()`), WI-20261122-CXR5B (the ambiguity refusal and its bracket repair), WI-20260926-QCJ0B and WI-20261130-C77F3 (the set literal's ladder), WI-1094 (an omitted slot at a construction is bound), WI-861 (no default at an omitted named slot), [069](069-parameter-defaults.md) (a parameter's declared default — not this), `docs/design/stored-collection-values.md` decision A (orderings stored by sort name), `docs/design/spec-carrier-set.md` decision 1 (what a call fixes).

## 1. The problem

**A program cannot say which provider builds a value of a spec when it names none.** `Set` has two providers, `HashSet` and, since C77F3, `SortedSet`. `Set.insert(Set.empty(), 1)` is refused as an ambiguous dispatch, and the repair the refusal offers does not load (JFXS6, measured on ce2c0d1de): `Set.empty[Set = HashSet]()` leaves `Hash[T]` unresolved, and `Set.empty[Set = HashSet, T = Int64]()` is refused at `Set`.

**The answer exists, but as code in the typer.** The set literal is built by a ladder — `HashSet` where the element type provides `Hash`, else `SortedSet` where it provides `Ord` (QCJ0B, C77F3; `typing::set_construction_of`, `declared_element_type`) — and `{}` at `Set[T = Int64]` builds an empty `HashSet` (measured). The ladder is written in Rust, so the stdlib cannot state it, a program's own spec cannot have one, and `Set.empty()` does not consult it.

**Maps need the same answer.** Library 001 decided (user, 2026-11-17): "`Map.empty()` at `K = String` is a hash map, and at a key sort that provides `Ord` and writes no `hash`, a sorted map". Phase 2b (7ZGNY) builds it.

**058's ladder does not reach it.** Every provider of a self-representing spec is the default at its own carrier — `HashSet[T = T]`, `SortedSet[T = T, O = O]`, inferred (058 §3.6) — so at a call that fixes no provider all of them answer, and the default rung decides nothing; a mark (`default provides`) on one of them is that inferred row said again. MEASURED on 384969ca2, over a self-representing `Coll` (`operation empty() -> Self`, `operation size(c: Self) -> Int64`) with two providers, `ByRed` under `requires Red[T = T]` and `ByBlue` under `requires Blue[T = T]`, `Int64` providing both specs and `String` only `Blue`:
- `Coll.empty[T = Int64]()` is refused as an ambiguous dispatch between `ByRed` and `ByBlue`, whether or not `ByRed` writes `default provides Coll[T = T]`;
- `Coll.empty[T = String]()` is refused the same way, although `ByRed`'s requirement fails at `String` (§2);
- with `ByRed` alone, `Coll.empty[T = Int64]()` is refused as naming no provider ("no argument stands at `Coll` and no `requires Coll[…]` is in scope … Call the member of a sort that provides `Coll` by that sort's name").

And the answer is ordered: at `Int64`, which has both `Hash` and `Ord`, both providers hold, and `HashSet` must win.

**A written type cannot name the provider silence takes, where it is not the element type's own.** `SortedSet`'s ordering slot `O` (`requires O: WeakOrd[T]`) holds a provider. Where the element type orders itself, the provider is the type: `SortedSet[T = Int64, O = Int64]`, and at a parameter `requires E: Ord[T = E]` with `O = E` (§4.1). Where the ordering is a witness marked as the default — or, under this proposal, the one the preference relation chooses — a written type has to name that witness, and a generic one cannot say "whichever provider silence takes at `E`" without every caller naming it (§4.2).

## 2. A candidate is a provision whose conditions hold

Decided with the user 2026-12-04: "if we want conditions working, then before; after it is useless."

**Today the resolver commits first.** `typing::synth::resolve_inner` collects every provision whose HEAD matches the goal, ranks them — a written bracket, the carrier's own provision, specificity, the default rung — and commits to one; only then does it resolve the chosen provision's conditions and its provider's own `requires`, and an unmet one is the refusal (WI-869). A condition checked after the commit selects nothing. MEASURED on bcc9b01c5, with `Int64` providing `Red` and nothing providing `Blue`:

```anthill
sort ViaRed
  sort E = ?
  provides Desc[T = Box[T = E]] :- Red[T = E]
  operation describe(x: Box[T = E]) -> Int64 = 10
end
sort ViaBlue
  sort E = ?
  provides Desc[T = Box[T = E]] :- Blue[T = E]
  operation describe(x: Box[T = E]) -> Int64 = 20
end
```

`Desc.describe(box(v: 1))` is refused as an ambiguous dispatch between `ViaRed` and `ViaBlue`; `ViaRed` alone answers 10, and `ViaBlue` alone is refused ("unresolved: `Blue[T = Int64]`").

**The rule.** A candidate for a goal is a provision whose head matches it and whose conditions — its `:-` and its provider's own `requires`, at the goal's bindings — resolve. Every head-matching provision's conditions are resolved before any ranking, and one whose conditions do not resolve is no candidate. The ranking (bracket, specificity, default, preference — §3.2) and the `Ambiguous` refusal apply to the candidates that remain: above, `ViaBlue` is none, and `ViaRed` answers 10. A condition is answered in three values, as type checking already answers a spec goal (`InstanceVerdict` in `kb/typing/provider_constraint.rs`: `Holds`, `Refuted`, `Blocked`): it holds, and the provision is a candidate; it is refuted — no provider answers it (`NoMatch`) — and the provision is none; or it is UNDECIDED — it ties (`Ambiguous`), its chain re-enters its own goal (`Cyclic`), or its carrier is not known — and that is an ERROR naming the candidate and why its condition is undecided (the user, 2026-12-04). An undecided condition is never a dropped candidate and never a held one: dropping it would let the next candidate answer in silence.

It is what 058 already states and the resolver does not do: a default "only ever chooses among candidates that already resolved — a provision whose chain (§3.8) fails offers no candidate to prefer" (§3.6), and "a condition admits, it never ranks … provisions still applicable after their conditions resolve by the ladder" (§3.8). It is also the choice Scala makes for implicits — a candidate whose own implicit parameters are not found is not eligible, and ambiguity counts eligible candidates — where Haskell commits on the instance head and checks the context after, which makes the program above an overlap error there.

**What it changes.**
- kernel-language §8.7, *Which one a call gets*: candidates are counted once their conditions hold.
- Where no candidate remains, the refusal names each head-matching provision with its unmet condition; today it names the chosen one's (WI-869).
- Every head-matching candidate's conditions are resolved, not only the winner's — work paid only where two or more heads match.
- A provision that makes a condition hold is seen by every call it can change (decided with the user 2026-12-04). Within a load every provision is loaded before any call is typed, so the order of files changes nothing; an unsealed sequence of loads types every body again at every load. Behind a seal the bodies are typed once (kernel-language §8.3), so a later provision that makes a condition of a sealed call hold — a `Hash` at a stdlib type that had none, making `HashSet` a candidate at a sealed `Set.empty()` there — changes how a sealed body reads, and is refused as such (`ChangesSealedCode`; `kb/typing/sealed.rs`). Today's check, `provisions_that_change_a_sealed_dispatch`, compares the answer at the provision's OWN head ("strictly more specific than the sealed one, or it ties with it"); a condition makes the dispatches that ask it depend on the provision too, and whether the check refuses a provision where no sealed one answered before is not measured — S0 measures it first and adds the refusal if it does not.

**Why the preference step needs it.** The relation (§3) orders the candidates that remain. At a sort with `Ord` and no `Hash`, `HashSet`'s provision must be no candidate, or `HashSet` over `SortedSet` would choose a provider whose requirement fails there.

## 3. A provider preferred over another

**The relation.** A fact says, of two providers of one spec, which one a call takes where both are candidates and nothing else chooses:

```anthill
fact PreferredProvider(spec: Set, provider: HashSet, over: SortedSet)
```

`PreferredProvider` is an entity of the reflect layer, beside `DefaultProvider` (`stdlib/anthill/reflect/typing.anthill`) and carried the way 058 §3.6 carries defaults: by relations, with no grammar. A file that adds a provider writes its facts beside it; a list kept in one place could not be extended so (the user, 2026-12-04).

**Ranked and unranked.** A provider is RANKED for a spec where a fact of that spec names it, as `provider` or as `over`, and UNRANKED otherwise. The spec's preference order is the transitive closure of its facts together with one more relation: every ranked provider is above every unranked one. That is one strict partial order — no chain of facts leads from a ranked provider to an unranked one, so the two parts cannot contradict.

**The step.** Where an unselected call is left with more than one candidate after the steps before it (§3.2), it takes the candidate above every other:
1. where a ranked provider is among the candidates, the unranked ones are dropped;
2. of the rest, the ones no other remaining candidate is above are kept;
3. one kept answers; none kept — the facts order two of them both ways — or two or more kept are an ERROR, naming them and the fact that would order them, or the facts that order them both ways (the user, 2026-12-04) — raised where the call is typed, as 058's ambiguity is (§3.2 tier 3). The step never leaves a call undecided, and never picks one of the unordered.

The facts need not be connected: `A1 over A2` and `B1 over B2`, written for one spec, rank all four and leave `A1` and `B1` unordered, and a call where both are candidates is that error. Its repair, a fact ordering the two, can always be written: facts for a spec are written in the load that declares it (§3.3, check 3), and that load is not sealed while it is being written.

With `Set`'s fact, and a program's own `MyTreeSet` that provides `Set[T = T] :- Cmp[T]` over a spec `Cmp` of its own:

| element type | candidates (§2) | chosen |
|---|---|---|
| `Int64` (`Hash` and `Ord`) | `HashSet`, `SortedSet` | `HashSet`, by the fact |
| a sort with `Ord` and no `Hash` | `SortedSet` | `SortedSet`, alone |
| the same with `Cmp` | `SortedSet`, `MyTreeSet` | `SortedSet`: ranked, and `MyTreeSet` is not |
| a sort with `Cmp` alone | `MyTreeSet` | `MyTreeSet`, alone |
| a sort with none of the three | none | refused, naming each provision's unmet condition (§2) |

An unranked provider never changes an answer a ranked one gives: a program's provider of a stdlib spec answers only where no stdlib provider is a candidate.

**Where it is consulted.** Like the default rung, at every unselected dispatch, and only where a tie remains. For `Set` and `Map` that is a call with no value to dispatch on: an unselected call of a spec's operation that takes no value of the spec — `Set.empty()` (JFXS6), `Map.empty()` (7ZGNY); the set literal, once its ladder is retired (§6, S2); a value read at the interface where nothing stored names its provider (a hand-written data file's `{1, 2}` at `Set[T = Int64]`; `stored-collection-values.md` A stores a provider's value with its type, so a written file is the case left). Such a call is today refused even where one provider exists (§1); under this proposal its candidates are §2's, and one answers alone. A call that fixes too little for the conditions to be decided — `Set.empty()` where nothing fixes `T` — has no candidate set to rank, and is an error as today (spec-carrier-set decision 1, d9). Never on a value: `Set.insert(s, x)` is answered by `s`'s provider, and a two-set operation by its first argument's.

**The provider chosen is built as a call naming it would be.** `SortedSet`'s `O`, which `Set.empty()` leaves out, is filled as at a construction that leaves it out (WI-1094): by resolving `SortedSet`'s own `requires O: WeakOrd[T]`, which at a sort with an `Ord` finds that sort's own provision, and the provision's condition `:- O: Ord[T]` then asks that the provider found be a full `Ord` (C77F3). §2's check of `SortedSet` as a candidate is that filling followed by that question. Nothing writes `O = T`.

### 3.1 What it replaces

The first draft declared, in a `default` block inside the spec, ordered rows each under its requirements — `HashSet[T] :- Hash[T]`, then `SortedSet[T] :- Ord[T]` — the first row whose requirements resolved being chosen. Under §2 the rows' conditions only restate the provisions' own (`HashSet`'s `requires Hash[T = T]`, `SortedSet`'s `:- O: Ord[T]`), and the block needed a load check that the two agree. With the relation a provider's requirement is written once, on its provision, and a fact names only the order: why one provider is chosen where another is not is the condition on its provision. An ordered list is also owned by one file, where a fact is written beside the provider it ranks.

058 §7 rejects numeric priorities ("a global scale nobody owns; every surveyed language ranks by a partial order and errors on incomparable pairs") and ranking among applicable candidates by computation. The relation is a declared partial order that refuses unordered candidates, and the conditions that decide which candidates there are only admit (§2), as 058 §3.8 has them.

### 3.2 Its place in the ladder

An unselected dispatch resolves:
1. a written bracket (058 §3.3);
2. the candidates — provisions whose conditions hold (§2);
3. the most specific of them, by today's rule between provisions (kernel-language §8.7);
4. 058's default rung (§3.2 rung 2a, over §3.6's `default_provider` relation) — where one or more of the tied candidates is a default, the ones that are not are dropped, and where exactly one remains, it answers;
5. the preference relation (§3), over what the rung leaves: the defaults where two or more are (`Set.empty()`, where `HashSet` and `SortedSet` are each the default at its own carrier), every tied candidate where none is (two witnesses at a carrier no mark names);
6. otherwise refused, naming every candidate.

Decided with the user 2026-12-04: a default is preferred over a candidate that is not one, so where one or more tied candidates are defaults the choice is made among the defaults alone — the one, or the relation's choice among several; where none is, among every tied candidate. The declared default is not folded into the relation's ranking: it stays 058's own step, before the relation. The rung stays before the relation because a carrier's own provision is its default, and a fact must not displace it: 058 §3.6's "fill silence, never overwrite speech". At `Money`, with its own `provides Ord[T = Money]` beside a witness `MoneyByCurrency`, the rung answers `Money`; were the relation asked first, one fact `MoneyByCurrency over Money` would change every unselected `Ord` at `Money`, wherever it is written, and — `O` being a named slot — a `SortedSet.empty[T = Money]()` typed after it would be a `SortedSet[T = Money, O = MoneyByCurrency]` where the same call typed before it is one at `O = Money`. For a self-representing spec the rung decides nothing at a call that fixes no provider (§1), and the relation answers there. Read as one order, the rule is LEXICOGRAPHIC (the user, 2026-12-04: "at first filter default, and then pass them over preferences — or include in preferences that default is preferable"; the two are one rule): a default is above a candidate that is not one; among candidates alike in that, a ranked provider is above an unranked one; among those alike in both, the facts' order. A fact never reverses the first criterion. Taken as a plain union instead, a fact putting a non-default over a default would close a cycle at every carrier where both are candidates. So a fact that contradicts a default — a `DefaultProvider` naming `W2` at `lib_a.Money`, and a fact putting `W1` over `W2` — is ignored at that carrier and orders the two where no default does, at a `Price` both provide `Ord` for and nothing marks.

Like the default rung (058 §3.4, WI-861), the step is withheld at a named slot an enclosing signature quantified: the value flowing in already chose. At a still-unfixed binder — silence, WI-1094 — the ladder answers, and this step with it.

### 3.3 Load checks

Facts are accepted as written, and whether they decide is asked at the call (§3, step 3), where an undecided answer is an error (the user, 2026-12-04: "why we can't just accept all and then check — are we receive undecided from resolver"). So a cycle among a spec's facts is no load error: where two providers on it are candidates, neither is kept, and that is the call's error; where they never are, it decides nothing and harms nothing. And a fact that is never asked — a witness put over a carrier's own provision, which the default answers first at the one carrier where the two are candidates (§3.2) — is accepted and does nothing. Two checks stay at load, neither of them about an undecided answer:

1. A fact names two different providers of its spec, each with a provision of it; otherwise it is refused, naming the one that is not. A fact naming a sort that provides nothing of the spec is never asked about that sort, but it still ranks the other one, which changes answers in silence.
2. A later load adds no fact for a spec a sealed load declares (decided with the user 2026-12-04) (kernel-language §8.3: a later load does not change who answers a dispatch at the stdlib's types). A fact puts both its providers among the ranked ones, and a ranked provider is unordered against every ranked one no chain of facts reaches. So a program's `fact PreferredProvider(spec: Set, provider: HashSet, over: MyTreeSet)`, meant to place its provider below the stdlib's, leaves `SortedSet` and `MyTreeSet` unordered, and a call at a sort where both hold — `SortedSet` before the fact — is refused after it. A program's providers of a sealed spec therefore stay unranked: below every stdlib provider, and among themselves chosen by a bracket. Sealed bodies are typed once, so a fact admitted here would not have changed them; it would have made the program's own calls at the stdlib's types answer differently from the stdlib's, or not at all.

### 3.4 The value's type is the interface's

Decided with the user 2026-12-04, for every spec — one rule, not one per collection ("it should be one question for all interfaces"; "underlying sort is implementation details"). A value built by a call the ladder answers with no provider named — `Set.empty[T = Int64]()`, the literal `{1, 2}`, `Map.empty()` — has the spec's type, `Set[T = Int64]`; the provider chosen is held in the value's dictionary (073: a value at an abstract sort is its instance) and reached through the spec's operations. A program that wants a provider's own operations names the provider — `HashSet.empty[T = Int64]()`, or an expected type at the call — and then nothing is chosen in silence. That the provider is known when the call is typed is an optimization a code generator may use (a direct call in place of a dictionary's); it is not part of the type.

The step answers only where nobody chose, and a choice nobody wrote does not become part of a type: a later fact, or a provision that makes a condition hold (§2), changes which provider runs and never which program types. It answers library 001's Open Q 14 for its type half, for maps as for every other spec.

MEASURED on 384969ca2, the literal is typed at its provider today: `let s = {1, 2}` followed by `HashSet.insert(s, 3)` loads, so `{1, 2}` is a `HashSet[T = Int64]`; and a value at the interface is refused at a provider's operation — `asSet() -> Set[T = Int64] = {1, 2}`, then `HashSet.insert(asSet(), 3)`: "expected `HashSet[T = Int64]`, got `Set[T = Int64]`". So S2 changes the literal's type, and a program that used a literal as a `HashSet` names the provider instead.

## 4. Naming the provider at a named slot

### 4.1 `O = <sort>` names that sort's own provision — DEFINED, not removed

Decided with the user 2026-12-04: "it is a cosmetic issue". A named slot's value is a provider (058 §3.4), and the provider of a sort's own provision is the sort (058 §3.6, `spec-carrier-set.md` decision 6). `Int64` provides `Ord[T = Int64]` itself, so `SortedSet[T = Int64, O = Int64]` is the set ordered by `Int64`'s own `Ord`. It reads as "the ordering is the integers", and nothing in the spec says otherwise; the form is not wrong, it is undocumented. A construction that leaves `O` out binds it to this provider (WI-1094), and a witness is named the same way (`O = Descending`).

**At a parameter the form generalizes.** `requires E: Ord[T = E]` makes the element type also the binder of its own ordering — 079's binder on an existing parameter, adding the requirement that `E` itself provide `Ord[T = E]` — and `SortedSet[T = E, O = E]` is then the set ordered by `E`'s own `Ord`. MEASURED on 384969ca2: `one[E](x: E) -> SortedSet[T = E, O = E] requires E: Ord[T = E] = SortedSet.insert(SortedSet.empty[T = E](), x)` loads, and `SortedSet.contains(one(5), 5)` answers `true`; at a `Foo` whose `Ord` is a witness `FooOrd`, `one(foo(n: 5))` is refused ("`Foo` does not provide `Ord` — a selection of `Ord = Foo` … must name a sort that declares `provides Ord[…]`"), which is right: `Foo` has no ordering of its own. Without the binder, `-> SortedSet[T = E, O = E]` under an anonymous `requires Ord[T = E]` is refused, and the refusal itself suggests the form ("declare a requirement slot for `E` … (`requires E: <the spec above>`)", `kb/typing/slots.rs`). Nothing in the spec, the stdlib or the tests writes it.

What changes: kernel-language's named-slot section says what `O = <sort>` names, and gives the generic spelling. The 35 written uses, `sortedset.anthill`'s comments and DYA44's codec stay as they are; `stored-collection-values.md` decision A stores an ordering by sort name, and `Int64` is one.

### 4.2 A provider defined outside the type is named through a binder

The user, 2026-12-04: "it is possible that default provider of something in X defined outside X". Where the provider silence takes at `X` is a witness — marked `default provides` for a carrier it is not, or chosen by the preference relation (§3) — `O = X` does not name it (`X` is not its provider). MEASURED on 384969ca2, with `FooOrd` marked `default provides Ord[T = Foo]`:
- `SortedSet.empty[T = Foo]()` binds `O` to `FooOrd` (WI-1094), and a written type that holds the value names the witness: `built() -> SortedSet[T = Foo, O = FooOrd]` loads, and `SortedSet.contains(built(), foo(n: 5))` answers `true`;
- the generic `one[E]` of §4.1 is refused at `Foo` although `Foo`'s `Ord` has a default;
- a binder of its own, `byBinder[E](x: E) -> SortedSet[T = E, O = OE] requires OE: Ord[T = E]`, loads, and `byBinder(5)` is refused — "expected a type for 'OE', got unconstrained — use `byBinder[OE = …](…)`": every caller names the provider, `byBinder[OE = Int64](5)`;
- a sort's binder holds it for a field with nothing named: `sort Index` with `requires O: Ord[T = Foo]` and `entity idx(s: SortedSet[T = Foo, O = O])` loads, `idx(s: SortedSet.insert(SortedSet.empty[T = Foo](), foo(n: 5)))` binds `O` to `FooOrd`, and `SortedSet.contains(i.s, foo(n: 5))` answers `true`.

**The binder is the spelling.** A declaration that means "whichever provider silence takes" declares a binder for it — an operation's (`requires OE: Ord[T = E]`), a sort's (`requires O: Ord[T = Foo]`) — and writes the binder at the slot; §4.3 makes the operation's inferred at each call. A type with no declaration to hold a binder, a const's, names the provider (`O = FooOrd`) or the sort's own (`O = Int64`, §4.1).

**`Default[X]` is withdrawn** (the user, 2026-12-04). It was proposed for this case (the user, 2026-12-03, after Scala's `summon[X]`) — the provider the ladder chooses at `X`, written in a type. With §4.3 it is an unnamed binder the inferred one already is, and a construct of its own would add a form to the language (a prelude sort, or grammar) for one line saved.

A diagnostic shows a slot by the provider bound into it (`O = FooOrd`), as today.

### 4.3 An operation's named binder is inferred at the call

Decided with the user 2026-12-04: the gap measured in §4.2 is fixed here. 058 §3.4 already says a named slot left out at a call is left "to inference (the ladder, §3.2)", and WI-1094 delivered it for a construction — `SortedSet.empty[T = Int64]()` binds `O`. An operation's own binder is not inferred: `byBinder[E](x: E) -> SortedSet[T = E, O = OE] requires OE: Ord[T = E]` loads, and `byBinder(5)` is refused, "expected a type for 'OE', got unconstrained — use `byBinder[OE = …](…)`" (§4.2).

**The rule.** A named binder of an operation that the call leaves unfixed is silence, as a construction's omitted slot is (WI-1094): the ladder answers for its requirement at the call's bindings — own provision, default, preference (§3.2) — and the answer is bound into the binder, so it is part of the call's result type. `byBinder(5)` is `SortedSet[T = Int64, O = Int64]`; at `Foo`, with `FooOrd` the default, `byBinder(foo(n: 5))` is `SortedSet[T = Foo, O = FooOrd]`. Where the ladder's answer is undecided, the call is that error (§2, §3).

**Only an unfixed binder.** One the call's arguments fix is read from them — `insA(s: SortedSet[T = E, O = OE], x: E)` takes `OE` from `s`'s type (WI-20260923-WN9P8) — and one the enclosing signature quantified is forwarded, never chosen again (058 §3.4, WI-861). A bracket (`byBinder[OE = Descending](5)`) still selects.

**Later, perhaps: a notation for a sort's own provision** — `Int64.Ord` beside `O = Int64` (the user, 2026-12-04). Cosmetic, as §4.1 is; not proposed here.

## 5. What it does not decide

- A parameter's declared default (069's `sort T = ? default Int64`): a different thing — a type, not a provider — and unchanged.
- A notation for a sort's own provision (`Int64.Ord`, §4.3): later, if at all.

## 6. Stages

| Stage | What | Rows |
|---|---|---|
| **S0** | Conditions before ranking (§2): the resolver resolves every head-matching provision's conditions first; kernel-language §8.7's sentence; the sealed-dispatch refusal for a later provision that makes a sealed call's condition hold | a later load's `Hash` at a stdlib type that had none, where a sealed call's candidates would change, refused (`ChangesSealedCode`) — measured first against today's check; the `ViaRed` / `ViaBlue` probe answers 10; with neither condition met, refused naming both unmet conditions; the existing tie rows (CXR5B, wi860, wi_9wvt7) unchanged, or moved with the reason |
| **S1** | The preference relation: `PreferredProvider` in the reflect layer, its step in the ladder (§3.2), its load checks (§3.3); a call that takes no value of the spec answered by the ladder (§3); `Set`'s fact; `Set.empty()` (JFXS6). No grammar | `Set.empty()` at `Int64` a `HashSet`, running; at an `Ord`-only sort a `SortedSet`, running; at neither, refused naming both conditions; §1's `Coll` probe: `ByRed` alone answers at `Int64`, and with both providers and `fact PreferredProvider(spec: Coll, provider: ByRed, over: ByBlue)`, `ByRed` answers at `Int64` and `ByBlue` at `String`; a program's unranked provider changes no answer a ranked one gives; a cycle among two candidates an error at the call, and one among providers never candidates together accepted; a fact naming a non-provider refused; a later load's fact for `Set` refused; a default answers before a fact contradicting it; CXR5B's bracket rows unchanged |
| **S2** | The set literal reads the ladder; the typer's ladder (`set_construction_of`, `declared_element_type`'s rung) retired | the literal typed at the interface, `Set[T = Int64]` (§3.4); the literal's rows (QCJ0B, C77F3, DYA44) unchanged where they use it as a `Set`, and rewritten to name the provider where they use it as a `HashSet` |
| **S3** | §4.1 documented (kernel-language's named-slot section); an operation's unfixed named binder inferred at the call (§4.3) | `requires E: Ord[T = E]` with `O = E` answers at `Int64` and is refused at a witness-ordered `Foo`; the 35 uses of `O = Int64` unchanged; §4.3: `byBinder(5)` answers with `O = Int64`, `byBinder(foo(n: 5))` with `O = FooOrd`, an `OE` an argument fixes is read from it (WN9P8's rows unchanged), a bracket still selects, and an undecided ladder at the binder is the call's error |
| **S4** | `Map`'s fact (with 001 phase 2b, 7ZGNY) | 001's default-map rows |

## 7. Open questions

1. **A preference at an instance of the spec** — `PreferredProvider(spec: Set[T = MyKey], provider: SortedSet, over: HashSet)`, the more specific fact winning — would let an element type choose its own provider without reaching into the stdlib's order. Not proposed: specificity ranks provisions, as today (the user, 2026-12-04); recorded as the extension that would.
