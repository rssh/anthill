# 078: A spec declares its default providers, each under the requirements it needs — and a named slot no longer names its own carrier

## Status: Draft (2026-12-03), written with the user after WI-20261015-H6323, while amending WI-20261203-JFXS6. Nothing is built. Decided in the discussion: the default is DECLARED IN THE STDLIB, not a rule of the typer; each row WRITES the requirements it depends on (a bare list of providers hides why one is chosen); the word `default` keeps one meaning; no entity is added whose only role is to stand for "the obvious provider"; the spelling `O = Int64` — a named slot bound to the element type itself — is REMOVED; a row's condition only LICENSES, as every `:-` does, and a slot the row leaves out is filled as at a construction (2026-12-04: a condition that defined a slot would be a new mechanism, §3.1); a provision's conditions are asked BEFORE candidates are ranked, so a provision whose condition fails is no candidate (2026-12-04, §2). Open questions in §7.

## Amends: [058](058-modular-instances.md) §3.2 (the dispatch ladder ranks candidates whose conditions hold, §2) and §3.6 (a spec's default provider: one unconditional row per carrier), kernel-language §8.7 (*At most one default per carrier*, *Which one a call gets*) and its named-slot section (*omitting it means two different things*).

## Relates to: library/[001-map](library/001-map.md) §Key discipline and Open Q 14 (the default map, decided for maps 2026-11-17), WI-20261203-JFXS6 (`Set.empty()`), WI-20261118-7ZGNY (001 phase 2b, `Map.empty()`), WI-20261122-CXR5B (the ambiguity refusal and its bracket repair), WI-20260926-QCJ0B and WI-20261130-C77F3 (the set literal's ladder), WI-1094 (an omitted slot at a construction is bound), [069](069-parameter-defaults.md) (a parameter's declared default — not this), `docs/design/stored-collection-values.md` decision A (orderings stored by sort name).

## 1. The problem

**A program cannot say which provider builds a value of a spec when it names none.** `Set` has two providers, `HashSet` and, since C77F3, `SortedSet`. `Set.insert(Set.empty(), 1)` is refused as an ambiguous dispatch, and the repair the refusal offers does not load (JFXS6, measured on ce2c0d1de): `Set.empty[Set = HashSet]()` leaves `Hash[T]` unresolved, and `Set.empty[Set = HashSet, T = Int64]()` is refused at `Set`.

**The answer exists, but as code in the typer.** The set literal is built by a ladder — `HashSet` where the element type provides `Hash`, else `SortedSet` where it provides `Ord` (QCJ0B, C77F3; `typing::set_construction_of`, `declared_element_type`) — and `{}` at `Set[T = Int64]` builds an empty `HashSet` (measured). The ladder is written in Rust, so the stdlib cannot state it, a program's own spec cannot have one, and `Set.empty()` does not consult it.

**Maps need the same answer.** Library 001 decided (user, 2026-11-17): "`Map.empty()` at `K = String` is a hash map, and at a key sort that provides `Ord` and writes no `hash`, a sorted map". Phase 2b (7ZGNY) builds it.

**058's default cannot express it.** A spec has at most one default provider per carrier, unconditional. The ladder is conditional (on the element type's instances) and ordered (at `Int64`, which has both `Hash` and `Ord`, both providers hold, and `HashSet` must win). Two unconditional defaults would be `AmbiguousDefaultProvider`.

**The ladder's `SortedSet` rung has no honest spelling.** Its ordering slot `O` (`requires O: WeakOrd[T]`) holds a provider. The element's own ordering is provided by the element type itself, so today it is written `SortedSet[T = Int64, O = Int64]` — which reads as "the ordering is the integers". No section of the spec defines this form: it is the consequence of two rules (a construction that leaves a slot out binds the ladder's answer into it, WI-1094; a silent dispatch takes the carrier's own provision, 058), written out in 35 test uses and `sortedset.anthill`'s comments, and carried by DYA44's codec.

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

**The rule.** A candidate for a goal is a provision whose head matches it and whose conditions — its `:-` and its provider's own `requires`, at the goal's bindings — resolve. Every head-matching provision's conditions are resolved before any ranking, and one whose conditions do not resolve is no candidate. The ranking (bracket, own provision, specificity, default) and the `Ambiguous` refusal apply to the candidates that remain: above, `ViaBlue` is none, and `ViaRed` answers 10. A condition whose own resolution ties is no failure of the candidate: the tie is the refusal, as a sub-goal's is today, rather than the candidate dropped in silence.

It is the choice Scala makes for implicits — a candidate whose own implicit parameters are not found is not eligible, and ambiguity counts eligible candidates — where Haskell commits on the instance head and checks the context after, which makes the program above an overlap error there.

**What it changes.**
- kernel-language §8.7, *Which one a call gets*: candidates are counted once their conditions hold.
- Where no candidate remains, the refusal names each head-matching provision with its unmet condition; today it names the chosen one's (WI-869).
- Every head-matching candidate's conditions are resolved, not only the winner's — work paid only where two or more heads match.
- A later load that makes a condition hold makes its provision a candidate at calls typed after it. At the stdlib's types the seal forbids such a load; at a program's own, §7 Q4.

**Why the default block needs it.** A row's requirement (§3) is a goal like any other: `Hash[T]` must not tie on a conditional `Hash` provider whose condition fails at `T`.

## 3. A spec's `default` block

A spec declares, in its own body, the providers that build its values when a call names none — in order, each under the requirements it needs:

```anthill
sort Set
  sort T = ?
  …
  default
    HashSet[T]   :- Hash[T]
    SortedSet[T] :- Ord[T]
  end
end
```

Read as written: by default a `Set` of `T` is a `HashSet` where `T` has a `Hash`, and otherwise a `SortedSet` where `T` has an `Ord`. A row's condition may also be written with the keyword, `HashSet[T] :- requires Hash[T]` — after `:-` it is optional and accepted everywhere ([079](079-requirement-binders-one-keyword.md) §3).

**A row** is a provider applied to the spec's parameters, and the requirements under which it is the default, written as a clause's are, the keyword `requires` optional (079). The condition only LICENSES the row — it says why the row applies, as every `:-` does (a provision's condition, a rule's guard) — and gives no slot a value. A slot of the provider the row leaves out is filled as at a construction that leaves it out (WI-1094): `SortedSet[T]`'s `O` is bound by resolving `SortedSet`'s own `requires O: WeakOrd[T]`, which at `Int64` finds `Int64`'s own provision. Nothing writes a provider's value, and no `O = T` appears.

**The choice.** Where a call must choose a provider of the spec and nothing selects one, the first row whose requirements resolve at the call's types, and whose provider's provision of the spec then holds with its left-out slots filled, is chosen. At `Int64` (both `Hash` and `Ord`) that is `HashSet`; at a sort that provides `Ord` and no `Hash`, `HashSet`'s row does not resolve and `SortedSet`'s does; at a type with neither, no row resolves and the call is refused, naming each row's requirement. Which provider fills a left-out slot is the construction's ordinary resolution (058's ladder, over candidates whose conditions hold, §2): where two tie and none is the default, the call is refused naming the tie (§7 Q6) rather than passed to the next row; where the one found does not meet the provider's provision — a `WeakOrd` at `O` where `SortedSet` is a `Set` only at a full `Ord` (C77F3) — the row does not hold.

**Where it is consulted.** Only where a provider must be chosen with no value to dispatch on:
- an unselected call of a spec's operation that takes no value of the spec — `Set.empty()` (JFXS6), `Map.empty()` (7ZGNY);
- the set literal — `{}` and `{1, 2}` — once its ladder is retired for the block (§6, S2);
- a value read at the interface where nothing stored names its provider (a hand-written data file's `{1, 2}` at `Set[T = Int64]`; `stored-collection-values.md` A stores a provider's value with its type, so a written file is the case left).

Never on a value: `Set.insert(s, x)` is answered by `s`'s provider, and a two-set operation by its first argument's.

**What it is not.** It does not rewrite a call, and it changes no other mechanism: 058's per-carrier default rows, specificity, a written bracket (`[Set = SortedSet]`) and dispatch on a value answer as before. The block answers only where those leave a call with no provider — where it is refused today.

**Load checks.**
1. A row's requirements make its provider's provision of the spec hold at the row's parameters, its left-out slots filled as at a construction. `SortedSet[T] :- Ord[T]` is accepted: under `Ord[T]` the slot `O`, filled from `SortedSet`'s `requires O: WeakOrd[T]`, is `T`'s own provision, a full `Ord`, which `provides Set[T = T] :- O: Ord[T]` asks. `SortedSet[T] :- Hash[T]` is refused — it would name a default that fails at every call.
2. A row names a provider of this spec; a provider is named as anywhere (an import), and the stdlib's rows name providers in other files of the same load.
3. One `default` block per spec. A later load adds no row to a sealed spec's block (kernel-language §8.3: a later load does not change who answers a dispatch at the stdlib's types).

### 3.1 Why a row's condition does not bind a slot

An earlier draft wrote `SortedSet[T, O] :- require O: Ord[T]`: `O` introduced on the left, given its value by the condition on the right. The language has that only where a `requires` clause is a DECLARATION's: an operation's clause binds its own type parameters from the carrier's provision (WI-70XVH, kernel-language "The clause **determines** as well as licenses": `map[Sc, S, EffS](s: Sc, …) requires Iterable[C = Sc, Element = S, E = EffS]` grounds `S` and `EffS` over a `List[T = Int64]`), and a construction binds a named slot it leaves out (WI-1094). Every `:-` only asks: a provision's condition (`provides Set[T = T] :- O: Ord[T]` tests the provider the carrier's type already fixed at `O`), and a rule's guard (060.1 §9: a rule's type parameters are fixed at each citation, never by its body). A row whose condition defined a slot would be the first `:-` that does — a new mechanism. Leaving the slot out and filling it as a construction does needs none.

## 4. Removing `O = <its own carrier>`

A named slot's value is a provider. Writing as that value the type whose own provision provides the slot's spec — `SortedSet[T = Int64, O = Int64]` — is refused at load, naming what to write instead (§4.1).

**Where the form arises today and what replaces it there:**
- A construction that leaves `O` out (`SortedSet.empty[T = Int64]()`) binds the slot (WI-1094). It still does — to the provider the resolution finds — and the value's type holds that provider; it is never written.
- The default block (§3) leaves `O` out; it is filled as at a construction.
- A diagnostic that shows such a type shows the slot by what bound it (§7, Q3).

### 4.1 What a program writes for "ordered by `T`'s own `Ord`" — OPEN

A written type needs a spelling where it states the natural ordering: a return type (`operation s123() -> SortedSet[T = Int64, O = Int64]`), a field, an annotation. MEASURED on bcc9b01c5, neither spelling the language already has works:
- **A named requirement at a concrete type.** `operation s12() -> SortedSet[T = Int64, O = OI] requires OI: Ord[T = Int64] = SortedSet.insert(…SortedSet.empty[T = Int64]()…)` is refused twice: the body's construction binds `O` to `Int64`'s own provision, which does not meet `?OI` ("expected `SortedSet[T = Int64, O = ?OI]`, got `… O = Int64`"), and `OI` is a type parameter every caller must fix ("expected a type for 'OI', got unconstrained — use `s12[OI = …](…)`").
- **The slot left out.** `operation s12() -> SortedSet[T = Int64]` loads, and the first call on its value is refused: "the carrier's type leaves named slot `O` … universally quantified … Write `O` in the type, or declare a named slot for it on the enclosing declaration" (WI-1094).

Candidates, each within the decisions above (no new entity, `default` with one meaning):
- **(a) A named requirement at a concrete type is resolved where it is declared.** `requires OI: Ord[T = Int64]` on `s12` names the provider the resolution finds at `Int64`, as the default block's `require` does; it is no type parameter a caller fixes, and the body's construction binds `O` to the same provider. The spelling is the one a sort already uses for a parametric `E` (`first(s: SortedSet[T = E, O = OE])` under `requires OE: Ord[E]`), at a concrete type.
- **(b) A requirement written in the type argument.** `SortedSet[T = Int64, O: Ord[T = Int64]]` — the default row's `O: Ord[T]` written where the slot is. Shorter, and new syntax in a type.
- **(c) `Default[X]` — the provider the resolution finds for `X`** (the user, 2026-12-03, after Scala's `summon[X]`). `SortedSet[T = Int64, O = Default[Ord[T = Int64]]]` is the set ordered by `Int64`'s own `Ord`; `SortedSet[T = T, O = Default[Ord[T = T]]]` the same at a parameter. One form for every spec, not an entity per provider; `default` in its one meaning, the provider taken when the program names none. At a ground argument it is resolved where it is written; at an argument holding a parameter it is a requirement of the enclosing declaration, as a `requires` is, and resolved at each instance. It is also how a construction that leaves `O` out shows its bound slot (Q3), and how a stored value names the element's own ordering (§4.2). A default row does not need it: the row leaves `O` out (§3).

### 4.2 What else reads the form

- C77F3's slot condition `provides Set[T = T] :- O: Ord[T]` reads the provider at `O`; it does not write the form and is unchanged.
- DYA44's codec writes a `SortedSet` chain's `empty[T = Int64, O = Int64]()`; the chain is retired by `stored-collection-values.md` (B7W00). That document's decision A stores "orderings by sort name": the element's own ordering then needs the spelling §4.1 chooses — under (c), `Default[Ord[T = Int64]]`, a name and no function.
- 35 written uses in tests, and `sortedset.anthill`'s comments, are rewritten to §4.1's spelling.

## 5. What it does not decide

- The type of the value a default builds — the provider's (`HashSet[T = Int64]`) or the interface's (`Set[T = Int64]`, the provider in its dictionary). That is 001's Open Q 14, decided once for `Set` and `Map` (§7, Q2).
- A parameter's declared default (069's `sort T = ? default Int64`): a different thing — a type, not a provider — and unchanged.

## 6. Stages

| Stage | What | Rows |
|---|---|---|
| **S0** | Conditions before ranking (§2): the resolver resolves every head-matching provision's conditions first; kernel-language §8.7's sentence | the `ViaRed` / `ViaBlue` probe answers 10; with neither condition met, refused naming both unmet conditions; the existing tie rows (CXR5B, wi860, wi_9wvt7) unchanged, or moved with the reason |
| **S1** | The `default` block: grammar (tree-sitter, rustland, scaland's parser), its load checks, the choice at an unselected call with no value to dispatch on; `Set`'s rows; `Set.empty()` (JFXS6) | `Set.empty()` at `Int64` a `HashSet`, running; at an `Ord`-only sort a `SortedSet`, running; at neither, refused naming both rows' requirements; a row whose requirement does not make its provider's provision hold, refused; CXR5B's bracket rows unchanged |
| **S2** | The set literal reads `Set`'s block; the typer's ladder (`set_construction_of`, `declared_element_type`'s rung) retired | the literal's rows (QCJ0B, C77F3, DYA44) unchanged |
| **S3** | `O = <its own carrier>` refused; §4.1's spelling; the 35 uses rewritten; the codec and B7W00 read it | the form refused naming the spelling; every rewritten row unchanged |
| **S4** | `Map`'s block (with 001 phase 2b, 7ZGNY) | 001's default-map rows |

## 7. Open questions

1. **The block's spelling.** `default … end` inside the spec, rows `Provider[params] :- …`, the condition's keyword optional (079). The word is the one 058 uses for a default provider (`default provides`), in the same meaning: the provider taken when the program names none.
2. **The type of a default's value** (001 Open Q 14): the provider's or the interface's.
3. **§4.1:** (a), (b) or (c) — and how a diagnostic shows a slot bound by a requirement, which (c) answers by the same spelling. For (c): what `Default[X]` resolves to where `X` has two providers and none is the default (proposed: refused there, as the requirement is).
4. **A later load that adds `Hash` to an earlier sort** flips the default for that sort at call sites typed after it, while sites typed before keep `SortedSet`: two sets equal by `sameElements`, iterating in different orders. Refuse such a load (as a sealed load refuses a later change to its bodies), or accept it?
5. **Order against 058's per-carrier default.** Proposed: the block is asked only where 058's rows leave the call with no provider, so a carrier's own provision or a `DefaultProvider` row still answers first. Is there a case where the block should answer first?
6. **A row whose requirement ties.** If `T` has two `Hash` providers that tie (after §2) and neither is the default, the `HashSet` row neither holds nor fails. Proposed: the call is refused naming the tie; only a row whose requirement has no candidate moves on to the next row, so an ambiguity is never hidden by a later row.
