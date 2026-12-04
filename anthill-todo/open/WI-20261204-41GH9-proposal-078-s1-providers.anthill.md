## Attributes

- id: WI-20261204-41GH9-proposal-078-s1-providers
- created: 2026-12-04T16:36:24Z

- status: Open
- status_agent: user
- status_at: 2026-12-04T16:36:24Z

- acceptance: cargo-test

- depends_on: WI-20261204-HHHCD-proposal-078-s0-a-provision-is

- tags: proposal-078

## Description

PROPOSAL 078 S1: PROVIDERS ORDERED BY PREFERENCE FACTS, AND `Set.empty()` ANSWERED BY THE LADDER (docs/proposals/078-conditional-default-providers.md §3, §3.2–§3.4, §6 S1; decided with the user 2026-12-04). Needs S0 (conditions before ranking).

THE RELATION. `entity PreferredProvider(spec: Symbol, provider: Symbol, over: Symbol)` in `stdlib/anthill/reflect/typing.anthill`, beside `DefaultProvider`; no grammar. A provider some fact of a spec names (as `provider` or `over`) is RANKED, every other UNRANKED. The stdlib writes `fact PreferredProvider(spec: Set, provider: HashSet, over: SortedSet)`.

THE LADDER, lexicographic: a written bracket; the candidates (S0); specificity between provisions, as today; 058's default rung — a default is preferred over a candidate that is not one: where one or more tied candidates are defaults the rest are dropped, and exactly one answers; then the facts — ranked above unranked, then the facts' transitive order; one kept answers; none kept (ordered both ways) or two or more is an ERROR at the call, naming them and the fact that would order them. Withheld, as the default rung is, at a named slot an enclosing signature quantified (058 §3.4, WI-861). A fact never displaces a carrier's own provision: the default rung answers first.

LOAD CHECKS, only two (facts are otherwise accepted as written and checked at the call — a cycle is no load error): a fact names two different providers of its spec, each with a provision of it; a later load adds no fact for a spec a sealed load declares.

A CALL WITH NO VALUE OF THE SPEC. An unselected call of a spec's operation that takes no value of the spec — `Set.empty()` — is answered by the ladder. MEASURED on 384969ca2 over a self-representing `Coll` (`empty() -> Self`) with providers `ByRed` (requires `Red`) and `ByBlue` (requires `Blue`): `Coll.empty[T = Int64]()` is refused as ambiguous with or without `default provides` on `ByRed` (each provider is the default at its own carrier); at `String`, where `ByRed`'s requirement fails, still ambiguous; with `ByRed` alone, refused as naming no provider. A call that fixes too little for the conditions to be decided (`Set.empty()`, nothing fixing `T`) stays an error. The chosen `SortedSet`'s `O` is filled as at a construction (WI-1094).

THE VALUE'S TYPE IS THE INTERFACE'S (§3.4): `Set.empty[T = Int64]()` is a `Set[T = Int64]`, its provider held in its dictionary; a program that wants `HashSet`'s own operations names `HashSet`.

ACCEPTANCE (every row driven, its back-out named at its site): `Set.empty()` at `Int64` a `HashSet`, running; at an `Ord`-only sort a `SortedSet`, running; at neither, refused naming both conditions; the `Coll` probe: `ByRed` alone answers at `Int64`, and with both providers and `fact PreferredProvider(spec: Coll, provider: ByRed, over: ByBlue)`, `ByRed` at `Int64` and `ByBlue` at `String`; a program's unranked provider changes no answer a ranked one gives; two candidates the facts order both ways an error at the call, a cycle among providers never candidates together accepted; a fact naming a non-provider refused; a later load's fact for `Set` refused; a carrier's own provision answers before a fact putting a witness over it; `Set.empty[T = Int64]()` typed `Set[T = Int64]` (`HashSet.insert` on it refused); CXR5B's bracket rows unchanged. A full-workspace run after /code-review.

