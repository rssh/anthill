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

## Changes

### 2026-12-04T17:14:00Z — feedback — user

EXTERNAL REVIEW 2026-12-04, answered with the user the same day (078 §3 and §6 S1 amended). (1) THE PREFERENCE STEP IS A DIRECT WINNER TEST: the winner is the one candidate above every other remaining candidate and below none (ranked above unranked; among ranked, a chain of facts). Anything else is the error. Dropping every candidate another is above, then taking what is left, is wrong: with facts A over B, B over A, C over D at candidates A, B, C it picks C, which no fact puts above A or B. Add that three-candidate row. (2) A LEFT-OUT SLOT IS FILLED AGAINST ALL ITS REQUIREMENTS: where SortedSet is asked as a provider of Set, O is filled against both the sort's O: WeakOrd[T] and the provision's O: Ord[T] together. MEASURED on 384969ca2 with a hashless Key having its own coarse WeakOrd and a witness Full providing Ord[T = Key]: SortedSet.empty[T = Key]() takes the coarse order (size 1 for two keys differing in the other field), [O = Full] gives size 2 and is a Set. Filled from WeakOrd first, O would be Key and the condition would fail. A direct SortedSet.empty[T = Key]() keeps the weaker requirement. (3) THE UNRANKED GUARANTEE HOLDS AMONG CANDIDATES SPECIFICITY LEAVES TIED: a program's more specific provides Set[T = MyKey] answers at MyKey before the facts are asked. Test both an equal-head and a more-specific extension. (4) Set.insert(Set.empty(), 1) RUNS (the user): the inner call is answered at what the enclosing call fixes (T = Int64 from 1), still statically; a sibling argument is the same call, not spec-carrier-set's d10. MEASURED today: HashSet.insert(HashSet.empty(), 1) loads; Set.insert(HashSet.empty(), 1) is refused (Hash[T = HashSet.T] cannot be supplied, the inner T not fixed in time); Set.insert(Set.empty(), 1) is refused as ambiguous. S1 makes the type checker apply the enclosing call's other bindings before choosing the inner provider, and tests that exact expression.

### 2026-12-04T20:06:19Z — feedback — user

SECOND REVIEW (session anthill-52), 2026-12-04, answered with the user (078 §3, §3.2, §3.3 and §6 S1 amended). (1) GENERIC BODY: inside mk[E]() requires Ord[T = E], Hash[T = E] is not available (the body relies only on what its signature requires), so Set.empty[T = E]() there is a SortedSet at every call, Int64 included; with requires Hash[T = E] added it is a HashSet. (2) DEFAULT ASKED PER CANDIDATE: each tied candidate is asked whether the default relation names it at the place its own provision is for (its carrier), not once at the call's place. Where the call fixes the place nothing changes; at Set.empty() both providers are defaults and the fact decides. default_among_candidates asks at each candidate's carrier. (3) A FACT IS ABOUT ITS OWN SPEC: ranked is computed per the goal's spec, so an Ord fact does not order its providers at a WeakOrd goal. Load check 1 counts a provider that answers through a refining provision (Full writing only provides Ord is a provider of WeakOrd). (4) THE GATE: the default and preference steps sit under DefaultRung. Consult asks both; Withhold asks neither (specificity still ranks); Unranked applies no ranking, only a sole provider answers. Locality (WI-857) comes after specificity and before the default. The relation orders providers, so two tied provisions of one provider stay tied. (5) let s = Set.empty() followed by Set.insert(s, 1) stays refused (d10); the repair is Set.empty[T = Int64](). ADDED ROWS: per-candidate default; Ord fact vs WeakOrd goal; the generic body; Unranked and dictionary locality; Set.empty[Set = HashSet, T = Int64]() loads.

### 2026-12-04T20:45:01Z — feedback — user

DECIDED WITH THE USER 2026-12-04 (anthill-52's re-review, point 2): AT A PROVIDER'S OWN NAMED SLOT INSIDE A DICTIONARY, THE DEFAULT AND THEN THE FACTS ANSWER, as at a call ('both should be used'). DefaultRung::Withhold is retired. Its one remaining use was rung_for_dep, a slot like LexFst's OA: Ord[A] one level inside the resolution tree, and nobody chose that slot. 058 §3.4 is amended (WI-861's withholding goes). A value that carries the slot is still read first (WI-456 carried_slot, WN9P8), and a value's uncarried choice is Unranked. wi870's control a_bare_pin_leaves_the_witnesss_own_sub_goal_ambiguous MOVES: a bare [WeakOrd = LexFst] now orders OA by Int64's own Ord. ADDED ROWS: that control moved, with the reason; over lib_a.Money with MoneyByAmount over MoneyByCurrency, LexFst's OA is MoneyByAmount; a written slot still selects, by name or by position. MEASURED on 384969ca2: [WeakOrd = LexFst[Int64, Int64, Descending, Descending]] answers as the named form; WeakOrd.compare[LexFst[...]] without the key binds WeakOrd's T and is refused.

### 2026-12-05T02:31:26Z — feedback — user

DECIDED WITH THE USER 2026-12-05 (anthill-52's re-review, point 4): REQUIREMENTS OF UNRELATED SPECS ON ONE SLOT ARE NOT RANKED. 079 admits a condition like provides Set[T] :- O: Hash[T] beside the sort's O: WeakOrd[T] (079 §2, unchanged). Filling O there asks for a provider of both, which neither spec's default or facts rank. One answer is chosen; more than one is Ambiguous, §2's error, naming them, and the repair writes O. A refinement chain (WeakOrd, Ord) stays one goal at the strongest spec, ranked as before. ADDED ROW: TreeHashSet at a Name that CaseInsensitive and ByLength each order and hash. Set.empty[Set = TreeHashSet, T = Name]() is refused naming both, whatever each spec's default says. With one provider of both it answers, and a written O selects.

