## Attributes

- id: WI-20261204-CTY8H-proposal-078-s3-an-operation-s
- created: 2026-12-04T16:36:35Z

- status: Open
- status_agent: user
- status_at: 2026-12-04T16:36:35Z

- acceptance: cargo-test

- tags: proposal-078

## Description

PROPOSAL 078 S3: AN OPERATION'S NAMED BINDER THE CALL LEAVES UNFIXED IS INFERRED BY THE LADDER, and `O = <sort>` is documented (docs/proposals/078-conditional-default-providers.md §4.1–§4.3, §6 S3; decided with the user 2026-12-04; `Default[X]` withdrawn in its favour). 058 §3.4 says a named slot left out at a call is left "to inference (the ladder)"; WI-1094 delivered it for a construction (`SortedSet.empty[T = Int64]()` binds `O`), not for an operation's own binder.

MEASURED on 384969ca2: `byBinder[E](x: E) -> SortedSet[T = E, O = OE] requires OE: Ord[T = E]` loads, and `byBinder(5)` is refused — "expected a type for 'OE', got unconstrained — use `byBinder[OE = …](…)`"; `byBinder[OE = Int64](5)` loads. With `FooOrd` marked `default provides Ord[T = Foo]`, `SortedSet.empty[T = Foo]()` binds `O` to `FooOrd`, and a sort's binder holds it for a field with nothing named (`sort Index` with `requires O: Ord[T = Foo]`, `entity idx(s: SortedSet[T = Foo, O = O])`: `SortedSet.contains(i.s, foo(n: 5))` answers true).

THE RULE. A named binder of an operation that the call leaves unfixed is silence, as a construction's omitted slot is: the ladder answers for its requirement at the call's bindings (own provision, default; S1's preference facts once S1 lands) and the answer is bound into the binder, part of the call's result type. Only an UNFIXED binder: one the arguments fix is read from them (WI-20260923-WN9P8), one the enclosing signature quantified is forwarded (058 §3.4, WI-861), a bracket still selects; an undecided answer is the call's error.

DOCUMENTATION (§4.1, "a cosmetic issue"): kernel-language's named-slot section says that `O = <sort>` names that sort's own provision — the provider of an own provision is the sort (058 §3.6, spec-carrier-set decision 6), so `SortedSet[T = Int64, O = Int64]` is ordered by `Int64`'s own `Ord` — and gives the generic spelling, `requires E: Ord[T = E]` with `O = E` (MEASURED: loads and answers at `Int64`, refused at a `Foo` whose `Ord` is a witness; nothing writes it today). The 35 uses of `O = Int64` stay.

ACCEPTANCE (every row driven, its back-out named at its site): `byBinder(5)` answers with `O = Int64`; `byBinder(foo(n: 5))` with `O = FooOrd`; an `OE` an argument fixes is read from it (WN9P8's rows unchanged); `byBinder[OE = Descending](5)` selects; an undecided ladder at the binder is the call's error; the `E: Ord[T = E]` rows above; the field row (passes before and after by design — say so at its site). A full-workspace run after /code-review.

## Changes

### 2026-12-04T20:24:49Z — feedback — user

REVIEW (session anthill-52), 2026-12-04, answered with the user (078 §3.4, §4.3 and §6 S3 amended). A NAMED SLOT FILLED IN SILENCE IS WHERE A FACT CAN CHANGE A TYPE. The answer bound into the binder is the ladder's, so a PreferredProvider fact, or a provision that makes a condition hold, can change it. A written type naming the earlier provider then stops typing: with built() -> SortedSet[T = Foo, O = FooOrd], a fact putting another witness over FooOrd makes built's body a load error naming both. This is loud, and the seal bounds it: only an edit to the program's own facts or provisions changes it. A program meaning 'whichever provider silence takes' writes the binder, which follows. ADDED ROW: a fact that changes the provider the ladder binds at a named slot makes a written type naming the earlier one a load error naming both, while the binder spelling follows. The value's own type (Set[T = ...]) never changes; that guarantee of §3.4 holds for the spec's position only.

