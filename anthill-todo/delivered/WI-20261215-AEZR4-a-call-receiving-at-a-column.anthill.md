## Attributes

- id: WI-20261215-AEZR4-a-call-receiving-at-a-column
- created: 2026-12-15T11:13:25Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-16T05:36:57Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

THREE READERS STILL READ A PROVISION'S BINDING AT THE RECEIVER'S OWN SLOTS, AND REFUSE CALLS THE PROVISION COVERS (agreed with the user 2026-12-15; widened from the `unswap` refusal it was filed for, when WI-20260929-05ZQE moved kernel-language §8.7 to "a provision holds at every choice of its provider's type-vars"). Both are over-strict, not unsound: the provider matcher and the member rule refuse what they would wrongly admit. MEASURED on 05ZQE's tree:

1. THE CALL BINDER — WI-593's `substitute_carrier_params` over `parameterized_vid_bindings` (typing/carrier.rs; 14 sites in bridge.rs, carrier.rs, constructor.rs, selection_dictionary.rs) — puts the receiver's type argument in for each of the carrier's type-vars, by name. That is the choice the receiver is only where the carrier binding writes the type-var at its own slot. (a) Over `sort Swap { sort From = ?  sort To = ?  operation swap(x: From) -> To  operation unswap(y: To) -> From }` and `Pair[A, B] provides Swap[From = Self, To = Pair[A = B, B = A]]` (members `swap(x: Self) -> Pair[A = B, B = A]` and `unswap(y: Pair[A = B, B = A]) -> Self`), `Swap.swap(p)` over a `Pair[A = Int64, B = String]` answers 7, but `Swap.unswap(q)` over a `Pair[A = String, B = Int64]` is refused at load, "requirement `Swap[From = Pair[A = String, B = Int64], To = Pair[A = String, B = Int64]]` cannot be supplied": `From` read as the receiver's own type, where the choice the receiver is (`B = String, A = Int64`) makes it `Pair[A = Int64, B = String]` (same message on 98f63b20). (b) Over `sort Rel { sort C = ?  sort D = ?  operation op(c: C, d: D) -> Int64 }` and `Car[V, W] provides Rel[C = Car[V = Int64, W = V], D = V]` (member `op(c: Car[V = Int64, W = V], d: V) -> Int64 = 4`), `Rel.op(car(v: 1, w: "s"), "t")` is refused, "op.d (op-arg): expected Int64, got String": `D` read at the receiver's `V` slot, where at that `Car` `V` is `String` (it stands in `W`'s slot).

2. THE PROVIDER MATCHER'S BARE CARRIER at the carrier column (`match_candidate_against_goal`, typing/candidates.rs, the self-provides alignment before arm (3)) aligns a bare provider head with the goal's slots. `Wrap[T] provides Storage[C = Wrap, Val = T]` over a spec with no operation answers a `Wrap[T = Int64]` only at `Val = Int64`, so `k[P](x: P, s: P.Val) -> Int64 requires Storage[C = P] = 3` refuses `k(wrap(v: 1), "s")` ("k.s (op-arg): expected Int64, got String"), which the provision covers at `T = String` (a bare `Wrap` is any `Wrap`, proposal 070 §1.3). The derived `PartialEq`/`Eq` rows are written with the bare head and rely on the alignment (their conditions name the provider's type-vars): they would be generated at `Self`, and the stdlib's bare provision heads audited.

3. A PROJECTION OFF A CONCRETE CARRIER, READ BY AGREEMENT — `unowned_member_bindings` → `provision_lends_binding` (typing/projection.rs), and on the member's side of the member rule `ProjectionReader::read_unowned` (typing/signature.rs), which reads a member's own `c.Val` as its body does — takes the slot by name. Over `Car[V, W] provides Storage[C = Car[V = Int64, W = V], Val = V]`, `operation f(c: Car[V = Int64, W = String], k: c.Val) -> Int64 = 6` refuses `f(car(v: 1, w: "s"), "t")` ("f.k (op-arg): expected Int64, got String") and takes `5`, where at that `Car` `V` is `String`; and behind `Storage.get(c: C, k: c.Val)` a member written as the spec, `get(c: Car[V = Int64, W = V], k: c.Val)`, is refused, "parameter 2 (`k: c.Val`) takes less than the spec's" — the spec's side reads `c.Val` at the choice since 05ZQE (`ProjectionReader::at_choice`), its own side at the slot. The member side and the body's reader must move TOGETHER: read at the choice on the member side alone, a member typing `k` at the slot in its body would be admitted and a call at the choice pass it the other type (05ZQE kept them together, and says so at `read_unowned`). A spec call off such a projection is refused at load by the provider matcher, which reads the row at each choice — MEASURED.

WANTED: each reader takes the carrier's type-vars from the carrier binding MATCHED against the receiver, not from its slots by name — `Swap.unswap(q)` answers 9 (`match Swap.unswap(q) case pair(n, s) -> n`), `Rel.op(car(v: 1, w: "s"), "t")` answers 4, `k(wrap(v: 1), "s")` answers 3, `f(car(v: 1, w: "s"), "t")` answers 6, the `k: c.Val` member is admitted; a `Self` binding, `Swap.swap(p)` and the derived equalities unchanged. ACCEPTANCE: each row driven to its value, a back-out measured for each reader, families green, full workspace green via rustland/scripts/test.sh.

## Changes

### 2026-12-16T05:36:22Z — feedback — user

CORRECTION (measured while fixing, decided with the user 2026-12-15/16). Reader 2's row was misattributed: `Storage` there declares no operation, so it has no carrier column and the matcher's arm (2.5) never reached it; `k(wrap(v: 1), "s")` was refused by the call binder (reader 1), which read `Val` at the receiver's `T`. Read at the choice, the bare `C = Wrap` fixes no `T`, so `P.Val` is open between provisions, and the call stays REFUSED, as the same call is behind a written `Val = ?` (G36KK) — user: 'we do not know what P.Val is'. Written in the requirement (`kk[P, V](x: P, s: V) requires Storage[C = P, Val = V]`) it answers 3. Arm (2.5) is reached by a spec WITH an operation: `Storage.get(wrap(v: 1), "s")` over `get(s: C, k: Val)` was refused, and answers 3 with the arm removed. Also decided 2026-12-16: a provider type-var that a provision's condition, or its sort's requires, contains and none of its bindings contains is fixed only by a bracket naming the provider at it (`Rel.mix[Rel = Car[V = String]](x, y)`, the WI-5CZ9F named provider); a declaration-time refusal was tried and dropped, since such a bracket makes the provision usable.

