## Attributes

- id: WI-20261130-VB19N-a-rule-body-hands-a-provider-s
- created: 2026-11-30T20:57:19Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T20:57:19Z

- acceptance: cargo-test

- tags: proposal-068

## Description

A RULE BODY HANDS A PROVIDER'S PLAIN VALUE TO A PLACE TYPED BY THE SPEC IT PROVIDES: the result of a spec call a provider's member answers, and a variable bound to a provider's value, reach `Set`'s dispatch unpaired, so `Set.intersection({1, 2}, {2}) = {2}` and `?s <=> {1, 2}, Set.contains(?s, 1)` are UNDECIDED in a rule body where an operation body answers them.

MEASURED 2026-11-30 on WI-20260926-QCJ0B's working tree (Set provided by `HashSet`, set literals built through it): in an operation body each of these answers its truth; in a rule body `Set.intersection({1, 2}, {2}) = {2}`, its `not(...)`, `Set.union({1}, {2}) = {1, 2}` and `?s <=> {1, 2}, Set.contains(?s, 1)` are undecided, the warning saying 'a value at `anthill.prelude.Set` that is no instance reached a call of `anthill.prelude.Set.contains` ... no load paired it with its sort's dictionary'. `HashSet.intersection({1, 2}, {2})` itself runs in a rule body.

WHY. Proposal 073 §2: a value at a place typed by a sort with abstract values is a pair of a provider's value and its dictionary. An operation body pairs it where it is converted: the typer stamps the conversion on the node, a member answering a spec call included (`InstanceWalk::member_result`, its result read at the call since QCJ0B), and eval applies it (`AwaitState::Convert`). A rule body pairs at load only an argument whose type the call's text gives (`rule_goal_routes::pack_call_arguments`, `pack_at_type`: 'None where ... a value at the abstract sort already, or one whose type is not known here'). Two shapes fall outside it: a call pinned to a provider's member (`Set.intersection` answered by `HashSet.intersection`) returns the member's plain value, which the rule-body walk (`kb/resolve/evaluate.rs`) never converts to the spec's result; and a variable bound to a provider's value carries no pair when a later goal passes it at the spec. Not `Set`'s alone: any sort with abstract values.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): in a rule body, `Set.intersection({1, 2}, {2}) = {2}` holds and `not(...)` over it fails; `Set.union({1}, {2}) = {1, 2}` holds; `?s <=> {1, 2}, Set.contains(?s, 1)` holds and `Set.contains(?s, 3)` fails; the same over a user sort with abstract values and two providers. CONTROLS: the operation-body twins unchanged; a rule-body argument the call's text types, paired at load as before (`pack_call_arguments`).

## Changes

### 2026-12-30T08:14:33Z — feedback — user

THE CRASH OF THESE SHAPES IS GONE, 2026-12-30; they are still undecided, and the ticket is as open as it was. Where such a value was handed on to an ordinary operation, and not to a member of `Set`, a debug build stopped ("bridged_value: internal evaluator error … a host call of `hs` passes no instance at its parameter 1"). With `operation hs(s: Set[T = Int64]) -> Bool = Set.contains(s, 1)`, MEASURED on 272f2047b and on the change that has this note: the rules `t(1) :- hs(Set.intersection({1, 2}, {1}))` and `t(1) :- ?s <=> {1, 2}, hs(?s)`, and the query `hs(Set.intersection({1, 2}, {1}))`, stopped the first; the second answers them conditionally, with a warning that names the operation, the parameter and what was missing. The ticket's own `Set.intersection({1, 2}, {2}) = {2}` and `?s <=> {1, 2}, Set.contains(?s, 1)` are undecided in both, and a contract over such a value (`requires hs(Set.intersection({1, 2}, {1}))`) is refused as unsatisfied in both.

