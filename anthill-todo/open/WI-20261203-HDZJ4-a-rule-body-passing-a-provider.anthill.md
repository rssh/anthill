## Attributes

- id: WI-20261203-HDZJ4-a-rule-body-passing-a-provider
- created: 2026-12-03T10:20:40Z

- status: Open
- status_agent: user
- status_at: 2026-12-03T10:20:40Z

- acceptance: cargo-test

- tags: proposal-068

## Description

A RULE BODY PASSING A PROVIDER'S PLAIN SET TO AN OPERATION'S `Set` PARAMETER DIES IN THE EVAL BRIDGE: `rule hashed(?n) :- ?n <=> n(Set.union({1}, {2}))`, over `operation n(s: Set[T = Int64]) -> Int64 = List.length(Set.elements(s))`, panics in a debug build ('bridged_value: internal evaluator error bridging `n`: … a host call of `n` passes no instance at its parameter 1') and is a Fault in a release build, where the same value inside a goal (`Set.contains(Set.union({1}, {2}), 1)`) is undecided.

MEASURED on a7e1f91ee and on dd8189749: at HashSet ('`Hash[T = HashSet.T]` beneath it does not hold'), and at SortedSet ('the provision of `SortedSet` this dispatch took does not bind its named slot `O`'); `?n <=> n(s123())`, `s123()` typed `SortedSet[T = Int64, O = Int64]`, answers 3.

WHY: WI-20261130-VB19N's shape — a provider's member result at the spec, unpaired in a rule body — reaching a host call through the bridge, where the missing pair is `EvalError::Internal` (`kb/resolve.rs` `bridged_value`'s debug assertion). VB19N pairs the value and removes this trigger; any other unpaired value passed there still reaches it.

WORK: the bridge reports a host call's unpaired argument at a sort with abstract values as the undecided residual VB19N's goal shapes get, not as an internal error.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven): the rule above is undecided (or answers 2 once VB19N lands) in a debug and in a release build, with no panic. CONTROL: `n(s123())` answers 3.

