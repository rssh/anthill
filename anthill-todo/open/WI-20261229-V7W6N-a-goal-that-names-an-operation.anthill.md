## Attributes

- id: WI-20261229-V7W6N-a-goal-that-names-an-operation
- created: 2026-12-29T14:50:20Z

- status: Open
- status_agent: user
- status_at: 2026-12-29T14:50:20Z

- acceptance: cargo-test

- tags: rustland

## Description

A GOAL THAT NAMES AN OPERATION WITHOUT PARAMETERS IN A FIELD OF FUNCTION TYPE DOES NOT FIND THE FACT THAT HOLDS IT, and nothing is reported.

PROGRAM. `entity h0(id: Int64, f: () -> Int64)`, `operation seven() -> Int64 = 7`, `fact h0(id: 1, f: seven)`, `rule found(1) :- h0(id: 1, f: seven)`.

MEASURED 2026-12-29 with the anthill CLI on 272f2047b: `found(?x)` has no solutions; with the dotted name `f: rv.seven` in the goal, the same. CONTROLS, all found: an operation with a parameter, `h1(id: 1, f: inc)` over `f: (Int64) -> Int64`; the fact read with a variable, `h0(id: 1, f: ?f)`, which gives `?f = seven`; two such goals that share the variable; the same goal in a contract, `requires h0(id: n, f: seven)`; and both facts quoted, `quoted(term: h0(id: 1, f: seven))`.

CAUSE, not confirmed: a bare name of an operation without parameters has two readings (kernel-language §5.4), the operation and its call. The fact's field holds the operation, as its type asks; the goal's argument seems to be read as the call.

WANTED. The field's type decides the reading in a goal as it does in a fact: at `() -> Int64` the name is the operation, at `Int64` it is the call.

NEAR, not the same: WI-20260902-65BTX (a bare name as a call in an operation's body), WI-20261024-97QN7 (the type parameters of such a call).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; each row resolves the goal): the program answers 1, with the one-segment and with the dotted name; a goal naming another operation of the same type finds nothing; a field declared `Int64` still reads the name as the call. The controls as before.

