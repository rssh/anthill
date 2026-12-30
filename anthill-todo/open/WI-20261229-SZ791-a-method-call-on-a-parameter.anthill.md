## Attributes

- id: WI-20261229-SZ791-a-method-call-on-a-parameter
- created: 2026-12-29T14:50:14Z

- status: Open
- status_agent: user
- status_at: 2026-12-29T14:50:14Z

- acceptance: cargo-test

- tags: rustland

## Description

A METHOD CALL ON A PARAMETER IN A CONTRACT IS NOT THE CALL IT IS IN A BODY: `requires k.size() > 2` loads and can never be met, and `requires k.big()` is refused as a name declared nowhere.

PROGRAM. `sort Kind entity kind(n: Int64); operation size(k: Kind) -> Int64 = k.n; operation big(k: Kind) -> Bool = k.n > 2 end`, `operation g(k: Kind) -> Int64 requires k.size() > 2 = 1`, `operation c() -> Int64 = g(kind(n: 5))`.

MEASURED 2026-12-29 with the anthill CLI on 272f2047b.
(1) `g` loads; `c` is refused, "expected precondition `gt(k.size, 2)` provable at the call site, got unsatisfied precondition". The printed goal still names `k`: the argument is not put in it.
(2) A caller that says the same words, `if k.size() > 2 then g(k) else 0`, is refused in the same way.
(3) With `requires k.big()` the declaration is refused: "the `requires` clause of operation `rv.g` names `k.big`, which is declared nowhere".
CONTROLS, all right: `requires Kind.size(k) > 2`, `requires Kind.big(k)`, and the field `requires k.n > 2`.

WANTED. In a `requires`, an `ensures` and an effect's guard, `k.m()` on a parameter is the call the operation's body reads it as, decided by the parameter's type. If a dot in a contract is not to be a call, it is refused at the declaration with a message that says to write `Kind.size(k)`; a contract that loads and that no call can meet is the defect.

NEAR, not the same: WI-20261105-MP9C8 (a dot on an untyped variable of a rule), WI-20261105-8412E (a dot in the right-hand side of a typed-bound equation).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): each of (1) to (3) met by a value that satisfies it and refused for one that does not; the same for an `ensures` proved by derivation and for an effect's guard; the controls as before.

