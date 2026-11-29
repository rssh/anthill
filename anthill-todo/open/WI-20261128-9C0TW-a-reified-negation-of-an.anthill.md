## Attributes

- id: WI-20261128-9C0TW-a-reified-negation-of-an
- created: 2026-11-28T21:19:01Z

- status: Open
- status_agent: user
- status_at: 2026-11-28T21:19:01Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A reified negation of an APPLIED predicate in a rule body's data slot is refused at load: `rule d1 :- holds(g: not(p(n: 1)))` beside `fact holds(g: not(p(n: 1)))` fails with `type mismatch in p.apply: expected known operation or arrow-typed variable, got unknown functor` (found 2026-11-28 delivering WI-20261127-ZMT3F).

MEASURED on the CLI, the same on d16c5ce60 and on the ZMT3F tree:
  1 `rule d1 :- holds(g: not(p(n: 1)))` over `fact holds(g: not(p(n: 1)))` — refused, `p.apply`.
  2 positional: `rule d2 :- holds(g: not(q(1)))` over `fact q(1)`, `fact holds(g: not(q(1)))` — refused, `q.apply`.
  3 a field typed Term (a quote): `rule d6(?x) :- ?x <=> Witness(goal: not(p(n: 1)))` over `entity Witness(goal: Term)` — refused, `p.apply`.
  4 the message: `?g <=> not(p(n: 1))` (a computed slot, so `Bool.not` since ZMT3F) is rightly refused, a predicate being no Bool, but by the same `p.apply` sentence, which names no mistake the program made.
CONTROLS, answering: the nullary `holds(g: not(r))` over `fact r`; `holds(g: p(n: 1))` without the `not`; the QUERY `t.holds(g: not(t.p(n: 1)))` (finds the fact); `not(not(p(n: 1)))` at a goal; the fact head itself loads.

LIKELY CAUSE, to verify: `kernel.not` is declared `operation not(query: Term) -> Bool`, and outside a goal position the rule-body typer types its argument as a value — the call `p(…)`, which names a predicate and no operation — where the slot is data (a reified goal, WI-20260825-P9Y67) or a quote. The query walk does not type it so, which is why row 1's query answers.

ACCEPTANCE (every row driven): rows 1-2 load and answer 1 against their facts; row 3 binds the reified goal `Witness(goal: not(p(n: 1)))`; row 4 is refused naming what is wrong (a predicate application where a Bool value is computed); the controls unchanged; a back-out reddens rows 1-4.

