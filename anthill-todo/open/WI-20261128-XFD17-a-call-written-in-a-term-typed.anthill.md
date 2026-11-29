## Attributes

- id: WI-20261128-XFD17-a-call-written-in-a-term-typed
- created: 2026-11-28T21:19:12Z

- status: Open
- status_agent: user
- status_at: 2026-11-28T21:19:12Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A call written in a `Term`-typed field of a FACT HEAD and the same term written in a rule-body goal or a query never match: `fact held(w: Witness(goal: not(true)))` over `entity Witness(goal: Term)` is stored as `Witness(goal: quoted(term: not(true)))` (proposal 068 §1.3, amendment WI-20261102-ED298), while `rule e1 :- held(w: Witness(goal: not(true)))` builds the bare `not(true)` and answers NOTHING, silently (found 2026-11-28 delivering WI-20261127-ZMT3F).

MEASURED on the CLI, the same on d16c5ce60 and on the ZMT3F tree:
  1 `rule e1 :- held(w: Witness(goal: not(true)))` — no solutions.
  2 the query `u.held(w: u.Witness(goal: not(true)))` — no solutions.
  3 a user operation: `fact held(w: Witness(goal: id(true)))` with `operation id(b: Bool) -> Bool = b`, and `rule e4 :- held(w: Witness(goal: id(true)))` — no solutions.
  4 `rule e2(?w) :- held(w: ?w)` answers `Witness(goal: quoted(term: not(true)))` — the stored form.
CONTROLS, matching: a predicate `Witness(goal: r)` over `fact r`, and a literal `Witness(goal: true)`, in the same field.

The two sides follow two readings: 068 §1.3's amendment stores a call in a head's `Term` field as `quoted(…)`, and says a slot declared `Term` is a quote context in a pattern head only, a construction in a body computing its fields; the loader's rule-body walk keeps a body's `Term` field as written (`in_quoted_term`, `Loader::entity_field_is_quoted`; ZMT3F's `computed_slot_boolean` reads the same flag), and the query walk converts it `ConstFold::Off` (`query_child_fold`).

DECIDE at the work (spec first): does a body goal and a query pattern quote a call in a `Term` field as the head does (one term for one spelling), or compute it (068's 'a construction in a body computes its fields'), or is the head's quoting the one to change? Either way not silent.

ACCEPTANCE (every row driven): rows 1-3 answer (or are refused at load with the sentence the decision picks); row 4's stored form is what the decision says; the controls unchanged; a back-out reddens rows 1-3.

