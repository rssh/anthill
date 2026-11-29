## Attributes

- id: WI-20261127-ZMT3F-a-bare-not-x-in-a-rule-body
- created: 2026-11-27T08:34:30Z

- status: Delivered
- status_agent: claude
- status_at: 2026-11-28T21:15:42Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A bare `not(x)` in a rule-body VALUE position never evaluates and is never refused: `rule a1 :- not(true) = false` answers one CONDITIONAL row, residual `eq(not(true), false)`, with every argument ground (found 2026-11-27 writing WI-20260911-5TK6B's tiny-sat over `Bool`).

MEASURED on the CLI of 2026-11-27 (f0fd9367c plus 5TK6B's change, which does not touch this path):
  1 `rule a1 :- not(true) = false` — conditional, residual `eq(not(true), false)`. The same with `import anthill.prelude.Bool.{not}` and without it.
  2 `rule a3(?r) :- ?r <=> not(true)` — `?r` unbound, residual `unify(?_, not(true))`.
  3 `rule a4 :- not(true) === false` — conditional, residual `struct_eq(not(true), false)`.
  4 Nested, the case that found it: `or(not(?p), not(?r)) = true` after `?p`, `?r` are bound stays a residual, so tiny-sat written with `not` answers every assignment conditionally instead of its two models.
CONTROLS: `anthill.prelude.Bool.not(true) = false` answers true; an operation body's `not(true)` evaluates (`operation o1() -> Bool = not(true)`, `?r <=> o1()` gives `false`); `or(true, false) = true` and `and(true, false) = false` answer true in a rule body.

LIKELY CAUSE, to verify: a bare `not` in a rule body resolves to the negation connective (the reified goal `not`, answered by a one-shot NAF search), and in a VALUE slot that functor has no value reading — the term is carried as data, neither evaluated nor refused. Silent: the answer is conditional, and under a negation or a quantified constraint a residual reads as undecided.

DECIDE at the work (spec first): in a value position, does an imported `Bool.not` win, so `not(true)` is `false` — or is a goal connective in a value slot refused at load, naming `Bool.not` as the spelling? Either way not silent.

ACCEPTANCE (every row driven): rows 1–4 answer definitely (or are refused at load with the sentence the decision picks); the controls unchanged; a back-out reddens rows 1–4.

## Changes

### 2026-11-28T21:15:40Z — feedback — user

DELIVERED (claude, 2026-11-28, with the user). DECIDED with the user (spec first): in a COMPUTED slot a goal connective is the Bool op, not refused. docs/kernel-language.md §6.6 'A COMPUTED slot is a value expression' (+ the §5 operator sentence): a rule body, constraint and query evaluate the operands of a comparison (= != <=> === !== < <= > >=) and an equation's replacement; inside either an operation call's arguments (a method call's included) are computed and a construction's field takes the slot it stands in; there not/!, or/|, and/& are Bool.not/or/and. A predicate's argument stays data (P9Y67: holds(not(true)) still matches its fact), so does a field typed Term (a quote), and a connective's goal slots keep the primitive. An operation's GOAL keeps its arguments as data: at load it may be a relation its facts define — MEASURED with every operation goal's arguments computed (the first cut), operation known(g: Term) -> Bool beside fact known(not(true)) answered NOTHING to :- known(not(true)) (true before); found by /code-review. Cost, stated in §6.6: :- id(not(false)) over a bodied id stays the residual eq(id(not(false)), true); id(not(false)) = true answers. INTERIM: term_to_string(not(true)) is "false", since a Term parameter's argument is evaluated in a rule body today (068 §1.3 not built). CODE (rustland only): kb/load.rs Loader.in_computed_slot (saved/restored per node like in_call_argument), set by the generic application arm from KnowledgeBase::computes_its_arguments (comparison at a goal; an operation's call inside a computed slot), set for an equation's replacement, read by Loader::computed_slot_boolean (not in a quoted Term field); the query walk threads the same as a computed parameter. kb/mod.rs computed_slot_boolean (arity-checked, the POSITION_DIRECTED_BOOLEANS table), computes_its_arguments, is_comparison_functor (by the operators' addresses). SCALAND: nothing to port — no evaluator, no op bodies, and neither direction of §6.6's routing exists there. ROWS 1-4 (measured on the CLI): not(true) = false true; ?r <=> not(true) gives false; not(true) === false true; or(not(?p), not(?r)) = true over b(v: ?p), b(v: ?r) decides each assignment (tiny-sat: its two models, definite). Also !true = false, not(true) != true, (true | false) = true and (true & false) = false (refused before), ?r <=> id(not(true)), ?r <=> true.and(not(true)), ?x <=> some(not(true)) -> some(value: false), (not(true), 1) in a rule and a query, myneg(true) = false over myneg(?x) <=> not(?x) @[simp], the query not(true) = false. CONTROLS unchanged: Bool.not(true) = false, an op body's not(true), imported or/and, NAF and | at a goal, holds(g: not(true)) against its fact, Witness(goal: not(true)) over a Term field, the clause-defined known. TESTS tests/include/wi_zmt3f_computed_slot_connective_test.rs (8, in wi_tests.rs). BACK-OUTS measured in a one-file binary: both redirects out -> 5 capability tests fail, 3 controls pass; the query's alone -> only a_query_reads_the_value_op; the first cut -> a_data_slot_and_a_quoted_field_keep_the_reified_goal at clause_defined. A dot_apply_expr hunk forcing a method call's arguments computed was removed after measuring it inert inside a computed slot (8 green with it out) and contrary to the rule outside one. PRE-EXISTING, found here, not fixed: a reified not(p(n: 1)) anywhere in a rule body is refused 'type mismatch in p.apply'; a fact holding Witness(goal: not(true)) in a Term field stores quoted(term: not(true)) and the same term written in a body matches nothing. Gate scripts/test.sh 13038 / 0 / 26 (HEAD 13030 + 8); families green, no verdict moved; scaland testFull 814 + 51 (2 skipped) + 1.

