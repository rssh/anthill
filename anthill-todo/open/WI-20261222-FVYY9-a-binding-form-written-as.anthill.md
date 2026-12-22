## Attributes

- id: WI-20261222-FVYY9-a-binding-form-written-as
- created: 2026-12-22T21:46:54Z

- status: Open
- status_agent: user
- status_at: 2026-12-22T21:46:54Z

- acceptance: cargo-test

## Description

A BINDING FORM WRITTEN AS REFLECT DATA IN A RULE BODY IS TYPED AS CODE. A reflect constructor written as a call in a rule body is data, not the code it denotes (WI-20261011-2S5FP: `?y <=> if_expr(cond: 3, then_branch: 1, else_branch: 2)` loads, its condition no `Bool` position); a form that BINDS — `let_expr` measured, `lambda_expr` and `match_expr` by the same rule — is typed as the operation body it denotes, its pattern's annotation compared with its value. Found 2026-12-22 measuring WI-20261221-0H36M's `param_occurrence`; filed with the user as a bug.

MEASURED 2026-12-22 (the debug CLI; the same at 95da10e7b and with 0H36M's `param_occurrence` change, which does not touch these heads):

  rule value(?y) :- ?y <=> if_expr(cond: 3, then_branch: 1, else_branch: 2)
      loads — data
  rule value(?y) :- ?y <=> let_expr(pattern: wildcard(type_ann: String), value: 1, body: 2)
      refused: "type mismatch in _.annotation (let-binding): expected String, got Int64"
  rule value(?y) :- ?y <=> let_expr(pattern: wildcard(type_ann: Int64), value: 1, body: 2)
      loads

WHERE. `kb/typing/rule_dispatch.rs`, the `CallDispatch::CompoundExpression` arm: `_ if !pattern_child_indices(expr).is_empty() || occ.is_compound_syntax()` — a form with a binder is a compound expression however it was written, and only the second half reads `NodeOccurrence::is_compound_syntax`, the flag WI-2S5FP added so that a reflect constructor written as a call is data. `TypingEnv::under` (`typing/env.rs`) reads the flag alone. The binder half predates the flag (WI-FC2X4 typed a rule-body binder form as a unit); whether anything still needs it for a form written WITH its syntax is to be measured before it goes.

ACCEPTANCE, each driven: a `let_expr`, a `lambda_expr` and a `match_expr` written as a call in a rule body load as data whatever their annotations say, and are destructured and read back (as `wi_2s5fp`'s `a_reflect_if_constructor_bound_by_unify_is_data` does for `if_expr`); THE CONTROL, the same `let`, `lambda` and `match` written with their syntax in a rule body are still typed — a mismatched annotation refused. `wi_0h36m_annotation_read_as_written_test`'s `a_pattern_in_reflect_data_keeps_its_annotation` asserts the present refusal of a `some`-annotated `let_expr` beside a `String`-annotated one (its doc says it is not endorsed); it changes with this.

