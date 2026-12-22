## Attributes

- id: WI-20261222-QW0DK-a-compound-expression-in-a
- created: 2026-12-22T10:23:50Z

- status: PreOpened
- status_agent: claude
- status_at: 2026-12-22T10:24:02Z

- acceptance: cargo-test

## Description

A COMPOUND EXPRESSION IN A CONTRACT CLAUSE OR AN EFFECT GUARD — `if`, `let`, `match`, `lambda` written in a `requires` or `ensures` clause or in an effect's guard (`effects { E :- g }`) — is lowered as an operation body lowers it, so the clause reads it as the value it is (kernel-language §5.4: a contract clause's arguments are read as their values; §5.5 the same for a guard's goals). Filed with the user 2026-12-22, PreOpened: until it lands, such a clause is refused at load as not implemented (`LoadError::CompoundExpressionInClause`), and §5.4 and §5.5 say so.

WHAT A CLAUSE DID BEFORE THE REFUSAL (MEASURED 2026-12-22, the debug CLI). A clause is converted as a term, and the term walk keeps the parser's POSITIONAL layout of the form (`if_expr(c, t, e)`), while every reader of the clause reads the NAMED layout an operation body builds (`if_expr(cond:, then_branch:, else_branch:)`) — so each part read `⊥`:

  requires eq(b, if true then 0 else 1)      refused at 1:1: "expected `eq(b, if bottom then bottom else bottom)` to compare two values of one type, got bottom …"; so were `ensures` and `effects { Modify[c] :- eq(b, if true then 0 else 1) }`
  requires eq(b, match some(0) case some(x) -> x case none() -> 1)    "`match bottom { }`"
  requires eq(b, let y = 1 … y)              "`let let_expr(pattern_var(y), 1, y) = bottom in bottom`"
  requires known(x, lambda (y: Int64) -> y + x)    §5.4's own example — loaded and ran, its body `⊥`: `known`'s clause takes any `?f`, so nothing read it

None of the 208 `.anthill` files of the stdlib, the examples, anthill-stl and the CLI writes one; three tests did, each with a `lambda` nothing reads (`wi_78b4m_contract_clause_names_test`, `wi_bxmpk_goal_value_carried_test`, `wi620_paren_lambda_param_test`), and assert the refusal now.

WHAT IT TAKES. A rule body already lowers these forms through the operation-body walk (`Loader::compound_expression_occurrence`, WI-20260829-YBBC3). A clause would hold the lowered occurrence where its term held the marker, as a clause goal already holds an occurrence for a binding written through a type alias (`Loader::contract_goal_as_written`). Every reader of a clause then owes it: the typer's contract typing, the discharge at a call, a guard's refutation (`guard_conjuncts`), the proof verifier, and the override-refinement comparison of §8.7 — where the binder forms meet WI-20260829-8VGRW's question: `lambda`, `let` and `match` rename their binders per site, so a provider restating a spec operation's clause writes a different term.

ACCEPTANCE: each form in a `requires`, an `ensures` and a guard, DRIVEN — a precondition discharged and refused at calls, a guard refuted and kept — the refusal removed, and §5.4's and §5.5's sentences restored.

