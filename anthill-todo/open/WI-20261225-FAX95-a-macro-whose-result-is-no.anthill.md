## Attributes

- id: WI-20261225-FAX95-a-macro-whose-result-is-no
- created: 2026-12-25T07:16:32Z

- status: Open
- status_agent: user
- status_at: 2026-12-25T07:16:32Z

- acceptance: cargo-test

- depends_on: WI-20261225-1H9JM-review-the-reflect-interface-a

## Description

A MACRO WHOSE RESULT IS NO NODE: a debug build panics, and a release build keeps the call and blames its argument. `kb/simp_rewrite.rs` `try_expand_macro`, the arm for a macro (an operation `typing::is_macro` classifies, at the head of a fired `@[simp]` rule's right side) whose evaluated result is not a `Value::Node`: `debug_assert!(false, "WI-722: macro `…` returned a non-occurrence value")`, then `Ok(None)` — the expansion declined, the template call kept and typed as an ordinary call. Moved out of WI-20261221-0H36M with the user 2026-12-25 ("move the problem of simp_rewrite.rs:2000 in own ticket, which is depended from macro ticket"): which fix is right is the macro interface's to say (WI-20261225-1H9JM, the reflect interface review, and the macro tickets it gives). A bug, so Open.

A program reaches it. `is_macro` counts `anthill.reflect.Expr` as an occurrence type (proposal 043.1 §3.1), and a macro body that builds an `Expr` value returns that value, which is data, not a node. MEASURED 2026-12-25 (the debug CLI; "release" is a temporary build with the assertion off, restored by hash):

  namespace macro.m1
    import anthill.prelude.{Int64, Bool}
    import anthill.reflect.{NodeOccurrence, Expr}
    import anthill.reflect.Expr.{int_lit}
    operation pick(x: NodeOccurrence) -> Expr = int_lit(value: 7)
    operation trigger(x: Int64) -> Int64 = x
    rule trigger(?x) <=> pick(?x) @[simp]
    operation consumer() -> Int64 = trigger(5)
  end

  pick                                                debug                          release
  (x: NodeOccurrence) -> Expr = int_lit(value: 7)     panics, simp_rewrite.rs:2000   "type mismatch in pick.x (op-arg): expected NodeOccurrence, got Int64"
  (e: Expr) -> Expr = int_lit(value: 7)               panics                         "type mismatch in pick.e (op-arg): expected Expr, got Int64"
  (x: NodeOccurrence) -> NodeOccurrence = x           consumer() = 5                 the same
  (e: Expr) -> Expr = e                               5 (a parameter typed `Expr` is handed a node)   the same

The release refusal is misleading: the argument is right, what is wrong is the macro's result.

THE FIX FOLLOWS THE INTERFACE. If a macro takes and returns nodes only, the first two are refused once, where the rule loads, naming the macro and its result type — not at every call it rewrites (tried 2026-12-22 in 0H36M's first batch, a refusal at the redex: /code-review found it refuses each call, and it changes what loads before the interface says so; backed out). If an `Expr` result is admitted, it is made a node and spliced: MEASURED 2026-12-25, a temporary build splicing it through `node_occurrence::value_as_occurrence` gave `consumer() = 7` for the first, and 5 for `if_expr(cond: c, then_branch: x, else_branch: x)` over the arguments, but an `if_expr` whose child is a `lambda` argument was refused at 1:1, "expected surface expression, got bottom" — that function reaches a form through a stored term, so each child is copied and one with no term form is lost; the form's node is to be built from its fields, reusing the child nodes, and pointing at the call it replaced. Either way, what is left — a result that is neither — is a broken invariant, a panic in every build.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh), each driven: the two `int_lit` programs above refused once at load naming the macro's result, or run (7), as the interface decides; if admitted, the `lambda`-child case runs; THE CONTROLS, a macro returning its argument rewrites as today (5), and WI-722's macro rows pass; no `debug_assert!(false, …)` followed by a fallback is left in `try_expand_macro`'s result arm; scripts/test.sh and scripts/families.sh green.

