## Attributes

- id: WI-20261227-0H77H-the-some-coercion-of-a
- created: 2026-12-27T08:36:42Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-28T20:49:23Z

- acceptance: cargo-test

- tags: rustland

## Description

The `some`-coercion of a computed value is decided by its type: an `Option` given to an `Option` field in a clause is not wrapped in a second `some`.

WHO NEEDS IT. Anyone who writes a call, a projection or an `if` in an `Option` field of a rule body, a fact or an operation body. Kernel-language §4.4 wraps a value of the payload's type `T` given for an `Option[T]` slot. In an operation body the typer inserts the wrap and knows the type. In a clause the loader inserts it (`Loader::wrap_bare_option_value`, load.rs), before anything is typed, and wraps whatever is not a variable, `some` or `none`.

MEASURED 2026-12-27, over `item(id: Int64, note: Option[T = String])`, `opt(n: Int64) -> Option[T = String]`, `txt(n: Int64) -> String`, `same[A](a: A) -> A`, `holder(id: Int64, src: Item)`, `nest(id: Int64, note: Option[T = Option[T = String]])`.
In a rule body, refused with "expected Option[T = String], got Option[T = Option[T = String]]":
  `item(id: 1, note: opt(1))` and `item(1, opt(1))`
  `item(id: 1, note: same(some("x")))`
  `holder(id: 1, src: ?h), item(id: 1, note: ?h.note)`
  `item(id: 1, note: (if true then some("x") else none()))`
Refused the other way, a payload that is not wrapped, "expected String, got Option[T = String]":
  `item(txt(1), id: 1)` in a rule body, where `item(id: 1, note: txt(1))` answers
  `item(id: 1, note: txt(1))` as a query, where the same goal in a rule body answers
WRONG WITH NO MESSAGE:
  `operation mkNamed(n: Option[T = String]) -> Item = item(id: 1, note: n)` stores the defining equation `eq(mkNamed(?a), item(id: 1, note: some(value: ?a)))`, one `some` too many, which proof search and rewriting read (`emit_operation_equation`). Calling `mkNamed(some("x"))` gives the right value. Written `item(n, id: 1)`, the equation is right.
  `fact item(id: 5, note: opt(1))` stores `note: some(value: opt(1))`.
  `nest(id: 1, note: "x")` in a rule body finds nothing, where §4.4 refuses it: one wrap is inserted, never two.
A way round it in a rule body: `?n <=> opt(1), item(id: 1, note: ?n)`.

WHY THE LOADER CANNOT DECIDE IT. Tried on 2026-12-27 and taken out before it was committed: the declaration pass recorded each operation whose declared result is an `Option`, and the loader asked it of a call and of an `if`'s branches. `/code-review` measured where that fails: a call that leaves a default out (`optd()`), a result that is the operation's own type parameter, one named like an `Option` alias in scope, a result named in another namespace, a payload that is an `Option` or a function itself, a projection, a method call, a `match`, a parameter of the operation whose equation is stored.

WHAT IS DONE ALREADY, with the fix of 2026-12-27 for mixed applications: written data (a literal, a collection, a constructor's application) is wrapped in every spelling and in a query, since it needs no type (`is_written_payload`); a computed value keeps the reading its spelling had, so the mixed spelling differs from the other two. `wraps_computed` in `convert_term_inner` holds that difference, and goes with this ticket.

STEPS.
  1. The loader wraps written data only, in every spelling. A computed value is left as written.
  2. A rule body's: the clause's typing inserts the wrap where the value's type is decidedly the payload's. The judge exists (`validate_arg_against_param`, `ArgValidation::WrapSome`), and so does the node (`synthesize_some_wrap`). `rule_dispatch` accepts the verdict and rewrites nothing, and says so at the site; and the clause's constraints hold a call's result to the field's whole type before the wrap is considered (`rule_constraints`, the "op-return" refusal above), so that demand must admit the payload.
  3. A query's, by the same typing.
  4. A fact's and a rule head's, and the equation of an operation, are terms, not occurrences: to be decided here where their computed values are typed. The equation can be stored from the typed body, where the typer has inserted the wrap.

DONE WHEN. Each row above gives one verdict in the named, the positional and the mixed spelling, and as a query: an `Option` as it stands, a payload wrapped, a bare value under a nested `Option` refused. `mkNamed`'s stored equation holds no added `some`. `wraps_computed` is gone. The rows are tests, each with the back-out that fails it.

RELATED. WI-20261227-SEGJE: a query converted by the clause's walk takes step 3 with it. No order between the two is needed.

## Changes

### 2026-12-28T20:49:16Z — feedback — claude

Delivered 2026-12-28 in f94b04a58, with the label fix 9924b7468 beside it, merged with origin/main in 1e67bee3c. Whether a computed value given for an `Option` field is the field's value or what the option holds is decided by its type, in every spelling and place; the text is in kernel-language §4.4. Acceptance, cargo-test, on the merged tree: 14 036 passed, 0 failed, 26 ignored, over two runs, since `wi_tests` aborted in the full run with the crash of WI-20261223-AQJ2X and passed when run again. To follow as its own change: an operation's equation built from its typed body.

