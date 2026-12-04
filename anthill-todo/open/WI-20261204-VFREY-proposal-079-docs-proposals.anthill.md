## Attributes

- id: WI-20261204-VFREY-proposal-079-docs-proposals
- created: 2026-12-04T07:54:29Z

- status: Open
- status_agent: user
- status_at: 2026-12-04T07:54:29Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-079

## Description

PROPOSAL 079 (docs/proposals/079-requirement-binders-one-keyword.md, drafted with the user 2026-12-04): A REQUIREMENT'S BINDER MEANS ONE THING EVERYWHERE, AND `requires` IS ITS ONE KEYWORD. A rule's `require` is renamed `requires` (operations keep it beside `ensures`, sorts keep it), stays optional, and a rule may name a requirement with or without it: `:- WeakOrd[T = A]`, `:- requires WeakOrd[T = A]`, `:- Up: WeakOrd[T = A]` (new: the named goal among a rule body's goals, the shape provision conditions already accept) and `:- requires Up: WeakOrd[T = A]` are one requirement. `require` is refused naming `requires`; WI-300's `requires(X)` stays refused. kernel-language §5.3's guard sentence as approved in 079 §3; the C77F3 paragraph restated as a binder on the sort's own slot (079 §2). Binders capitalized in 058 §4's and 060.1's examples (079 §4).

MEASURED on bcc9b01c5: the bare guard works in a rule (`cmpT(1, 5, ?c)` over `:- Ord[T = X]` gives -1, the positional `Ord[X]` the same, `:- Ord[T = Int64]` gives -1); `:- Up: WeakOrd[T = X], …` is a syntax error; `:- require Up: WeakOrd[T = X], …` gives -1.

WORK: grammar (tree-sitter and corpus, rustland's converter, scaland's parser) — the rule-body keyword and the named goal, checked for conflicts; the refusal of `require`; the spec sentences; the two test files that write `require`, and 058's and 060.1's examples.

ACCEPTANCE (every row driven): the four forms load and answer alike — `cmp(1, 5, ?c)` gives -1, `cmp[Up = Descending](1, 5, ?c)` gives 1 over a Descending witness; a named binder in a rule with no type parameter names the provider found (`rule c(?c) :- Up: WeakOrd[T = Int64], Up.compare(1, 5, ?c)` gives -1); `require …` and `requires(X)` refused, each naming the spelling to write; the bare `:- Ord[X]` unchanged; C77F3's rows unchanged. DECIDE WITH THE USER first: 079 §6's open question (a condition's binder at a spec that does not refine the slot's).

## Changes

### 2026-12-04T08:23:45Z — feedback — user

ADDED with the user 2026-12-04 (079 §3 amended): after `:-` the keyword `requires` is optional and ACCEPTED EVERYWHERE — a rule's body, a provision's condition (`provides Set[T = T] :- requires O: Ord[T]` is `:- O: Ord[T]`); 078's default rows, listed here first, were withdrawn with 078's `default` block the same day (078 §3.1). Grammar: an optional `requires` before each of a provision's conditions too. Acceptance adds: C77F3's rows with `requires` written before the condition answer alike.

