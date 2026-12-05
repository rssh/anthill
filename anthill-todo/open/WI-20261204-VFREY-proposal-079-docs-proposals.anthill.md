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

### 2026-12-04T17:39:19Z — feedback — user

REVISED with the user 2026-12-04 (079 reviewed, commit e0c503fea; 079 §6 has nothing open — the DECIDE-FIRST line above is answered). CORRECTED: what writes `require` is not two test files — MEASURED on 1ca38bb68: 16 test files of rustland/anthill-core/tests/include, about 80 goals (wi_j9ssg_rule_citation_bracket_test.rs 17, wi_qmfc5_typed_head_anchor_test.rs 16, wi_96ztm_two_dictionaries_test.rs 10), the corpus file require_goal.txt, and the refusals whose text names `require` as the form to write (the `requires(X)` refusal, and a second diagnostic in load.rs) — all rewritten. ADDED WORK: grammar — a clause's first `name:` after `rule`, `constraint` or a proof step's `rule` stays its LABEL (a body-first clause's first goal stands there; `rule lbl: WeakOrd[T = Int64], … -: bodyFirst(?c)` gives -1 today), and the named goal is refused in a head (079 §3); kernel-language's own lowercase binders rewritten capitalized, text agreed with the user (079 §4). DECIDED (079 §2, §3): a provision's condition at a spec unrelated to its slot's (`:- O: Hash[T]`) is admitted; in a rule the keyword stands before one goal; at a concrete type `requires Spec[…]` is still a type check; a named goal at a concrete type is local to its body and names the provider the unnamed call there uses; one named requirement is read by the unnamed call, two refuse it naming both (unchanged); a named goal at a variable is refused (060.1 §9). ACCEPTANCE ADDS (every row driven): a labelled body-first clause keeps its label, and `Up.compare` under a label `Up` is refused; the same clause with `requires Up: …` first calls through `Up`; a named goal in a head refused; `c[Up = Descending](?c)` on a rule with no type parameter refused; an unnamed call beside one named requirement answers as the named call does, at a type parameter and at a concrete type, and beside two named ones is refused naming both; `Up: WeakOrd[T = ?t]` refused, the unnamed `WeakOrd[T = ?t]` unchanged; `:- O: Hash[T]` holds where the provider at `O` provides it and not elsewhere; a binder naming a sort in scope refused as today.

