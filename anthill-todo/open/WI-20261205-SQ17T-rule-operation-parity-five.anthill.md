## Attributes

- id: WI-20261205-SQ17T-rule-operation-parity-five
- created: 2026-12-05T09:42:58Z

- status: Open
- status_agent: user
- status_at: 2026-12-05T09:42:58Z

- acceptance: cargo-test

- depends_on: WI-20261127-V69PS-proposal-077-a-spec-s-rule

- tags: typing, proposal-060.1

## Description

RULE-OPERATION PARITY, FIVE GAPS OLDER THAN 077 S3.4: a guarded rule is refused, or its citation is not checked, where the operation twin loads or the column says it is checked
A rule is held to what an operation is held to (the user, 2026-12-05; kernel-language §5.3, written with WI-20261127-V69PS's S3.4). S3.4 made a guarded rule type parameter rigid in the body, as an operation's is under its `requires`, and quantified a guard's variables. On the way, five gaps were found. Each was MEASURED on the working tree of 2026-12-05 (S3.4 built, not committed) and on the release build of 2026-12-02 (before S3.4): the same verdict on both. None is S3.4's. The user asked for one ticket for the five (2026-12-05).

(1) A GUARD AT A COMPOSITE TYPE IS NOT READ AS A REQUIREMENT. Over a spec `Show` (`sort T = ?`, `operation show(x: T) -> Int64`), a sort `ListShow` that `requires Show[T = E]` and `provides Show[T = List[T = E]]` (`show` is 100 at `nil`, the head's `show` plus 10 at a `cons`), and `Int64` providing `Show[T = Int64]` (`show` is 1):
  rule rA[E](?x: List[T = E], ?t) :- Show[T = List[T = E]], Show.show(?x, ?t)
is refused twice: "unresolved name 'E' in scope 'c'" at the guard, and "expected a requirement of `Show` the clause declares, at the type the call of `c.Show.show` is at, got the clause declares none" at the call. The operation twin loads:
  operation kA[E](x: List[T = E]) -> Int64 requires Show[T = List[T = E]] = Show.show(x)
WHERE: the loader reads a rule guard as a requirement only where each binding is a bare introducer (`try_body_tvar_guard`, kb/load.rs). A rule requirement's carrier is one variable (`RuleProviderRequirement::carrier`), read across the typer.

(2) A GOAL AT A LARGER INSTANCE IS NOT BUILT FROM THE CLAUSE'S GUARD. Proposal 060.1 §1's own example:
  rule same[U](?a: U, ?b: U) :- Eq[T = U], PartialEq.eq(?a, ?b, true)
  rule sameL[A](?x: A) :- Eq[T = A], same(cons(?x, nil()), cons(?x, nil()))
`sameL` is refused: "expected a requirement, `Eq` at `same`'s `U`, fixed where the goal is written, got the goal puts it at a type nothing fixes". The goal is at `U = List[T = A]`. `List`'s provision builds `Eq[T = List[T = A]]` from the guard's `Eq[T = A]`. The operation twin loads:
  operation sameOp[U](a: U, b: U) -> Bool requires Eq[T = U] = PartialEq.eq(a, b)
  operation sameLOp[A](x: A) -> Bool requires Eq[T = A] = sameOp(cons(x, nil()), cons(x, nil()))
WHERE: `declared_route` (kb/typing/rule_goal_routes.rs) answers a goal only at one of the caller's own parameters. `composed_from_guards` (kb/typing/rule_requirements.rs) composes a call's dictionary, not a goal's.

(3) A CONSTRUCTION WRITTEN AS A GOAL'S ARGUMENT IS NOT CHECKED AGAINST THE CALLEE'S COLUMN. A variable is checked: over `sort Leaf entity leaf` and `sort Other entity other`, `rule c7(?y) :- a4(?y), ?y <=> other()` is refused, "type mismatch in a4._1 (rule-column): expected Leaf, got Other" (`TypeErrorContext::RuleColumn`: "a rule goal's argument against the callee's column it fills — the type the callee's clauses give that column, written or inferred"). A construction in its place is not:
  rule a4(?x: Leaf) :- true
  rule a5(?x: Leaf) :- ?x <=> leaf()
  fact f6(leaf())
  rule c4() :- a4(other())
  rule c5() :- a5(other())
  rule c6() :- f6(other())
load, and `c4()`, `c5()` and `c6()` answer nothing. PINNED by wi_qmfc5_typed_head_anchor_test's `two_variables_bounded_by_the_spec_are_still_two_dictionaries` (a leaf and an other: no answer, "PINNED, NOT THE SPEC"). WHERE: not located. The check above is reached by a variable and not by a construction.

(4) A GOAL'S DICTIONARY AT A SPEC RECEIVED ON NO PARAMETER IS NOT BUILT. Over `sort Pairing` (`sort A = ?`, `sort B = ?`, `operation make() -> B`) and `sort PB` (`entity pb(k: Int64)`, `provides Pairing[A = Int64, B = PB]`):
  rule mine(?x: Pairing.B) :- true
  rule viaRule() :- mine(PB.pb(k: 1))
`viaRule` is refused: "expected a `Pairing` the provisions build at the types the goal of `t.mine` is at, got `Pairing[B = PB]` is not decided by the goal's types". The operation twin `operation mineOp(x: Pairing.B) -> Int64 = 1`, called `mineOp(PB.pb(k: 1))`, loads. So does `operation opq[X](x: X) -> Int64 requires Pairing[B = X] = 1` called `opq(PB.pb(k: 1))`, where `rule rq[X](?x: X) :- Pairing[B = X]` cited `rq(PB.pb(k: 1))` is refused alike. Two spellings name more of the instance, and are refused all the same. `?x: Pairing[A = Int64].B` is refused naming `Pairing[B = PB]`: its `A = Int64` is dropped. Through `sort PairInt = Pairing[A = Int64]`, `?x: PairInt.B` is refused naming `Pairing[A = Int64, B = PB]`, a ground instance one provision answers. WHERE: `fetch_at_goal` -> `fetch_dictionary_from_type`, whose `Guard(_)` is this refusal (kb/typing/rule_goal_routes.rs). PINNED by wi_2ksaa_dictionary_instance_test (`cite() :- mine(PB.pb(k: 1))` refused, naming "`Pairing[B = PB]` is not decided by the goal's types").

(5) A CITATION DOES NOT FIX A GUARD'S VARIABLE IN THE CALLER'S TYPES. Over `sort Tagger` (`sort C = ?`, `sort Out = ?`, `operation tag(x: C) -> Out`) and `IT` (`entity it(n: Int64)`, `provides Tagger[C = IT, Out = Int64]`):
  rule outs2[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []
  rule c2(?o) :- outs2(it(n: 1), ?o)
load. The query `c2(?o)` is refused: "the type of `c2`'s column `_1` is left open at this goal: it is `List[T = ?e]`, and nothing fixes its `T`". The citation fixes `A = IT`, and the guard's provision fixes `?e = Int64`; `c2`'s column is not told. The query `outs2(it(n: 1), ?o)` answers `nil`. Kernel-language §5.3 says of a guard's parameter: "the guard's requirement fixes it at each citation". This is the half that does not hold yet.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh). Every row is driven: the clause loads and its goal answers, or the load is refused naming what is asserted. The operation twin of each row runs beside it.
  (1) `rA` loads. `rA([1, 2], ?t)` answers 11 and `rA[E = Int64]([], ?t)` answers 100. `kA([1, 2])` returns 11.
  (2) `sameL` loads, and `sameL(3)` answers once. `sameLOp(3)` returns true.
  (3) `c4`, `c5` and `c6` are refused at load, each naming its callee's column, "expected Leaf, got Other", as `c7` is. qmfc5's pinned row asserts the refusal.
  (4) `viaRule`, `rq`'s citation, and the `Pairing[A = Int64].B` and `PairInt.B` spellings load, and each answers once. `mineOp(PB.pb(k: 1))` and `opq(PB.pb(k: 1))` return 1. `?x: Pairing[A = String].B` cited at `PB.pb(k: 1)` is refused: no provision answers `Pairing[A = String, B = PB]`. 2ksaa's pinned row asserts the answer.
  (5) `c2(?o)` answers `nil`, with no bracket at the query.

CONTROLS. Each row fails with its fix backed out: record that measurement at the row's site. The operation twins load and run with and without the fixes, by design. `c7`'s refusal passes either way. Run `scripts/families.sh` and, since the rule-body sweep changes, `ANTHILL_TYPER_ORACLE=1`.

## Changes

### 2026-12-05T10:23:05Z — feedback — user

The user, 2026-12-05: kernel-language §5.3's "A guard's variables are quantified too. Its requirement fixes them at each citation" is left as written, ahead of the build, because this ticket's gap 5 makes it true. Acceptance (5) is where it must hold. If this ticket closes without gap 5, the sentence is amended instead.

### 2026-12-21T08:31:18Z — feedback — claude

REVIEWED 2026-12-21 AGAINST THE REWRITE OF PROPOSAL 060 (docs/design/060-068-ticket-review.md §3.2; the rewrite is docs/design/060-draft.md, its decisions docs/design/060-rewrite.md §2.1; not approved yet). Read, not run. Gaps 1, 2 and 4 are not touched by it.

GAP 3 IS THE SAME ASK AS WI-20261207-BGPXB: a construction of another sort at a typed column loads, and answers nothing. Build the two together. One of gap 3's cases changes if the rewrite is approved: `rule c6() :- f6(other())` over `fact f6(leaf())`. Under its decision 18 a fact with no declared type is untyped, so `f6(other())` loads and answers nothing, as any goal that matches no fact. `c4` and `c5`, over typed rule heads, stay as asked.

GAP 5'S CASE IS REWRITTEN under its decision 8 (a column with no written type has no type; my reading). `rule c2(?o) :- outs2(it(n: 1), ?o)` is then refused for another reason: `?o` is `c2`'s own untyped column, and it is passed at a typed column. Written `rule c2(?o: List[Int64]) :- outs2(it(n: 1), ?o)`, the load must know that `outs2`'s guard fixes its `?e` at `Int64`, to see that `outs2`'s clause applies to the goal. That is this gap in a new program. Acceptance (5) is driven by it once the rewrite is built (WI-20261221-KRBX3).

