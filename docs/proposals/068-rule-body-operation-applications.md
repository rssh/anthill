# 068: An operation application in a rule body is a computation — typed as in an operation body, evaluated by value

## Status: Draft (2026-09-26). Decided in discussion while reviewing WI-20260827-XBHX3; the term "functional fragment", the flex/rigid/concrete reading of the dictionary, and the BLOCKED/UNREDUCED split (§2) are the user's. Decided in review: a value is what evaluation produces (§1); `===` reduces its operands (§5); an application that can never reduce is UNREDUCED, not blocked, and is never retried (§2); an operation call in a fact head is a pattern (§5); a comparison takes the state of its operands — BLOCKED gives BLOCKED, UNREDUCED gives UNREDUCED, and UNREDUCED wins (§2.2); the rule depends on no library sort's interpretation (§2.3). Decided in the second review round (WI-20260926-ACG10, 2026-09-26): (1) an operation call in a rule body is a computation at any depth, goal arguments included (§1); (2) ONE evaluation strategy serves `<=>`, `=` and goal arguments — evaluate each side until a variable, a BLOCKED call or an UNREDUCED call, then work structurally (§1.1); (3) nothing stored in a binding is an unevaluated call — a blocked call met by a bind becomes a fresh variable and a pending equation (§1.2), which REPLACES the first round's "`<=>` binds the application itself, which keeps its mark"; (4) a call is DATA only inside a quote, whose contents are typed and not evaluated, and which produces a plain `Term` (§1.3); (5) heads stay patterns (§5); (6) the way back from a `Term` to a typed value is a splice that evaluates, and a typed quote is deferred (§1.3). `@[simp]` does not fire inside the §1.1 evaluation (§5). §1.1–1.2 are implemented by WI-20260926-K4JGC (2026-09-30; `docs/design/068-implementation.md` §5.1), and §2.2's run-time scheduling — blockers, parking, the WI-938 hook waiting — by WI-20260926-CYNPE (2026-09-30; design §4.1); the rest is not. Decided with the user 2026-10-21 (WI-20261013-GGXCX, design §6.2): data is typed (§1), and fragments are typed with equations on (§3). Decided with the user 2026-11-29 (WI-20261128-XFD17): a head is data, a goal computes, and a quote holds a call (§1.3). The implementation design is [`docs/design/068-implementation.md`](../design/068-implementation.md) (reviewed 2026-09-29, decisions D1–D7).

## Relates to: kernel-language §5.3 ("A rule body evaluates both a goal and a value slot"), §8.3 (`=` "reduces both operands"; `<=>`, whose "only evaluation is head-normalizing a node" §1.1 replaces), §5.4 (bare names); WI-189 (the `↑` / `↓` staging brackets) and WI-190 (quasi-quote patterns), both open, which §1.3 relies on; [049](049-equality-and-unification.md) (`<=>`), [051](051-structural-vs-semantic-equality.md) (semantic `=`), [058](058-modular-instances.md) (dictionaries), [060](060-clause-level-requirements-and-typed-heads.md) (clause-level requirements); `docs/design/abstract-interpreter-and-rules.md` §3.3 (the WI-580 unfold).

## Tracked by: the `proposal-068` tag, in this order (2026-09-26). WI-20260926-ACG10 — the review, `docs/design/068-implementation.md` and §8 step 1's census; WI-20260926-CYNPE — resolver scheduling, blockers and parking (§2.2); WI-20260926-K4JGC — the evaluation strategy (§1.1–1.2), independent of CYNPE; WI-20260926-7D48J — one rule-clause typing for 060's inference and §3's fragments, after WI-20260925-P7VP4; WI-20260926-DSEXA — dictionary blockers, the per-consumer reductions retired, the unfold threading dictionaries (§8 steps 3–4), after K4JGC and 7D48J. WI-20260924-35E14 waits on CYNPE, WI-20260827-XBHX3 on DSEXA; WI-20260923-KCNA0, WI-20260908-FJG8B and WI-20260909-M8QWJ get their loud side (§2). The library route for `Set` is WI-20260926-QCJ0B; no library sort is a dependency of the rule (§2.3). Added 2026-10-11: WI-20261011-2S5FP — a compound expression in a value slot (an `if`, a `let`, a `match`), which §1.1's strategy did not evaluate (delivered; decided 2026-10-26: an `if` is a fragment root, §1). Added 2026-10-15: WI-20261015-ZPETZ — the bridge's host entry and the in-body dispatch as one dispatch, so a route taught to one is a route of both (found delivering a rule-body `Error.reify`). Also from that review: WI-20261015-8Z5TK — a function value reaching a clause through its head drops the match silently; WI-20261015-8JYER — a lambda in a constraint guard keeps the parser's pattern marker; WI-20261015-16DPK — the bridge runs with no step cap; WI-20261015-C9802 — `?f <=> lambda () -> body` parses as a function type. Added 2026-11-02: WI-20261102-ED298 — a term bound to a variable is read as a call wherever the binding is read, so a reflected term whose functor names an operation (`make_fn("anthill.prelude.Int64.add", …)`) answers nothing once it passes through a variable (§1.2–1.3). Added 2026-11-29: WI-20261128-XFD17 — a call in a `Term` field is three terms by where it is written; decided 2026-11-29 (§1.3); the analysis is in `docs/design/term-positions-and-quotes.md`. WI-20261129-V7KRE: nothing inside a quote is computed in an operation body, and a quote is a `Term` to the typer. WI-20261129-37RSR: a term is never called implicitly — `eval[T]`, `call`, and no value run where it is read (§1.3).

## Terms used here

- **Head**: what a rule or a fact defines, to the left of `:-`, or the whole fact. A head is data
  (§1.3).
- **Goal**: what a rule body or a query has to prove, to the right of `:-`. A goal's ARGUMENTS
  are the terms inside it: in `p(n: add(?x, 1))`, `add(?x, 1)`.
- **Expression**: a value to compute. That is an operation's argument, an operand of `<=>`, `=`,
  `===` or another comparison, an equation's replacement, or an operation body.
- **Data**: a term whose value is itself. That is a literal, a construction (an entity applied), a
  predicate applied, a connective (`not`, `and`, `or`) or a quote. In an expression, `not` /
  `and` / `or` are the `Bool` operations (kernel-language §6.6).
- **Call**: an application of an operation. Its value is what evaluation produces (§1).
- **Functional fragment**: a maximal subtree of a rule body rooted at a call, at a binder form
  (`lambda` / `let` / `match`) or at an `if`. It is the unit that is typed and evaluated (§1, §3).
- **BLOCKED**: a call blocked BY A VARIABLE. It cannot be evaluated yet, because its evaluation
  reads a variable that is still unbound, its BLOCKER, and it is evaluated once a blocker is bound
  (§2). The GOAL that holds it is DELAYED: it waits behind its siblings (§2.2). Until 2026-11-29
  this state was called SUSPENDED, a word proposal 076 also uses, for a deferred search branch. The
  code still says it that way: a call `Suspend`s on its blockers (`suspended_on_blockers`), and the
  resolver delays a goal (`delay_goal`, `DelayMode`).
- **UNREDUCED**: a call that can NEVER be evaluated, because no implementation is reachable for
  it: no body, no host function, no provider (§2).
- **Quote**: `quoted(term: …)`, which holds a call as data. Nothing inside it is evaluated (§1.3).
- **`eval[T](t)`, `call(t)`**: the operations that run a term. `eval` computes the value of the code a
  term holds, and `call` proves the goal it holds. A term is never called implicitly (§1.3).

## The problem

The language already says what an operation application in a rule body is. §8.3: `=` "reduces
both operands". §5.3: "A rule body evaluates both a goal and a value slot". An operation and an
entity constructor are distinct declarations, so — unlike Prolog, where `1+2` is legitimately a
term — `C.tag(red())` is a computation and `box(v: 1)` is data.

The rows below were MEASURED before §1 and §2 were built (WI-20260926-K4JGC and WI-20260926-CYNPE,
2026-09-30); they are the problem the rule answers. The implementation did not hold to it once the
call was NESTED. MEASURED on `main` at `fa32695e`,
with `C.tag` a bodied `match` operation (`tag(red()) = 1`) and `String.contains` host-mapped.
`(total, definite)`:

| goal | answer | truth |
|---|---|---|
| `String.contains("abc", "b") = true` | (1, 1) | 1 |
| `bb(v: String.contains("abc", "b")) = bb(v: true)` | **(0, 0)** | 1 |
| `box(v: C.tag(red())) = box(v: 1)` | **(0, 0)** | 1 |
| `?v <=> box(v: C.tag(red()))` | (1, 1), and `?v`'s field `v` is **the call `tag(red())`** | `?v = box(v: 1)` |
| `?v <=> box(v: C.tag(red())), ?v = box(v: 1)` | **(0, 0)** | 1 |
| `box(v: ?n) <=> box(v: C.tag(red())), ?n = 1` | (1, 1) | 1 |

The first two rows differ only in depth; the last two differ only in how the same equations are
spelled. The refutations are DEFINITE, so `not(...)` over any of them proves a falsehood.

The same call passed as a GOAL ARGUMENT meets head matching, which is structural and evaluates
nothing (`unify_match_values`). And a call that cannot run yet is treated one way at the top of a
`<=>` operand and another way inside it. MEASURED on `main` at `92e2e774`, with `fact p(1)`:

| goal | answer | truth |
|---|---|---|
| `p(C.tag(red()))` | **(0, 0)** | 1 |
| `not(p(C.tag(red())))` | **(1, 1)** — NAF proves a falsehood | 0 |
| `?v <=> C.tag(?c)` | (1, 0), residual `unify(?_, tag(?_))` | conditional |
| `?v <=> box(v: C.tag(?c))` | **(1, 1)**, `?v = box(v: tag(?_))` — the stuck call bound as data | conditional |

A BODY-LESS SPEC OPERATION in a value slot is compared as data too, wherever it is written.
MEASURED at `028e13f8` while reviewing WI-20260925-PRVA2 (its item (d), moved to 068):

| goal | answer | truth |
|---|---|---|
| `WeakOrd.compare(1, 5) = -1` | **(0, 0)** | 1 |
| `below(1, 5)`, `rule below(?a, ?b) :- PartialEq.eq(WeakOrd.compare(?a, ?b), -1)` | **(0, 0)** | 1 |
| `not(below(1, 5))` | **holds** — NAF proves a falsehood | 0 |
| `WeakOrd.compare(1, 5, ?r)` — the functional-relation form | `?r = -1` | `-1` |
| `?r <=> WeakOrd.compare(1, 5)` | **definite**, `?r` = the unreduced `compare(1, 5)` | `-1` |
| `?r <=> Conv.twice(m(v: 3), "km")`, `twice` a `@[simp]` law whose right side calls body-less `conv` | conditional, `unify(?_, add(conv(..), conv(..)))` — the rewrite leaves its calls unpinned | 14 (untagged) |
| `?s <=> "km", Conv.tag(?s, ?r)` — no argument at `Conv`'s carrier parameter | **(0, 0)**, silently | 3 with `require[Conv[…]]`; otherwise refused at load (060 §3's anchor rule) or undecided |

Under §1 a ground carrier dispatches, so the first five rows answer their truth. The `@[simp]`
row is why §3 types fragments with simp OFF. A sibling row — `Desc.isGood(leaf())` written as a
GOAL answered nothing and `not(...)` over it held — was the Bool view reading the spelled functor
instead of the typer's pin, and was fixed inline (`dispatched_bool_relation`).

One more consumer judges a call without evaluating it: WI-670's OPEN-TIME REFUTATION
(`body_refuted_by_ground_conjunct`) reads a conjunct's discrim candidates, behind a hand-kept
list of the routes `step_init` answers off the tree. In `rule r(?x) :- ground(?x), p(add(?x,
1))` over `fact p(3)` it keys `add(…)` structurally and refutes the clause where §1 would
evaluate `add` and answer. The implementation must teach it §1's fragments, or have it refuse to
judge an atom holding one.

The same happens where the operation has NO implementation at all, as an abstract spec legitimately
may. `Set.empty` / `insert` / `union` / `intersection` / `difference` have no body, no host mapping
and no provider; with sets written as `insert`/`empty` chains:

| goal | answer | truth |
|---|---|---|
| `insert(insert(empty(),1),2) = insert(insert(empty(),2),1)` | (1, 1) | 1 |
| `intersection({1,2}, {2}) = {2}` | **(0, 0)** | 1 |
| `not(intersection({1,2}, {2}) = {2})` | **(1, 1)** — NAF proves a falsehood | 0 |
| `union({1}, {2}) = {1, 2}` | **(0, 0)** | 1 |

The missing implementation is not the defect. The refutation comes from comparing the unevaluated
`intersection(…)` term as data; under §2 that application is UNREDUCED, the comparison is UNREDUCED,
and the answer is undecided rather than false.

The WI-580 unfold (`unfold_eq_operand`) shows the same thing from its side, with the gate that
declines it whenever the other operand carries a bodied call (WI-20260827-XBHX3):

| goal | gate on | gate off |
|---|---|---|
| `C.bpick(?c) = box(v: C.tag(red()))` | (1, 0) | (1, 1) `?c = red` — the true answer |
| `C.pick(?c) = C.mk(red())` (custom `Eq`, WI-20260827-P1TPE) | (1, 0) | **(0, 0)** — a wrong refutation |
| `append(?a, [3]) = append(?b, [4])` | (1, 0), 0.3 ms | (32, 0), 14 ms — the recursion no longer terminates against OTHER |

A third symptom is a call that is not evaluated read as a FAILURE (WI-20260924-35E14). With `Colour`
providing `Score` (`score`: red 1, green 2, blue 3):

| goal | answer | truth |
|---|---|---|
| `rule early(?x) :- domain_member(?x, Colour), Score.score(?x, 3)` | `blue` | `blue` |
| `rule late(x: Colour) :- Score.score(x, 3)` | **no solutions** | `blue` |
| `rule unbound(?r) :- Score.score(?v, ?r)` | **no solutions** | a conditional answer |

`Score.score(x, 3)` is the functional-relation view `f(args, ?r)`. With `x` unbound the bridge declines,
and the WI-938 hook "falls through to ordinary candidate selection instead, which is the pre-WI-938
behaviour (no answer)"; no clause is written for `score/2`, so the goal fails — no residual, no
warning. The typed head's generator is appended after the body (060 §2.2), so in `late` the call runs
before `x` is bound and never runs again. Under §2 the call is BLOCKED with blocker `x`: it rotates,
is asked again once `x` is bound, and answers `blue`; in `unbound` it stays blocked and ends as a
conditional answer carrying the call. The bridge declines for three reasons — an unbound argument, no
supplier, a supplier tie — and at that commit all three collapsed into that one fall-through; under §2 the
first is BLOCKED and the other two UNREDUCED.

**The cause is that a rule body is an untyped term.** An operation body is checked by the
bidirectional typer (`check_operation_bodies`): every call gets an inferred type and a `CallClass`
stamp, and eval runs it strictly, arguments first. A rule body gets `type_rule_bodies`: variable
types are collected, a few goal-position shapes are handed to the typer, and a DATA slot is only
name-checked (`data_functor_error`, WI-1058). So nothing records "this node is a call"; the resolver
re-decides it from the VALUE at run time, separately in each consumer, and each consumer reduces
to a different depth:

| consumer | how deep it reduces |
|---|---|
| `eq` / `cmp` / `arith` (`reduce_operand`) | the top of each operand |
| `<=>` (`unify_values`) | every level it recurses into — but a BIND stores the interior unreduced (`unify_bind`) |
| the WI-580 unfold | nothing: it reads OTHER unreduced, hence the gate |
| head matching (`unify_match_values`) | nothing: a call in a goal argument is structure |
| WI-670's open-time refutation (`body_refuted_by_ground_conjunct`) | nothing: a conjunct's discrim candidates, structurally |

## 1. The rule

**An operation application written in a rule body denotes its VALUE, at any depth — including
under an entity constructor, a tuple, a collection literal, or as the argument of a goal — exactly
as it does in an operation body.** It is evaluated strictly, arguments first, by the evaluator that
runs operation bodies, with the same dispatch, dictionaries and effect rules. The one exception is
a quote (§1.3). A head is not a body: it is data (§1.3).

**A value is what evaluation produces** — no other notion is needed. An entity application and a
literal evaluate to themselves; an operation application is replaced by its result. An application
in a body that has not been evaluated is not a value: it is BLOCKED or UNREDUCED (§2), and it is
never compared as data.

The unit is a **functional fragment**: a maximal subtree of a rule body rooted at an operation
application, at a binder form (`lambda` / `let` / `match`) or at an `if`. A compound expression is
evaluated where it is written (kernel-language §5.9), and a lambda's value is the function. The walk
that finds fragments descends through goal connectives, predicate atoms, entity constructors and
tuples. In `C.bpick(?c) = box(v: C.tag(red()))` the fragments are `C.bpick(?c)` and
`C.tag(red())`; `box(…)` is data. An in-body proof is refused in a rule body (kernel-language
§5.10).

**Data is typed, not evaluated** (`docs/design/068-implementation.md` §6.2). An entity construction
in a rule or a fact has each argument checked against its field and its type given to its
position, and the clause's variables are typed as a whole from every position that declares a
type. Nothing in data is rewritten.

### 1.1 One evaluation strategy

Every consumer that reads an operand — `<=>`, `=` / `neq`, `===`, `cmp`, `arith`, and the
arguments of a goal before its head is matched — first evaluates it by ONE strategy:

**evaluate each side until what is left is a variable, a BLOCKED call, or an UNREDUCED call**
(§2), replacing every call WRITTEN in it that can run by its value. A variable's value is not
evaluated again: a term is never called implicitly (§1.3). The consumer then works structurally
on what is left. For `<=>`:

1. a functor or constant mismatch ANYWHERE fails, definitely — no value of a stuck call can
   repair a mismatch at another position;
2. a variable binds, occurs-checked;
3. a stuck call against anything is set aside as a PENDING pair;
4. when a bind in step 2 bound a blocker of a pending BLOCKED call, that call is evaluated
   again and its pair re-enters the walk — within the same goal. So
   `pair(?c, box(v: C.tag(?c))) <=> pair(red(), ?v)` answers `?v = box(v: 1)`, definite,
   although `?c` was unbound when evaluation first reached `C.tag(?c)`;
5. no pending pair left: success, definite. A BLOCKED pair left: success conditional on it,
   carrying its blockers (§2.2). An UNREDUCED pair left: undecided, never retried.

Two stuck subtrees that are IDENTICAL unify by reflexivity: a pure operation applied to the same
arguments has the same value, whatever it is.

`<=>` never DISPATCHES: after evaluation it is structural unification, the same comparison head
matching makes. `=` never binds, and runs the same evaluation before its test. `let ?v = e` stays
sugar for `?v <=> e`.

### 1.2 Evaluation stores no unevaluated call in a binding

Where step 2 would bind a variable to a subtree that contains a BLOCKED call (defined in §2:
one that cannot be evaluated yet, because it reads a variable that is still unbound), the call is
replaced by a fresh variable `?t`, and the pending equation `?t ≐ call`, with the call's blockers,
joins the frame as a delayed goal:

```
?v <=> box(v: C.tag(?c))    ⇒    ?v = box(v: ?t),  pending  ?t ≐ C.tag(?c)  (blocker ?c)
```

So no consumer can meet an unevaluated call inside a value evaluation bound and compare it as
data. The WI-938 hook's "`?r` bound to the call and reported as a definite answer" is
unrepresentable, not guarded against. The pending equation is an ordinary delayed goal: it is
asked again once `?c` is bound, and residualized, a conditional answer, if nothing binds it.

A binding made by MATCHING A HEAD can hold a call the head was written with, since a head is data
(§1.3): `IntWrapper(x: ?v)` over `fact IntWrapper(x: id(7))` binds `?v = id(7)`. That call is a
value, and a value is never run where it is read: `?y <=> ?v` binds `?y = id(7)`, and
`eval[Int64](?v)` is `7` (§1.3). What `Int64.add(?v, 1)` answers, code where a number is
needed, is open (§7).

*History of §1.*
- 2026-09-26, the second review round (WI-20260926-ACG10): the rule, §1.1 and §1.2. §1.1 replaced
  a `<=>` that evaluated only the node its walk was at and stopped at a bind, so what a bind
  stored was never visited (the problem section's `?v <=> box(v: C.tag(red()))` row). §1.2
  replaced the first round's "`<=>` binds the application itself, which keeps its BLOCKED /
  UNREDUCED mark".
- 2026-10-21 (WI-20261013-GGXCX): data is typed. Before, the walk that found fragments never typed
  data.
- 2026-10-26 (WI-20261011-2S5FP): an `if` is a fragment root, a lambda's value is the function, and
  an in-body proof is refused.
- 2026-11-29 (WI-20261128-XFD17): a head is data (§1.3), so a binding made by matching one can hold
  a call the head was written with.

### 1.3 Data is what is quoted

**A head is data.** A fact's, a rule's and a constraint's head is stored and matched as written:
typed, never evaluated (§5), and nothing in it is wrapped. A construction, a predicate's
application and a connective are patterns, nested freely. An operation's call in a head is a
symbolic term. It is a LAW about the operation, ground or over variables, which an implementation
or an override is to be proven to comply with. A law over a family of types is written once, in
its spec, as `Ring`'s `distrib` is. A goal computes such a call where it can (§2), so a goal
written the same way does not meet a head holding a call that can be computed. An equation's head
is read as its rewrites need it.

**A goal computes** (§1). An operation's call in a goal's argument, in a query and in an expression
is computed before the goal is matched, and one over an unbound variable waits (§2). A
construction in a body computes its fields, as the same construction in an operation body does. A
construction, a predicate's application and a connective themselves stay data. A query reads as a
rule body does.

**A quote holds a call as data where it would be computed.** A call held as data is the ordinary
entity `anthill.reflect.quoted(term: …)`, a `Term`, on whatever carrier it rides, and it holds what
is written: `quoted(term: add(mul(2, 3), 1))`. `make_fn` builds the same shape, and a call a call
returns is held in one.

**A term is never called implicitly** (the user, 2026-11-29: "We should not implicitly call term
(it should be operation for it)"). A value is never run where it is read: a quote, a part a pattern
takes out of one, and a call matched from a head alike. Only an operation runs it:
- `eval[T](t)` computes the value of the code `t` holds, once, and checks at run time that it is a
  `T`;
- `call(t)` and `execute` prove the goal it holds.

So `term_to_string(?a)`, over `?a = mul(2, 3)` taken out of a quote, is `"mul(2, 3)"`, and
`eval[Int64](?a)` is `6`. Only code WRITTEN in a body or an expression is computed (§1). Whether a
value came from a quote does not matter.

- Nothing inside a quote is evaluated, in a rule body and in an operation body alike. Its contents
  go through TYPING, names resolved and types and dispatch decided by the fragment typer of §3. A
  call to an operation with no implementation is not an error inside a quote: nothing calls it,
  so the load error of §2.2 is for call sites outside quotes.
- In a head and in a goal's argument a quote is a construction like any other. Code held as data
  is therefore written quoted on both sides: `fact held(w: Witness(goal: quoted(term: id(true))))`
  meets the goal `held(w: Witness(goal: quoted(term: id(true))))`.
- `<=>` unifies two quotes as data, and the code readers (`term_to_string`, `term_functor_name`,
  `term_field`) read the code inside. A quote prints as itself, and reloads as the same data in any
  position.
- A logic variable inside a quote is a hole: `quoted(term: add(?x, 1))` with `?x = 5` is
  `quoted(term: add(5, 1))`. The bracket `↑e` (WI-189) and quasi-quote patterns (WI-190) are open,
  and until they exist a quote is written `quoted(term: …)`.
- A field or a parameter declared `anthill.reflect.Term` reads as any other. A const in it is its
  value, and a bare entity name is its construction. A name held as data is written
  `quoted(term: WorkItem)`.
- A quote of a NAME, bare or dotted, is the name itself (decided with the user 2026-11-29):
  `quoted(term: tagged)` is `tagged`, `quoted(term: Tagged.tagged)` is the constructor's name, and
  `quoted(term: K)` is the name `K`, not its value. So a name held as data meets the name a
  reflection fact stores (`DeclarationMeta(name: …)`). A call, and any other content, keeps the
  wrapper.
- That strips ONE level, the name's own, and is asked of what is WRITTEN inside the quote. A quote
  of a quote keeps the outer one: `quoted(term: quoted(term: K))` is `quoted(term: K)`. So a pattern
  that takes a quote apart, `held(w: Witness(goal: quoted(term: ?c)))`, reads `?c = K` from a fact
  written with two levels. A fact written with one level holds the bare `K`, which the pattern
  does not meet; it is read bare, `held(w: Witness(goal: ?g))`.
- `eval` removes one level likewise, and does not recurse. `eval[Term](quoted(term: quoted(term:
  e)))` is `quoted(term: e)`, data, and a second `eval` runs `e`.
- `as_term(e)` is NOT a quote: it reflects the VALUE of `e`, which §1 evaluates first.

**Running a quote.** A query whose goal is a quote unwraps it once and proves the goal it holds
(`execute`), and so does `call(t)` in a rule body, as Prolog's `call/1` does. A variable of type
`Term` written alone as a goal is refused at load: a term is called by an operation, so the goal
is written `call(?g)`. A variable of another type written as a goal is unchanged. A quote inside
the goal stays data, as the same goal written in a rule body keeps it (§6).

**The way back is a splice that evaluates.** `eval[T](t)` is the splice as an operation, and
`↓[T] t` (WI-189) is its bracket. It checks `t` against `T` and returns a value of `T`, running a
quoted call once: `↓[Int64] ↑C.tag(red())` is `1`. A plain `Term` need not be a well-formed `T`, so the check is at
run time; `term_as_entity[E](t: Term) -> Option[T = E]` is today's partial, entity-only form of
it. A TYPED quote — `Term[T]`, as Scala's `Expr[T]` — is deferred: it would make the splice total
and checked at load, and changes nothing above.

With the rule, every row in the problem section answers its truth column, or is undecided where
the operation has no implementation (§2), and `?v <=> box(v: C.tag(red()))` binds `box(v: 1)`.

Not part of the rule:
- a hole takes a value; code is built from parts at compile time, by a macro's `make_apply`;
- quote levels are what is written;
- what a `Symbol` slot reads;
- a source position on a quote;

*History.*
- 2026-09-26: the quote produced a plain `Term`, a slot declared `Term` was a quote context, and a
  head was an implicit quote.
- 2026-11-02 (WI-20261102-ED298): the quote became the entity `quoted(term: …)`, and a call written
  in a head's `Term` field was stored in one.
- 2026-11-29 (WI-20261128-XFD17, decided with the user; the analysis is in
  `docs/design/term-positions-and-quotes.md`): a head is data and is never wrapped, and a `Term`
  field reads as any other. A term is never called implicitly; `eval[T]`, `call` and `execute` run
  it. A quote holds what is written: before, a head stored a written quote with each call inside
  it quoted too, and `make_fn` built that shape.

## 2. When an application does not reduce: BLOCKED or UNREDUCED

An application that was not evaluated is in one of two states. They are close — neither is a value,
neither is compared — but they are not the same, and treating them as one costs both diagnosis and
time (§2.2).

- **BLOCKED** — it cannot be evaluated YET. Its evaluation **reads** a value that is an unbound
  variable — matches on it, compares it, computes with it, hands it to a host function, branches on
  it, dispatches on its carrier, calls through it, or needs a dictionary its type would decide — or
  its dictionary is a flex `?d` that a later goal may bind. It carries its **blockers**: those
  variables. Evaluating it again makes sense only after one of them is bound. An unbound variable an
  argument holds and the evaluation does not read does not block it:
  `List.splitFirst(cons(head: f(), tail: ?t))` evaluates to `some(pair(f(), ?t))`. (Decided with
  the user 2026-10-21, WI-20260925-SHED7: implemented first as "an argument holds an unbound variable
  anywhere", which made a check over a list being built wait for the whole list.)
- **UNREDUCED** — it can never be evaluated. No implementation is reachable for it: no body, no host
  mapping, no provider supplies it. It has no blockers, so nothing it could wait for exists, and it
  is never re-evaluated.

### 2.1 The dictionary decides which

| dictionary | meaning | the application |
|---|---|---|
| **flex** — an unbound `?d` | a goal in this derivation may still bind it (a later `find_dictionary`, a clause condition) | **BLOCKED**, with `?d` among its blockers |
| **rigid** — no instance is chosen and none will be | no implementation is reachable | **UNREDUCED** |
| **concrete** — bound to a provider | the implementation is known | is **called**; a provider that lacks the member is a **loud error** |

A rule's dictionary slot that nothing binds is not made rigid by generalizing the rule over it: a
rule's variables are opened fresh at every use, so such a slot is flex. And a CONCRETE carrier with
no provider — KCNA0's `Desc.tag()` at `Blue`, which provides nothing — is a load error, not an
abstract instance.

**Where `?d` comes from: TYPING creates it** ([060](060-clause-level-requirements-and-typed-heads.md),
WI-20260925-P7VP4, in progress). The evaluator does not find a rule-body call's dictionary from
the argument values. A call's `requires` become CONDITIONS OF THE CLAUSE — one generated
`find_dictionary(…, out: ?d)` goal before the call, the call carried as `apply_within(fn, args,
requirements = [?d])` — and `?d` is the clause's implicit parameter: supplied by a citing caller,
or derived by that goal (P7VP4's INFER decision). So:

- a FLEX dictionary is a variable typing created and named, and the goal that may bind it is known
  at typing too — a BLOCKED call's dictionary blocker is read off the call, not discovered;
- what 060 refuses at typing — a `require` no anchor grounds (060 §3), a concrete carrier with no
  provision (WI-20260917-NR6FJ) — never reaches run time as a RIGID dictionary;
- where the typer pinned the dictionary at a concrete carrier, nothing is generated and the call
  is CONCRETE;
- a call inside a QUOTE (§1.3) generates no condition: it is not called, so demanding its
  dictionary would make the clause resolve an instance for code that never runs.

### 2.2 What each state does

**BLOCKED waits until the end of the CURRENT GOAL**: behind the other goals of the body it was
written in, and no further (the user, 2026-11-24 and 2026-11-28: "when I think about delay, I think
about delay in the current goal, not global"). When one of its blockers is bound it is **woken**: it
is asked next, before any goal that is ready — those added since it was blocked included — and the
binding counts as progress toward the residualization gate. While none of its blockers is bound it
is skipped WITHOUT being evaluated again. When its goal has nothing else left it is handed to the
caller, and at the query's scope it is the residual: a conditional answer. As built, the scope is
not kept yet: a blocked goal waits behind every goal, its callers' included, and so leaves its body.
[076](076-goal-scope-in-the-search.md) §6 Stage B keeps it in its own scope.

The blockers are what make the retry cheap: the evaluator blocks BECAUSE it needed a particular
variable, and names it, so a goal is evaluated again only once that variable is bound. A bridge run
still builds a fresh interpreter, registering the builtins, on every call
(`run_in_bridge_interp`). WI-20261115-GSA4F removes that: a call made from a rule body is to cost
what a goal costs.

**UNREDUCED is never retried.** It is evaluated ONCE and PARKED on the frame with its cause. It stays
behind its siblings — a sibling may still FAIL and refute the clause, and a refutation must win over
an undecided answer — but it is never asked again, and it joins the residual as a NAMED cause
(KCNA0's acceptance) or a fault. The resolver keeps the two answers apart: `BuiltinResult::Delay`
is "a PROMISE: re-ask me", and `BuiltinResult::Unknown` is "an ANSWER: … nothing will ever
instantiate it". A parked goal keeps its PLACE behind its siblings and is not evaluated again.

- **At load, it is an ERROR at a CALL SITE whose implementation the typer can decide is
  unreachable** — the site, not the declaration: declaring a spec operation that providers are meant
  to implement is legal, and a HEAD, an equation's side or the inside of a quote (§1.3) is a
  pattern or data, not a call. Three cases,
  each decided without a run-time value:
  1. the operation has no implementation of ANY kind — no body, no host mapping, no `@[simp]`
     defining equation, no relational rules — and is not a spec operation, so no provider could
     supply it (FJG8B / M8QWJ). Decided by the operation alone — and so, DECIDED 2026-10-17 (the
     user, with WI-20260909-M8QWJ), refused at the operation's DECLARATION rather than at each
     site: nothing loaded later can supply it, every use fails alike, and the declaration is where
     the defect is (kernel-language.md §5.4). What stays legal to declare is unchanged — a spec
     operation, which a provider is meant to implement;
  2. a spec operation called at a carrier the typer resolves to a CONCRETE sort, which provides no
     instance supplying the member (KCNA0's `Desc.tag()` at `Blue`);
  3. a spec operation called at the spec ITSELF, which nothing provides.
- **At run time otherwise** — where the carrier depends on something the typer does not fix: a
  type variable of the rule (opened fresh at each use, so the dictionary is flex and the call is
  BLOCKED first), a variable whose type nothing determines (the WI-282 exemption), a projection
  grounded only by the call's arguments (KCNA0's q1), an untyped carrier (§6). Where the carrier
  turns out to provide no instance, the requirement is known not to be available and the goal
  FAILS — a written `require[X]` and the condition a call owes unwritten alike — and a call whose
  body reads a requirement its arguments fix at such a type has no value (ABSENT). Where a
  provider exists, its dictionary is threaded to the call. A missing provider is no undecided
  answer (decided with the user 2026-10-14, WI-20261013-GFS6A).

**A comparison takes the state of its operands** (decided in review). `=` / `neq`, `===`, `cmp`,
`arith`, and `<=>` where it must compare rather than bind: an operand that is BLOCKED makes the
comparison BLOCKED, carrying the operand's blockers; an operand that is UNREDUCED makes it
UNREDUCED. Where both occur, UNREDUCED wins — no binding can make the comparison decidable. No
consumer compares either kind as data, and none dispatches to a carrier's `eq` over one: dispatch
reads the operand's value, and there is none yet.

**Marks.** A state that does not depend on the derivation may be marked on the NODE: "no
implementation is reachable at this call" is a property of the call site when its carrier is
static, so the typer can mark the fragment (and refuse it at load). What depends on the derivation —
the blockers, which are variables of this derivation — is recorded on the frame's goal entry, never
on the occurrence: occurrences are `Rc`-shared across derivations and branches, so a σ-dependent
mark on one would leak into another.

*History of §2.2.*
- 2026-09-26: a blocked call (then SUSPENDED) "rotates behind its siblings", and a missing provider
  made the call UNREDUCED, parked, and part of the residual as a named cause.
- 2026-09-30 (WI-20260926-CYNPE): the blocker check and parking. Before, `delay_goal` (`resolve.rs`)
  moved a delayed goal to the back and counted consecutive delays; every time a sibling made
  progress the count reset and the goal was evaluated again from scratch; and an `Unknown` cost the
  same rotations a `Delay` did.
- 2026-10-14 (WI-20261013-GFS6A): a missing provider makes the goal fail, not undecided.
- 2026-10-21 (WI-20260925-SHED7): a woken goal is asked next. Asked on its turn, a check waiting on a
  variable a generator binds saw only what the generator had finished: `splitFirst(?r3) <=> none()`
  over a list the typed head's `fill` was building rejected each finished list and never cut a
  longer one, so the search ended at the depth limit.
- 2026-11-24 / 2026-11-28 (the user): "behind its siblings" was meant as the end of the current
  goal, not the end of the resolvent. 076 Stage B builds it.

### 2.3 Library code is not part of the rule

The rule is stated without reference to any library sort, and no library sort's interpretation is
an input to it (decided in review). An abstract spec whose operations have no implementation is
legitimate: its applications are UNREDUCED, and a comparison over one is UNREDUCED, never false.

One consequence is stated so it is not discovered: `Set`'s operations have no implementation, and
its equality is decided by comparing unevaluated `insert` / `empty` terms — its `eq` / `contains` /
`subset` rules match them in their heads — so those comparisons (the five `wi616_semantic_eq_test`
rows WI-1057 measured) are UNREDUCED. The library had two routes, neither a condition of the
rule: give `Set` an implementation, or keep its algebra symbolic. WI-20260926-QCJ0B took a third,
decided with the user 2026-11-30: `Set` is a spec its providers implement — `HashSet` the
stdlib's — with no rules of its own, and a set literal is built by typing through the provider
its element type selects. Its laws stay, about its operations (a head is data, §1.3); a
comparison over a value no provider made stays UNREDUCED, as the rule says.

## 3. Rule-body operation applications are typed as in an operation body

Each functional fragment is typed by the operation-body typer (`type_check_node_at`), in an
environment carrying the rule's variable types (as `type_rule_bodies` already installs for a dot).
This answers the three reasons WI-1058 recorded for not typing a data slot, because those reasons
were about typing DATA nodes, and a fragment is not one:

1. **Lost expectation.** A fragment's root call synthesizes its type from its signature, and its
   arguments get their expectations from the parameters — as in an operation body. The slot's own
   declared type (WI-20260904-50B2K's `declared` list) is the fragment's expectation where there
   is one.
2. **Lost scope.** Binder forms are fragments themselves, so nothing is typed outside its binder.
3. **Rewriting.** The rewrite WI-1058 measured was of DATA, which is never rewritten (§1). A
   fragment is typed with equations ON, as an operation body is, and the stored fragment is the
   rewritten one: with equations off, an operation whose only definition is its equation has
   nothing to run under a lambda, where its operation-body twin runs (design §6.2, decision 4).
   `@[simp]` never fires inside §1.1's evaluation; it keeps firing at resolve time under
   `ResolveConfig { simplify }`.

**Consequence: load errors.** A rule whose fragment is ill-typed, such as
`?x = box(v: String.length(3))`, is refused at load. Dispatch (pins, supplier ties, refusals) is
decided at load for every rule-body call, not only for spec-op calls (WI-1026 / WI-1043). A
variable whose type nothing determines (the WI-282 exemption) leaves its fragment partially typed,
and such a call keeps a value-directed dispatch at run time.

Typing assigns types and dispatch classification. It does not decide call-versus-data and reduces
nothing. Whether an application reduces is §2's question: answered at load where the typer can see
it (UNREDUCED as an error), and at run time otherwise.

*History of §3.* 2026-09-26: fragments were typed with simp OFF, so the only rewrites were dispatch
rewrites (dot → `Apply`, a spec-op pin). Reversed 2026-10-21 (WI-20261013-GGXCX; design §6.2,
decision 4), to equations ON.

## 4. Evaluate, block, narrow — or unreduced

At run time a fragment has four outcomes:

- **evaluate** — what it needs is known: it runs through the operation-body evaluator (the SLD→eval
  bridge) and is replaced by its value;
- **block** — its evaluation reads an unbound variable, or needs a flex dictionary: BLOCKED with
  its blockers (§2.2);
- **narrow** — its evaluation stops on a `match` whose scrutinee is an unbound variable: the resolver
  may case-split one alternative per arm (design §3.3, "abstract-interpretation-on-suspend"), which
  is how `append(?a, [3]) = [1, 3]` solves `?a = [1]`;
- **unreduced** — no implementation is reachable: parked, never retried (§2.2).

The rule is that every consumer (`=`, `<=>`, `===`, `cmp`, `arith`, head matching, the relational
views, the unfold, WI-670's open-time refutation) sees the same outcome for the same fragment — which §1.1 makes true by giving
them one strategy rather than one reduction each. Narrowing keeps its existing soundness gates (disjoint
arms; the P1TPE residual check).

## 5. What does not change

- Rule and fact HEADS are patterns, and data (§1.3): typed, never evaluated, never wrapped.
  `rule contains(insert(?, ?y), ?x)` matches the term. That holds for an operation call in a fact
  head too — `fact p(C.tag(red()))` is a pattern, not evaluated (decided in review). What a head is
  matched AGAINST changes: a goal's arguments are evaluated first (§1.1), so `p(C.tag(red()))`
  meets `fact p(1)` as `p(1)`.
- `=` never binds; `<=>` is structural and never dispatches — its operands are evaluated first
  by §1.1's strategy, which is the only evaluation either performs.
- `@[simp]` does not fire inside §1.1's evaluation (decided in the second review round): it runs
  operations with a body or a host implementation, nothing else. `@[simp]` keeps firing at resolve
  time under `ResolveConfig { simplify }`; firing it inside `<=>` would make `<=>`
  unification modulo the simp theory — 049's "E-unification" cell, which stays future work.
- `===` compares the VALUES of its operands, as it already does at the top of an operand: "never
  dispatches" is about the comparison, not the operands — `eq_operands` reduces both sides, and
  `struct_eq(dbl(2), 4)` succeeds (the `BuiltinTag::Eq` doc, measured under WI-20260910-FDPJ8).
  §1 extends that to every depth, so `box(v: C.tag(red())) === box(v: 1)` holds, where before §1 it
  answered 0. Decided in review (2026-09-26): the operands are reduced.
- The goal-position READINGS of §5.3: a `Bool` operation as a condition, `f(args, ?r)`. What changes is
  their behaviour on a call that is not evaluated, which follows §2 — BLOCKED rotates and is asked
  again, UNREDUCED is parked — instead of falling through to an empty answer (WI-20260924-35E14).
- Effects: an effectful operation is still declined by the bridge's empty effect registry (§5.3),
  and whether `Error` alone may run (WI-20260827-NFXPZ) stays open. The decline is reported, as
  a fault naming the effect (2026-10-16): it had left a bare residual, and a drain of the
  relation from an operation body died `relation_floundered`. The registry stops an
  operation that asks a handler; a host function that performs its effect itself (`Cell.set`, a
  store's writer) asks none and runs. Such an application is refused at load by its typed row,
  which the clause typing of §3 computes, and run time keeps the decline, reported, for a goal no
  typer sees (a row on WI-20260926-7D48J, amended 2026-10-16).

## 6. Carriers that are not typed

A query given to `anthill query`, a pattern built by `query_pattern_term`, and a goal built at run
time (an `or` branch bound through a head match, a σ-rebuilt `Entity`) carry no typing. They must
answer as the typed path does — one rule answering differently by how it reached the resolver is
the class WI-20260910-FDPJ8 and WI-20260906-7YPGM repaired. So the value-directed decision stays,
as the fallback for these carriers, and is held to the same outcomes.

## 7. Open questions

1. **Cost.** The bridge builds a fresh interpreter per call (`run_in_bridge_interp`), and
   WI-20261115-GSA4F removes it, so that a call made from a rule body costs what a goal costs.
   Evaluating per fragment makes fewer calls. To be measured, not assumed. §1.1 also gives up 049's laziness — `f(…) <=> g(C.tag(
   red()))` evaluates `tag` before failing on `f ≠ g` — which changes the work, not the answer.
2. **A typed quote** (`Term[T]`), deferred by §1.3. Adopting it would make `↓` total and checked
   at load; `Term` is an opaque, non-parametric sort today (`reflect.anthill`, `sort Term = ?`).
3. **Splicing a plain `Term` against 058 §3.10.** A plain `Term` carries no dictionary (§2.1: a
   quoted call generates no condition), so `eval[T](t)` (`↓[T] t`) over a quoted call whose operation `requires`
   would select an instance AT RUN TIME from the values — what 058 §3.10 ("instances are never
   chosen at run time") and 060's staging invariant forbid. Three ways out, to decide with WI-189:
   splice admits only calls that need no dictionary; the quote records the typer's pin in the
   `Term`; or the typed quote of item 2 carries the dictionaries.
4. **Code where a value is needed.** A term is never called implicitly (§1.3), so what does a call
   answer when its argument is code? `Int64.add(?v, 1)` over `?v = id(7)` is one case, and
   `Int64.add(?a, 0)` over `?a = mul(2, 3)`, taken out of a quote, is another. Where the typer sees
   that the argument is a `Term`, it is refused at load ("expected Int64, got Term"; write
   `eval[Int64](?a)`). Where it does not, as for a field declared `Int64` whose fact holds a call,
   the run-time answer is to be decided with WI-20261129-37RSR, which builds §1.3's rule.

## 8. Implementation — a sketch; `docs/design/068-implementation.md` owns it

1. **Measure first, change nothing:** type every fragment stamp-only with simp off; count the reports
   across the corpus; check the stamps land on the stored occurrences; and list the library code that
   relies on comparing an unevaluated application as data (§2.3), each to be tracked on its own.
2. **One walker, one evaluator:** a tree walker owning only the logical actions (walk data, apply σ,
   evaluate / block / narrow / park per fragment, §1.1's pending pairs and §1.2's fresh variable
   per stuck call), delegating every computation to the interpreter.
   The interpreter learns to CARRY a logic variable in bridge mode and to raise `Suspended` only where
   a value is needed, NAMING the variable — so the ground gate moves from "all arguments ground before
   the call" to "the value is needed", and a suspension carries its blockers. The frame's goal entry
   records the blockers, and an UNREDUCED goal is parked rather than rotated for re-evaluation.
3. **Retire the per-consumer reductions:** `reduce_op_value`'s call-by-name fold,
   `body_specialize`'s reducer and `unify_values`' evaluate-on-reach become the walker's; XBHX3's
   gate goes with the unfold reading OTHER as fragments. Goal arguments are evaluated before the
   head match, so `unify_match_values` stays structural.
4. **The unfold threads dictionaries** as clause conditions (as WI-20260925-P7VP4 does for rule-body
   calls) instead of declining every operation with `requires`.

Rust only: scaland has no typer. The spec edits (§8.3's evaluation paragraph and its `<=>` bullet —
"its only evaluation is head-normalizing a node" becomes §1.1's strategy — §5.3's "what the gate
still declines", §8.1's rule-body typing sentence) land with step 2, not before. The quote of
§1.3 is WI-189's to land; the kernel rule does not wait for it, only the library route of §2.3
does.
