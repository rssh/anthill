# What a `Term` position reads, and what a quote can do

## Status: decided with the user (2026-11-29). Candidate D (§8) with D-3: a head is data, stored and matched as written, never computed or wrapped, and a connective in it is data (B-1); a goal's argument is a value, computed as 068 §1 has it; `quoted(…)` is a wrapper whose content is never computed, and holds a call as data. A head that holds an operation's call is a law and is not refused (§11, point 2). A name in a field declared `Term` has no special reading (§11, point 1), and a quote of a name is the name, one level (§14). A term is never called implicitly: only `eval[T]`, `call` and `execute` run one, and a variable of type `Term` written alone as a goal is refused at load (§13, which replaces §11's point 3). Proposal 068 §1.1–§1.3 hold the rule. Built: the loader's side, by WI-20261128-XFD17. Open: the operation body's quote (WI-20261129-V7KRE) and the engine's side (WI-20261129-37RSR), §12. Q4–Q9 are not part of it.

## Opened by: WI-20261128-XFD17 (a call written in a `Term` field is three terms by where it is written).

## Relates to: proposal 068 §1.3 (a call is data only inside a quote) and its amendment of 2026-11-02 (WI-20261102-ED298: a call held as data is `quoted(term: …)`, and a call written in a head's `Term` field is stored as one); `docs/design/068-implementation.md` §5.3; kernel-language §6.3 ("a field declared `anthill.reflect.Term` holds a QUOTED term"; "a `Symbol` slot of a clause holds a NAME", WI-930); WI-20261001-KDMQS (a const in a `Term` field kept as written); WI-20260904-B8ESG (a name in a head's `Term` field is not judged); WI-20261127-ZMT3F (the connective in a computed slot); WI-189 / WI-190 (`↑` / `↓` and the quasi-quote, open).

## Record: `docs/measurements/068-1.3-term-positions/` — the fixtures, `runs.sh` and `record-2026-11-29.txt` (every row below, on 62973762d), and the census of what depends on today's reading, `census-2026-11-29.txt`, taken with `quote-probe.patch`.

## What opened it

One spelling written in three places is three terms. Over `entity Witness(goal: Term)` and
`operation id(b: Bool) -> Bool = b`, `Witness(goal: id(true))` is

| written in | the term built |
|---|---|
| a fact head | `Witness(goal: quoted(term: id(true)))` — ED298 |
| a rule-body goal | `Witness(goal: true)` — computed, so it meets a fact holding `true` |
| a query | `Witness(goal: id(true))` — as written, neither computed nor quoted |

so a goal written as the fact is written finds nothing, silently, and a rule body and a query
answer the same goal differently. `not(true)` is kept as written in the goal and the query, and
matches neither. Discussed, this is one cell of three questions: what a `Term` position reads in
each place (§1), what a quote can do once it exists (§2), and what depends on today's answers
(§3).

## 0. Data and a call

Every value here is a term, but a term is one of two kinds:

| the term | what it is | its value |
|---|---|---|
| `5`, `"s"` | a literal | itself |
| `some(5)`, `Witness(goal: r)` | a construction | itself |
| `p(n: 1)` | a predicate applied: a goal held as data, proved only when run | itself |
| `add(1, 2)`, `id(true)` | an operation call | another term: `3`, `true` |

DATA is a term whose value is itself, so nothing that reads it can change it. A CALL's value is a
different term. A quote matters only for a call: `quoted(term: add(1, 2))` keeps the term
`add(1, 2)`, where `add(1, 2)` alone means `3`. Quoting data changes nothing. A quote is itself DATA:
`quoted` is an entity, so `quoted(term: add(1, 2))` is a construction whose value is itself. A
quote is how a call is turned into data. That gives a term three states: data, a call, and a
quoted call, which is data holding a call. `not(true)` is both
kinds: as a goal it is the connective (data), and as a value it is `Bool.not`, a call whose value is
`false` (§7, B-1).

## 1. What a `Term` position reads today

Only an ENTITY's field declared `anthill.reflect.Term` is read specially. An operation's
parameter declared `Term` is not: `fact known(id(true))` over `operation known(g: Term) -> Bool`
stores the bare `id(true)`, and `known(id(true))` in a rule body finds nothing.

| written in the field | a fact / rule head | a rule body (goal, computed slot) | a query | an operation body |
|---|---|---|---|---|
| a variable (`?x`, a `let`'s `x`) | its value | its value | its value | its value |
| a const `K` (`= 5`) | the name `K` | the name `K` | — | `5` |
| an entity name `WorkItem` | the name | the name | — | the name |
| a name that resolves to nothing | not refused | — | — | — |
| a call `id(true)` | `quoted(term: id(true))`; not in an equation's head | its value, `true`; a connective as written | as written | its value |
| `quoted(term: id(true))` | itself, not wrapped again | itself | — | the call inside COMPUTED: `quoted(term: 3)` for `quoted(term: Int64.add(1, 2))` |

Elsewhere a const in a data slot is its value and a bare entity name an instance. Outside a
head, `quoted(…)` is not a `Term`: `let x: Term = quoted(…)` and `const X: Term = quoted(…)` are
refused ("expected Term, got quoted").

**The head store, a problem of its own.** A head is a pattern and is not evaluated, so a call in an
ORDINARY field of a fact head is stored as written. `fact IntWrapper(x: id(7))` holds the call
`id(7)` in an `Int64` field (record `t.int_stored`, `r.stored`). The same spelling in a body goal
computes `7` and misses the fact (record `t.int_call`). This is XFD17's split outside `Term`, and
it does not depend on how a quote is read (§6, Q10).

A `Symbol` field is the other place a name is read by the field's type (§6.3, WI-930: "a bare
name conforms whatever declaration it names"). Measured, it takes the bare name of a sort or of
a nullary constructor (`red`, `Color`) and refuses one of a constructor with fields, which it
reads as an instance (`rgb`: "expected Symbol, got Color"; `WorkItem`: "expected Symbol, got
WorkItem"). So today a `Term` field is the only place the name of an entity with fields can be
written as a name. A `Symbol` is made explicitly only from a `String`, by
`reflect.lookup_symbol(name: String) -> Symbol`.

## 2. What a quote can do today

- It runs through `execute` (a query whose goal is a quote is spliced), and the code readers
  (`term_to_string`, `term_functor_name`) read it. A pattern matches it written with the quote
  (`quoted(term: not(?x))`), not written as the code (`not(?x)`).
- It does NOT run as a goal in a rule body: `held(w: Witness(goal: ?g)), ?g` runs the stored
  `p(n: 1)` and answers nothing, silently, for a stored `quoted(term: not(p(n: 2)))` or
  `quoted(term: id(true))`.
- A `@[simp]` rule rewrites a call as it is written — `tag(Item(code: Int64.add(?a, ?b))) <=>
  ?a` fires on `tag(Item(code: Int64.add(1, 2)))`, its head never quoted — and the same quote
  written in place (`simpQuoted(quoted(term: Int64.add(5, 0)))` is 5). It does NOT fire on a
  quote reaching it through a variable or from a fact, with a subject written either way
  (`simpPlain(Int64.add(?x, 0))`, `simpQuoted(quoted(term: Int64.add(?x, 0)))`): a residual.
  The cause is not found.
- Holes are logic variables: `quoted(term: Int64.add(?x, 1))` with `?x = 5` is `quoted(term:
  add(5, 1))`, and a head with `?x` does the same implicitly. A hole is typed as the parameter
  it stands at, so it takes a value and not code: `?c <=> quoted(term: Int64.mul(2, 3))` passed
  as that `?x` is refused ("expected Int64, got quoted"). Only `make_fn` builds `add(mul(2, 3),
  1)` from parts (Scala's `'{ add($x, 1) }` with `x: Expr[Int]`).
- Levels: two levels written in a head's `Term` field are stored as THREE, two in a body as
  two, and `term_to_string` prints one, two and three alike.
- A name inside a quote stays the name in a head, in a rule body and in a goal, and the goal
  finds the fact: `quoted(term: WorkItem)` and `quoted(term: K)`. An operation body computes it
  instead. `quoted(term: K)` becomes `quoted(term: 5)`, and `quoted(term: WorkItem)` is refused at
  load as a construction missing its fields (record `n`).

**`NodeOccurrence` is a term too** (formerly `ExprOccurrence`; the two merged in WI-252). It is a
CARRIER of a term, one per source position, with its span, its owner and the type the typer gave
it. It is read through `TermView` as a hash-consed term is (WI-276):
- a goal and a `@[simp]` head match it;
- `views_structurally_equal` compares it with a hash-consed term by structure (WI-486);
- `occurrence_to_term` gives its `TermId` where one is needed.

One lowering refuses it: `execute`'s, with `LowerError::UnsupportedVariant("Node")`
(`kb/execute.rs`). So `quoted` and an occurrence do not differ as a term and a non-term.

**What `quoted` adds is a MARK: this call is data, and is not run.** A term headed by an operation
is ambiguous on any carrier: it is either the call or the code of the call. The evaluator goes
into data and runs the calls it finds there, an occurrence's included. It stops only inside
`quoted(…)` and inside the reflected expression forms, `lambda`, `let`, `match` and `if`
(`evaluation_descends`, `kb/resolve/evaluate.rs`). This is why the call `make_fn` builds is
`quoted(term: add(1, 2))`: it must not run when it is read later.

Whether a value is run AGAIN when it is read cannot be observed today without the head store
(§1). Every call's result is held in `quoted(…)` (`quoted_code`, applied in `evaluate_call` and
`evaluate_form`), and a part read out of a quote is quoted again. So the only bare call a value can
hold is one a head stored as written. Read through a variable, that call runs (record `r`):
- `rule bound(?y) :- IntWrapper(x: ?v), ?y <=> ?v` answers `?y = 7`;
- held as `quoted(term: id(7))`, it stays the quote.

Record `r` therefore shows the head store first, and re-running only behind it.

**A macro marks code by TYPE instead** (proposal 043.1). An operation whose parameters and result
are all `NodeOccurrence`, placed in a `@[simp]` rule's replacement, is handed its arguments' code
and not their values. It runs at compile time, and its result is spliced into the body:
- `rule where(?r, ?cond) <=> guarded_of(?r, ?cond) @[simp]`, with
  `guarded_of(r: NodeOccurrence, cond: NodeOccurrence) -> NodeOccurrence`.
- It reads code with `sub_occurrences`, `sub_occurrence_labels`, `occurrence_type` and
  `occurrence_term`, and it refuses with `reject(message, at)`.
- It builds code from parts with `make_apply(name, args: List[NodeOccurrence], from)`. The argument
  occurrences are reused in place, so a hole there takes CODE. That is Scala's `'{ add($x, $y) }`
  with `x: Expr[Int]`, at compile time.

So today code is marked two ways:
- by a wrapper, `quoted(…)`, at run time and in facts;
- by a declared type, a `NodeOccurrence` parameter, in a macro at compile time.

The "build from parts" requirement (§4) is met by the second and not by the first. Candidate B
(§5) keeps the wrapper alone. Candidate C marks code by the declared type everywhere, as a macro's
parameter does, and has the macro's cost: a computed value handed straight to such a position is
taken as its code. Not measured: whether `occurrence_term` gives a bare term or a `quoted(…)`.

**A quote keeps no source position today, because the places that hold one are tied to
`TermId`.** The clause store is not: it takes a head on any carrier and a body of occurrences
(`push_value_head_entry(head: Value, body_nodes: Vec<Rc<NodeOccurrence>>, …)`, value facts,
WI-348). What binds a quote to a hash-consed term is around the store:
- a fact head's occurrence holds its arguments as `TermId`s
  (`NodeKind::RuleHead { pos_args: Vec<TermId>, … }`, `kb/node_occurrence.rs`), so a quote stored
  in a fact has at most the fact's own span;
- the loader's quoting of a head's call goes through `quoted_code_term(t: TermId) -> TermId`;
- `execute`'s lowering refuses an occurrence (`LowerError::UnsupportedVariant("Node")`);
- `fact_dedup` is keyed on `TermId`, beside the carrier-neutral `value_fact_dedup` (WI-815);
- a quote built by `make_fn`, or held as a goal of a proof, is a hash-consed term with no position.

An occurrence that a pass builds keeps a pointer back to its source
(`OccurrenceOrigin::Synthesized { from, by }`).

## 3. What depends on today's reading

The census: the loads of the standard library, every example and anthill-todo, and the gate with
the probe on (13038 / 0 / 26 = HEAD).

- **The call wrap of a head**: `make_fn_rule_body_term_test` (three heads of its fixture) and
  `wi_cbrd2_typed_execute_test` (one). Nothing in the standard library, the examples or
  anthill-todo.
- **A const kept as its name**: five test files — `wi_kdmqs_const_data_slot_test`,
  `declared_field_type_readers_test`, `wi_byj0x_simp_rhs_dotted_member_test`, and consts in meta
  blocks, `wi_dv7dp_declaration_meta_test`, `wi_g9ea9_meta_block_token_test`.
- **An entity name kept as the name**: anthill-todo's document mapping on every load
  (`FlatRecord(functor: WorkItem, …)` and four more entities over `functor : Term`, nine facts),
  the loader's own `DeclarationMeta(name: Term, …)` facts for a declaration with a meta block,
  an operation body's query pattern (`wi_5mmgp_query_refutation_test`).
- **An unresolved name not refused**: sql-store's four `Quoted("sql", "…")` heads (`Quoted` is
  declared nowhere), anthill-todo test projects naming retired stores in `ExtentBinding(store:
  Term)`, a few test fixtures.
- Not probed: an alias not read through, the connective in a computed slot, a dotted name in a
  replacement. The standard library hits nothing; scaland's loader has the name exemption
  (`isQuotedField`) and no call wrap.

## 4. What the user asked of it (2026-11-29)

- `@[simp]` rules work and are easy to read; their heads bind without a quote (`add(?x, zero)
  <=> ?x`).
- A quote is built from parts, as Scala's `'{ add($x, $y) }`.
- A quote held in a name passes into a `Term` position (`val x = quoted(…); TermWrapper(x)`),
  and an explicit quote is never quoted twice.
- `let x = 5; TermWrapper(x)` is `5`.
- Code keeps a reference to its source: code without one is hard to debug (§6, Q8).
- Code is not tied to `TermId`: a quote, a head and a binding are read on whatever carrier they
  ride (`TermView`), so the source position survives storage (§2).
- One rule: a split where names are quoted implicitly and calls explicitly was offered and found
  confusing.
- A `Symbol` accepts only a `Symbol`, as no `String` becomes a `Symbol` implicitly. That is a
  question about WI-930's bare-name reading of a `Symbol` slot too (§6, Q7), which the loader's
  declaration records rely on (§6.3 counts 756 refusals in the standard library before it).

## 5. Candidates, none chosen

- **A — a pattern quotes.** A goal's argument and a query read a `Term` field as a head does; a
  computed slot and an operation body compute, as today. XFD17's rows answer. Implicit quoting
  stays, and more stored terms take the shape §2 cannot run or rewrite.
- **B — explicit only.** A `Term` field reads as any field: a const is its value, an entity name
  its instance, an unresolved name is refused, a call is computed in a body and refused unquoted
  in a head. Code exists only where `quoted(term: …)` is written (`↑e` once WI-189 exists). A
  `@[simp]` head is unchanged — it was never quoted. Costs, §3: anthill-todo's mapping
  (`functor: Type` with `WorkItem[]`, the spelling its `ExtentBinding(covers: …)` already uses),
  `DeclarationMeta.name`, sql-store's `Quoted`, scaland's exemption, about ten test files;
  ED298's head wrap and the KDMQS const rule retire. A name written as data is
  `quoted(term: WorkItem)`, which a head, a rule body and a goal already keep (§2). Beyond
  `quoted(…)`, B needs:
  - a load error for an unquoted call in a head, saying to quote it;
  - the name exemptions removed (`in_quoted_term`, `entity_field_is_quoted`, scaland's
    `isQuotedField`);
  - an operation body that keeps a written quote as written, and the defects below, which are
    the quote's own.
- **C — every `Term` position quotes.** Fields and parameters, every place; a variable is a hole
  and nothing written there is computed. The equation-head exemption goes. NOT MEASURED: a
  computed `Term` handed straight to such a position becomes the code of the call —
  `term_to_string(make_fn(…))` reads `make_fn(…)` — so every such use binds a variable first,
  the reason ED298 made a body compute.

Under any of them §2's defects are the quote's own: a quote runs as a goal, a `@[simp]` subject
matches one at run time, an operation body does not compute inside one and types it `Term`, a
hole can take code (or the typed quote `Term[T]`, deferred in 068 §1.3), and levels stay
distinct.

## 6. To decide

Q1 is the main question. Q2 and Q3 are details of it. Q4–Q6 are about the quote itself, whatever
Q1 picks. Q7 is the same question asked of a `Symbol` field. Q8 asks where code points back to. Q9 asks whether the run-time mark is needed at all. Q10 is the head store, apart from quotes. The examples use
`entity TermWrapper(x: Term)`, with `Int64.add` written as `add`. "Record" names a row of
`record-2026-11-29.txt`.

**Q1 — which candidate of §5: A, B or C.** This asks what term `TermWrapper(x: add(1, 2))` builds,
in each place it can be written:

| written in | today | A | B | C |
|---|---|---|---|---|
| a fact or rule head | `quoted(term: add(1, 2))` | `quoted(term: add(1, 2))` | refused: `quoted(term: add(1, 2))` must be written | `quoted(term: add(1, 2))` |
| a goal in a rule body | `3` | `quoted(term: add(1, 2))` | `3` | `quoted(term: add(1, 2))` |
| a query | `add(1, 2)`, as written | `quoted(term: add(1, 2))` | `3`, as a body goal | `quoted(term: add(1, 2))` |
| an operation body, or `?w <=> TermWrapper(x: …)` | `3` | `3` | `3` | `quoted(term: add(1, 2))` |

Today the three patterns build three different terms, so none of them meets another (XFD17).
- Under A, every pattern quotes implicitly, and only a computation computes.
- Under B, nothing quotes implicitly: code is wherever `quoted(…)` is written, and nowhere else.
- Under C, a `Term` field always quotes. A computed value goes in only through a variable:
  `let v = add(1, 2); TermWrapper(x: v)` gives `3`.
- Put another way: B marks code with the `quoted(…)` wrapper, and C marks it with the declared
  type, as a macro's `NodeOccurrence` parameter does (§2).

**Q2 — is a name written in a `Term` field the name itself, or what it names?** Given
`const K: Int64 = 5`, is `TermWrapper(x: K)` the name `K` or the number `5`? Given
`entity WorkItem(id: String, title: String)`, is `TermWrapper(x: WorkItem)` the name `WorkItem`,
or an instance of `WorkItem` (and so refused, since its fields are missing)?
- Today, `K` stays `K` in a head and in a rule body, but is `5` in an operation body (record
  `l.head_const`, `l.body_const`, `l.r_op_const`).
- Today, `WorkItem` stays the name everywhere.
- A variable is its value everywhere already: `let x = 5; TermWrapper(x)` is `5`, as you asked.
  So a const is the open case.
- Under B, both names become values. anthill-todo's `FlatRecord(functor: WorkItem, …)` and the
  loader's `DeclarationMeta(name: …)` then need another way to write a name: a `Type` field
  holding `WorkItem[]`, or a `Symbol` (Q7).

**Q3 — does an operation's parameter declared `Term` follow the same rule as a field declared
`Term`?** Given `operation known(g: Term) -> Bool`, `fact known(id(true))` stores the plain
`id(true)` today, not a quote, and the goal `known(id(true))` finds nothing (record `w.k`,
`w.k2`). Only an entity's field is read specially. There are two answers:
- yes: one rule covers fields and parameters;
- no: only a field is a `Term` position.

**Q4 — what can a hole of a quote take?** A quote is built from parts through its variables. In
`quoted(term: add(?x, 1))` the variable `?x` is a hole, and with `?x = 5` the quote is
`quoted(term: add(5, 1))` (record `h.body_quote`). The hole is typed as the parameter it stands at,
`Int64`, so it takes a VALUE only. Passing the code `quoted(term: mul(2, 3))` as `?x`, to build
`add(mul(2, 3), 1)`, is refused with "expected Int64, got quoted" (record `hr`). Scala's
`'{ add($x, 1) }` takes code: `x: Expr[Int]`. There are three answers:
- (a) a value only, as today. At run time, code is built from parts only through `make_fn`; at
  compile time, a macro's `make_apply` already takes code (§2);
- (b) a value or code: a quote given to a hole is put in it as code. This leaves open how to put in
  a quote as data;
- (c) typed quotes: a hole at an `Int64` position takes a `Term[Int64]`, as Scala's `Expr[Int]`.
  This is the typed quote 068 §1.3 deferred.

**Q5 — is a quote of a quote a different term from the quote?** `quoted(term: quoted(term:
add(1, 2)))` is the code of a piece of code. Today, two levels written in a fact head's `Term`
field are stored as THREE, and two in a body as two. `term_to_string` prints `add(1, 2)` for one,
two and three levels alike (record `e.stored`, `e.printed`). There are two answers:
- distinct: each `quoted` is one level, as Lisp's `''x` differs from `'x`, and the printer shows
  them;
- collapsing: a quote of a quote is the quote.

Your rule, that an explicit quote is never quoted twice, removes the head's extra level under
either answer.

**Q6 — is a short syntax for a quote added now?** Today a quote is written
`quoted(term: add(1, 2))`. WI-189 / WI-190, which are open, propose `↑add(1, 2)` for a quote and
`↓x` for a splice, as Scala's `'{…}` and `$x`. Under B every quote is written by hand, so its
length matters more. There are two answers:
- with this change;
- later: `quoted(term: …)` alone for now.

**Q7 — what does a `Symbol` field accept?** Given `entity Holder(s: Symbol)`, today a bare name in
the field is read as that name's `Symbol` (WI-930, kernel-language §6.3), so `Holder(s: red)` and
`Holder(s: Color)` load. A constructor with fields is read as an instance and refused (record
`sym2`):
- `Holder(s: rgb)`: "expected Symbol, got Color";
- `Holder(s: WorkItem)`: "expected Symbol, got WorkItem".

You said a `Symbol` accepts only a `Symbol`. There are two answers:
- (a) keep the bare-name reading, and make it work for every name, `rgb` and `WorkItem` too;
- (b) only a `Symbol` value, made explicitly. Today the only way to make one is
  `reflect.lookup_symbol(name: String)`, so the source needs a way to write a name's `Symbol`. The
  loader's own declaration records also read names this way: before WI-930 the standard library
  had 756 refusals here.

**Q8 — does a quote keep a reference to its source?** An occurrence is a carrier of a term (§2),
so a quote can hold its code ON an occurrence. `quoted` stays the mark that the code is not run,
and the occurrence supplies the span:
- a written quote would keep the place it was written;
- a built one (by `make_fn`, or a proof's goal) would point at the call that built it, as
  `Synthesized { from }` does.

The cost is not measured. It is the `TermId` ties listed in §2: a fact head's arguments, the
loader's head quoting, `execute`'s lowering and `fact_dedup`. The clause store itself already takes
any carrier.


**Q9 — is a value run again when it is read?** Today every call's result is held in `quoted(…)` so
that it is not; the one bare call a value can hold, a head's (§1), runs when read (§2, record `r`). Most
languages never run a value again; Scala runs an `Expr` only where it is spliced. There are two
answers:
- (a) as today: a value is run again, so code held at run time needs the mark;
- (b) a value is never run again; only code written in the source runs. Code held at run time is
  then a plain term typed `Term`: `make_fn` returns `add(1, 2)`, a fact stores it and a proof holds
  it, with no wrapper. It runs only where it is run explicitly, by `execute` or a splice. A quote
  is then SYNTAX only, the way to write a call in the source that must not run (Q1, Q6), and the
  occurrence it is written on keeps its position (Q8).

The cost of (b) is not measured, and cannot be without a change: no call returns bare code today.
The rule-body evaluator would have to tell a variable's binding from the code written around it,
and today it does not (record `r`).

**Q10 — what does a head do with a call in an ordinary field?** `fact IntWrapper(x: id(7))` stores
`id(7)` in an `Int64` field, and a body goal written the same way computes `7` and misses it (§1).
There are three answers:
- evaluate a ground call at load, so the fact holds `7`;
- refuse it at load, with a sentence that says to write the value;
- store it as written, as today, which leaves the split.

## 7. If B is built (worked out 2026-11-29, on the user's "assume we want to build B"; not decided)

**What B settles.**
- Q1 is B.
- Q2: a const is its value and an entity name is an instance. A name as data is
  `quoted(term: WorkItem)`, which a head, a rule body and a goal already keep (§2, record `n`).
- Q3: no position is special, so a parameter declared `Term` is an ordinary parameter.
- Q5: there are exactly the levels written, each distinct. `term_to_string` is fixed to show them.

**What stays open under B, with a suggested answer.**
- B-1 (new): what is `not(true)` written as an ARGUMENT in a head, as in
  `fact held(w: Witness(goal: not(true)))`? This is not a head that defines `not`. It asks whether
  `not` there is the goal connective, a term that is data (as `p(n: 1)` is in `fact holds(p(n: 1))`),
  or the operation `Bool.not`, a call.
  - Data: the fact stores `not(true)` exactly as written. No `quoted(…)` is added, so this is not
    an implicit quote. The body goal `held(w: Witness(goal: not(true)))` builds the same term,
    since a predicate's argument keeps a connective as data (ZMT3F, kernel-language §6.6), and
    the two match.
  - Code: the fact is refused unquoted, as `id(true)` is. Both the fact and the goal are written
    `quoted(term: not(true))`.
  - Today the head wrap stores `quoted(term: not(true))`, and the goal's `not(true)` misses it.
  - The suggestion is data. In a computed slot `not` is `Bool.not` under every answer:
    `?r <=> Witness(goal: not(true))` is `Witness(goal: false)`.
- Q10 (an unquoted call in an ORDINARY field of a head): refuse it, as B refuses one in a `Term`
  field. A head is not evaluated, so the sentence says to write the value, or to quote the code.
- Q4: holes keep taking a value at run time. Code is built from parts by a macro (`make_apply`).
- Q6: later. About 20 hand-written quotes follow from B (§3).
- Q7, Q8 (with the `TermId` ties of §2) and Q9 (a): not part of B, and none of them blocks it.

**The instance reading (the user, 2026-11-29; SET ASIDE by the user the same day, in favour of §8: "maybe fact is not a good representation for database record").** A fact is an instance of an
entity, so its fields are values, computed as a construction's are. Then
`fact IntWrapper(x: id(7))` stores `IntWrapper(x: 7)`, and `Witness(goal: not(true))` stores
`Witness(goal: false)`. Code is held only by `quoted(…)`, so B-1 and Q10 have no question left. A
RULE head is the instance the rule produces once its body holds (record `rh`):
- With no variable it reads as a fact does. `held(w: Witness(goal: not(true))) :- do_something`
  produces `Witness(goal: false)`. Today it stores `Witness(goal: quoted(term: not(true)))`.
- With a variable in a call, the call cannot be computed at load. Today
  `rule iw(w: IntWrapper(x: id(?n))) :- p(n: ?n)` stores `IntWrapper(x: id(7))`, and the goal
  `iw(w: IntWrapper(x: 7))` finds nothing: the same split again. There are two answers:
  - refuse it at load, with a sentence that says to compute the value in the body:
    `iw(w: IntWrapper(x: ?v)) :- p(n: ?n), ?v <=> id(?n)`;
  - have the loader write that body equation itself. The head then always holds values, and
    `iw(w: IntWrapper(x: 7))` answers by checking `7 <=> id(7)` once the body has bound `?n`.
    The resolver already delays a goal until its variables are bound.
- An equation's head (`add(?x, zero) <=> ?x`) stays a pattern, since its subject is what the rule
  defines.
- Nested patterns are not lost (the user: "we need complex nested patterns"). Only an OPERATION
  call is a value. Everything else in a head stays a pattern, nested freely:

  | written in a head | read as |
  |---|---|
  | a variable, a literal | a pattern leaf |
  | a construction: an entity, a predicate, a tuple, a list, the connectives `not` / `and` / `or` | a pattern, nested freely: `Witness(goal: not(?x))`, `cons(head: ?h, tail: cons(…))` |
  | `quoted(term: …)` | a pattern over CODE: everything inside is matched as written, calls included: `quoted(term: add(?x, zero))` (§2) |
  | an operation call outside a quote | a value: computed at load when ground, and over a variable as above |
  | an equation's subject | a pattern, calls included, since it is the shape the rewrite matches |

  So a pattern over code is written inside a quote, and a pattern over data is written as it is.
  `not` in a head is the connective, which answers B-1 as data.
- The goal side keeps one rule with it: a goal computes its arguments as the head does, so ZMT3F's
  `holds(not(true))` becomes `holds(false)` on both sides.

**The work, in order.**
1. Spec. Write the 068 §1.3 amendment as a compact description, retiring ED298's head wrap and
   the KDMQS const rule. Rewrite the kernel-language passages that read a `Term` field
   specially: the B8ESG exemption (naming, "anything inside a field declared `Term`"), the
   `Term` lines of §4.2, §6.3 ("holds a QUOTED term"), §6.6 (ZMT3F: "a field declared `Term`
   (a quote) keeps the reified goal") and the paragraph on a call held as data.
2. Make the quote a real term:
   - the typer accepts `quoted(…)` as a `Term` (`let x: Term = …`, `const X: Term = …`);
   - an operation body keeps a written quote as written: `quoted(term: K)` stays `K`, and
     `quoted(term: WorkItem)` loads.
3. Change the loader (rustland):
   - drop the `Term`-field readings: `in_quoted_term` on the rule-body walk,
     `entity_field_is_quoted`, the query walk's `ConstFold::Off` (`query_child_fold`), the head
     wrap (`quoted_code_term` at the head) and the B8ESG exemption;
   - refuse an unquoted call in a head with the sentence of Q10, and judge an unresolved name as
     any field's.
   - Scaland: `isQuotedField` (`Loader.scala`, `KnowledgeBase.scala`).
4. Migrate what relies on today's reading:
   - anthill-todo's mapping, nine facts, becomes `functor: quoted(term: WorkItem)`, or a `Type`
     field holding `WorkItem[]`;
   - the loader-built `DeclarationMeta.name` rows take the same form;
   - sql-store declares `entity Quoted(lang: String, text: String)`;
   - anthill-todo test projects that name retired stores in `ExtentBinding(store: …)`;
   - the test files of §3, plus `wi_zmt3f`'s `?r <=> Witness(goal: not(true))`, which becomes
     `Witness(goal: false)`;
   - the ED298, KDMQS and B8ESG rows that pin the old reading are rewritten, each saying why.
5. A stored quote run as a rule-body goal (`held(…, goal: ?g), ?g`), silent today: splice and run
   it as `execute` does, or refuse it loudly. It is not needed for XFD17. The project's rule
   against silent skips puts it in B.

**XFD17's acceptance under B.**
- `fact held(w: Witness(goal: id(true)))` is refused at load with step 3's sentence.
- Written `quoted(term: id(true))` in the fact and in the goal, the two match. They already do
  today (records `u.item_q`, `v.e3q`, `e.body_explicit`).
- The `not(true)` rows answer as B-1 decides.
- Row 4's stored form is the written quote. The controls are unchanged.
- Backing out step 3 restores the head wrap and removes the refusal.

## 8. Candidate D: a head is data, a quote is for calls (the user, 2026-11-29; under discussion)

"I think quoted can be for calls and rule head can be data. Maybe fact is not a good
representation for database record." Read so:
1. **A head is data.** Everything written in it is stored as written, an operation's application
   included, as a symbolic term: never computed and never wrapped. Nested patterns and properties
   of abstract operations are written as they are, as `set.anthill`'s
   `rule contains(insert(?, ?y), ?x: T) :- PartialEq.eq(?x, ?y)` is today. An equation's subject is
   data as any head is. This is 068 §5 without ED298's wrap.
2. **A quote is for calls.** Where a call would run (a rule-body goal's argument, a computed slot,
   a query, an operation body), `quoted(…)` holds it as data.
3. **A fact is not a database record.** A record's fields are values; a fact's fields are data.
   `fact IntWrapper(x: id(7))` holds `id(7)` by design. A record with computed fields gets a
   representation of its own, not designed here.

**What D settles.**
- B-1 is data, by point 1.
- Q10 stores as written, by design.
- A `Term` field is not special: in a head everything is data, and in a body everything computes.
- A name in a `Term` field is NOT settled by D: elsewhere in data, a bare entity name is its
  construction. See §11, point 1.
- A name that resolves to nothing is judged as anywhere else (B8ESG without its `Term`
  exemption), so sql-store declares `Quoted`.

**D-1: what does `quoted(term: id(true))` build in a body? The user picked the WRAPPER
(2026-11-29).** `quoted` stays an ordinary entity. Its one special property is that its content is
never computed. The alternative was the quote as syntax, building the head's own term `id(true)`.
That is 068 §1.3 as first written, and it needs Q9 (b), the problem ED298 brought in the wrapper
to avoid.

**D-2: where does a quote do anything?** The user: "quoted needed when otherwise run", so "quoted
has sense inside operation argument only". Read so:
- **Patterns are data.** That covers a head, a goal's arguments (a predicate's or an operation's
  goal) and a query. Nothing is computed there; everything is stored or matched as written.
- **Expressions compute.** That covers an operation's arguments, and so a computed slot (the
  operands of `<=>`, `=`, `===` and the other comparisons, and an equation's replacement, which are
  the comparison's arguments) and an operation body.
- **A quote stops computation, so it does work only inside an expression.** Written in a pattern
  it stops nothing, but it is not refused there: it is the wrapper entity itself, the same term an
  expression's quote builds. That is how a pattern matches a code value made at run time:
  `held(w: Witness(goal: quoted(term: ?c)))` matches what `make_fn`, or
  `?w <=> Witness(goal: quoted(term: id(true)))`, produced.

| written in | `id(true)` | `quoted(term: id(true))` |
|---|---|---|
| a head, a goal's argument, a query (a pattern) | data: the symbolic term `id(true)` | data: the wrapper |
| an operation's argument, a computed slot, an operation body (an expression) | computed: `true` | the wrapper; its content is not computed |

**The reversal is this document's reading, not the user's statement** (the user, 2026-11-29: "can't
understand what's contradicting it?"). Reading "inside an operation argument only" as "a goal's
argument is a pattern" is what reverses 068 §1. The two readings differ in one place, a call
inside a goal's argument. Over `fact held(w: Witness(goal: id(true)))`, a head being data, the goal
`held(w: Witness(goal: id(true)))` is read as follows:
- **068 §1 kept:** `id(true)` is computed, and the goal looks for `Witness(goal: true)`. It does not
  find the fact.
- **The goal's argument as a pattern (D-2 below):** the goal looks for `Witness(goal: id(true))`
  and finds it.

**D-2 against D-3 is not lazy against eager** (the user asked, 2026-11-29). Lazy evaluation changes
WHEN a goal's argument is computed, not WHAT it matches. A lazy match forces the argument when the
head needs a value, so it finds what an eager one finds. D-2 changes what matches, because the
argument is matched as a term:

| the goal | finds `fact q(2)`? | finds `fact q(add(1, 1))`? |
|---|---|---|
| `q(add(1, 1))` under D-3 (eager, 068 §1; a call over an unbound variable waits, 068 §2) | yes | no |
| `q(add(1, 1))` under D-2 (a term, as in Prolog) | no | yes |

**Today a goal's argument is D-3** (record `now`; 068 §1 as built by WI-20260926-K4JGC):
- in a rule body and in a query, `q(n: Int64.add(1, 1))` finds `fact q(n: 2)`, and
  `b(x: Box(v: id(2)))` finds `fact b(x: Box(v: 2))`;
- `qs(n: Int64.add(1, 1))` does not find `fact qs(n: Int64.add(1, 1))`, which stores the call;
- `q(n: Int64.add(?x, 1)), ?x <=> 1` waits for `?x` and answers.

There are three exceptions. A connective in a predicate's argument stays data (ZMT3F). A query
keeps a call in a `Term` field as written (`query_child_fold`), where a rule body computes it. A
written `quoted(…)` is not computed inside. D-3 keeps all of this, apart from that query exception.
It adds the load error for a head that holds a call of an operation with a body, and drops ED298's
head wrap.

A lazy evaluator would answer as D-3 does in the first column. In both D-2 and D-3, a term that a
goal bound is computed when an expression later uses it (record `r2`). So the question is VALUE
against TERM for a goal's argument.

**D-3: 068 §1 kept.** A quote is then needed wherever a call is written in a body, a goal's argument
included, as 068 §1 computes it there. Since the quote is a wrapper, the code held by a fact and
by a goal is one term only when both write it: `fact held(w: Witness(goal: quoted(term:
id(true))))` and `held(w: Witness(goal: quoted(term: id(true))))`. A bare call in a head is a
symbolic term, and a goal meets it only where the call cannot be computed. For an abstract
operation (068 §2's UNREDUCED), properties read as written: `contains(insert(?s, 3), 3)` meets
`contains(insert(?, ?y), ?x)`. For an operation with a body or a host implementation, no goal
written the same way meets the head. To make that loud, such a head is refused at load, with a
sentence that says to quote the code or to write the value. That is Curry's rule for defined
functions in a pattern (§9).

**Consequences of D-2.**
- **This REVERSES a decided point of 068 §1**: "an operation call in a rule body is a computation
  at any depth, goal arguments included" (the second review round, WI-20260926-ACG10). A goal
  that passes a value writes it in an expression first: `?y <=> add(?x, 1), p(?y)`, not
  `p(add(?x, 1))`. How much code relies on goal-argument evaluation is NOT MEASURED. The probe of
  §3 can count it.
- **XFD17 answers with no quote.** A goal or a query written as the fact is written builds the
  same data. Row 4 stores `Witness(goal: id(true))` as written. The ED298 head wrap retires.
- **Code is written in two forms, by where it is written.** A call written in a pattern is a
  symbolic term (`id(true)`). Code built in an expression is a wrapper (`quoted(term: id(true))`).
  They are different terms, so a fact meant to meet run-time code writes the wrapper.
- **Q9 can stay as today.** Data a pattern bound is computed when an expression uses it, as
  Prolog's `is` computes a term held in a variable: `IntWrapper(x: ?v), ?y <=> ?v + 1` gives `8`
  over `fact IntWrapper(x: id(7))` (record `r2`). Only the wrapper stops that.
- **A property of an abstract operation reads as written** on both sides:
  `contains(insert(?s, 3), 3)` as a goal is the symbolic term the head
  `contains(insert(?, ?y), ?x)` matches.

## 9. How other languages do it (from what is known of them; not checked here)

- **Prolog: no such problem.** No term is evaluated unless it is put in an evaluating position,
  and there are two: `is/2` (arithmetic) and a goal (`call/1`). `p(1+2)` in a fact and in a goal
  is one term. Prolog also runs a value again: `Y = 1+2, X is Y` gives `X = 3`, as record `r`
  does. That costs nothing there, because the evaluating positions are few and are written.
- **λProlog: no such problem.** Function symbols are uninterpreted constructors. The one
  computation inside terms is β-reduction, which is part of equality (higher-order pattern
  unification). Object-level code is data by construction (higher-order abstract syntax), so no
  quote is needed. A goal is a term of type `o`, and it runs when it is placed in goal position.
- **The problem is the price of functional notation.** It comes from 068 §1, where an operation
  call in a rule body computes at any depth, against 068 §5, where heads are patterns. The
  languages that put functions into logic programming meet it, and decide it differently:
  - Curry allows only constructors and variables in a left-hand side, and refuses a defined
    function there. "Functional patterns" are an extension.
  - Mercury tells a function from a constructor by its declaration, and moves a function call in
    a head into the body, in the clause's superhomogeneous form.

## 10. What D-3 keeps of Prolog, and what it changes (2026-11-29)

**Nothing Prolog can write is lost.** Prolog's terms are all constructors; its `+` is one, and a
function runs only under `is`. Under D-3 a construction, a predicate and a connective stay data
in a goal's argument. So unification, partial structures with variables, backtracking, indexing,
negation as failure and goals held as data behave as in Prolog. What changes concerns an
OPERATION's call, which Prolog does not have. In a goal's argument such a call is Prolog's `is`
placed before the goal: `q(add(?x, 1))` is `?y <=> add(?x, 1), q(?y)`, as Mercury and Curry flatten
it. `quoted(…)` is how an operation's call is passed as a term, as Prolog passes every term.

**What differs from Prolog.**
1. **Running backwards.** A Prolog relation runs in any mode. An operation's call is a function,
   and with an unbound input it waits.
   - An operation written by `match` is solved by narrowing (068 §4):
     `append(?a, [3]) = [1, 3]` gives `?a = [1]`.
   - A host operation is left as a residual, which is reported. `q(n: Int64.add(?x, 1))` over
     `fact q(n: 2)` answers conditionally, with the residual `unify(2, add(?_, 1))` (record
     `back`). Prolog does not solve `q(X+1)` against `q(2)` either; that needs CLP(FD).
2. **Code passed as an argument.** Prolog passes any code as a plain term:
   `assert((h(X) :- g(X+1)))`, `findall(X, G, L)`. Code made of predicates and connectives is plain
   data here too. Code with an operation's call is quoted, or it is computed.
3. **"A goal written as a fact is written finds it."** D-3 keeps this for every head that loads,
   by refusing a head that holds a call of an operation with a body. One case differs. A rule
   about an operation at abstract types (`contains(insert(?, ?y), ?x)`) applies only where the
   goal's call cannot be computed. At a concrete type the goal computes `insert(…)`, and the
   implementation answers instead.
4. **`=` and `<=>` are not term unification.** `?x <=> add(1, 2)` binds `3`, where Prolog's
   `X = 1+2` binds the term. This is 068 already, and the same under D-2 and D-3.

## 11. Decided, and what is left to confirm (2026-11-29)

**Decided with the user:** candidate D with D-3.
- A head is data. It is stored and matched as written; nothing in it is computed or wrapped
  (§8.1). A connective in it is data (B-1).
- A goal's argument is a value, computed before the goal is matched, as 068 §1 has it and as it is
  today (§8, record `now`). A construction, a predicate's application and a connective in it stay
  data.
- `quoted(…)` is a wrapper (D-1): an ordinary entity whose content is never computed. It holds a
  call as data where the call would otherwise run.

**Left to confirm, with a suggested answer each.**
1. **Names in a `Term` field. DECIDED with the user (2026-11-29): no special reading.** A const is its value, and a bare
   entity name is its construction (refused when fields are missing, as anywhere else). A name
   held as data is written `quoted(term: WorkItem)`, which a head, a rule body and a goal already
   keep (record `n`). This is the user's "one rule". It costs a migration: anthill-todo's nine
   mapping facts, the loader-built `DeclarationMeta` rows, about five const test files, and
   sql-store declaring `Quoted`.
2. **DECIDED with the user (2026-11-29): no load error for a head that holds a computable call. Such a head is a law** (the record of the question follows). A computable call is a call of an
   operation with a body, a host implementation, a builtin or a defining `@[simp]` equation. A goal
   computes such a call, so no goal written the same way meets the head (records `now`, `rh`).
   Today the head loads and answers nothing.
   - Refused: `fact qs(n: Int64.add(1, 1))` ("write `2`, or `quoted(term: Int64.add(1, 1))`"), and
     `fact held(w: Witness(goal: id(true)))`.
   - Loads: `rule contains(insert(?, ?y), ?x)` (an abstract `insert`), a connective
     (`not(true)`), an equation's head, and any construction.
   - The open part is a call over a VARIABLE. Today no goal meets such a head, whether the goal's
     call is ground, over an unbound variable, or bound later: `rule pos(id(?x))` answers none of
     `pos(id(3))`, `pos(id(?y))` or `pos(id(?y)), ?y <=> 3` (record `sv`). Only a reader other than
     a goal reads it: a prover, reflection, abstract interpretation.
   - **The user's aim (2026-11-29):** "we want that operations which [are] implemented or overloaded
     have a proof to comply with rules", and the abstract interpreter, not fully built yet,
     "will create such heads". A head holding a call of an operation is a LAW about that
     operation. An implementation or an override is to be proven to comply with it, and refusing
     the head refuses the law. Rules the loader generates are not judged in any case, by
     provenance, as B8ESG exempts parser-made nodes. Today's derived views are equations, with the
     recursive call in the replacement, or flattened goals (`g(x) <=> ?t`, design
     `abstract-interpreter-and-rules.md` §2, §3.3).
   - **Why refuse at all?** (the user, 2026-11-29.) The only reason was to make XFD17's empty
     answer loud. Under the law reading, a GROUND law means something too: a checked example, such
     as `rule positive(abs(-3))`, a test of `abs` that the compliance check settles by computing. So
     a refusal refuses a law, ground or not. **Decided: nothing is refused, and there is no lint.** A head holding
     an operation's call is a law about it, and a goal, which computes the call, does not meet it
     (record `sv`). Code held as data is written `quoted(…)` in the fact and in the goal. XFD17's
     `id(true)` rows then answer nothing by the rule, not by accident, and the spec states the rule.
   - **A law such as distributivity can be written** (the user: "a*(b+c) = a*b + a*c should be
     possible to formulate"). It is an equation, whose head is exempt either way. The standard
     library states it over abstract operations, as `Ring`'s
     `distrib: mul(?a, add(?b, ?c)) <=> add(mul(?a, ?b), mul(?a, ?c))` (`algebra.anthill`). A user's
     law over operations WITH bodies, `rule distrib: times(?a, plus(?b, ?c)) <=> plus(times(?a, ?b),
     times(?a, ?c))`, loads today (record `law`). Untagged, it is a law read by the proof layers;
     `@[simp]` makes it rewrite. It is written with `<=>`: `=` at a bodyless head is refused as the
     equality test.
   - **A law is stated once for a family of types** (the user: "not only over a concrete type …
     for some family of types, like Ring"). It is written in the SPEC, over the spec's abstract
     operations at its type `T`, and every provider takes it at its own type. A user spec does this
     today (record `fam`). It holds `distrib: mul(?a, add(?b, ?c)) <=> add(mul(?a, ?b), mul(?a, ?c))`
     and the non-equation law `rule square_of(mul(?a, ?a), ?a)`, and loads beside
     `namespace Num provides MyRing[T = Num, mul = numMul, add = numAdd]`. Both laws load under the
     revised point 2: the first is an equation, and the second holds abstract calls over variables.
     Proving each provider against the law at its type is the separate feature named above.
3. **A variable written AS a goal, whose value is a quote.** This is not a quote in a goal's
   argument, where the value is a term and nothing changes. It is the second `?g` of
   `rule run(?g) :- stored(?g), ?g`, which stands alone as a goal: "prove what `?g` holds", Prolog's
   `call(G)` (record `gv`).
   - A bare stored goal runs today, and keeps running when heads are data. `p(n: 1)`,
     `not(p(n: 2))` and `id(true)` each answer.
   - A WRAPPER does not run: `quoted(term: id(true))` and `quoted(term: not(p(n: 2)))` answer nothing,
     silently. Under the decision a wrapper appears only where it is written or built (`make_fn`),
     never from a head's call.
   - **DECIDED with the user (2026-11-29): the goal its value holds is proved, as `execute` proves
     one.** `execute` unwraps a quote ONCE and proves the goal it holds; it does not compute code
     nested inside it (the user: "execute does not run code inside quoted"). Measured (record
     `xq`): `quoted(term: p(n: 1))` and `quoted(term: id(true))` answer, and `quoted(term: p(n: 2))`,
     `quoted(term: id(false))` and `quoted(term: not(p(n: 1)))` do not. A quote inside that goal
     stays data (`lower_leaf`, `kb/execute.rs`). The rejected answer was a loud refusal.

**XFD17's acceptance under it.**
- `rule e1 :- held(w: Witness(goal: not(true)))`, and the query written the same way, answer over
  `fact held(w: Witness(goal: not(true)))`: the connective is data on both sides.
- `fact held(w: Witness(goal: id(true)))` loads as a law about `id(true)`, and the goal, which
  computes `id(true)`, answers nothing by the rule (point 2). Written `quoted(term: id(true))` in
  the fact and in the goal, it answers. It already does today, as records `u.item_q`, `v.e3q` and
  `e.body_explicit` show.
- Row 4 stores what is written.
- The controls (`Witness(goal: r)` and `Witness(goal: true)`) are unchanged.
- The back-out is row 4. Restore the head wrap, and `fact held(w: Witness(goal: id(true)))` stores
  `Witness(goal: quoted(term: id(true)))` again. The explicit-quote rows answer either way.

Not part of this change: Q4 (a hole takes a value), Q5 (levels as written; the printer is fixed
with it), Q6 (`↑`, later), Q7 (`Symbol`), Q8 (a source position on a quote, with the `TermId` ties
of §2) and Q9, which stays as today.

## 12. Tickets (filed with the user, 2026-11-29)

- **WI-20261128-XFD17** (tag `proposal-068`), re-scoped as the implementation:
  - a head is data;
  - a field or a parameter declared `Term` reads as any other;
  - a query reads as a rule body does;
  - a variable written as a goal proves the goal its quote holds.
  It covers the loader, scaland, the migrations and the kernel-language passages. Revised the
  same day (§13): it does not quote inner calls, and the variable goal moved to the engine
  ticket.
- **WI-20261129-V7KRE** (new, tag `proposal-068`): nothing inside a quote is computed in an
  operation body, a quote is a `Term` to the typer (`let` / `const`), and `term_to_string` reads one
  level (records `n`, `c2`, `c3`, `e`).
- **Notes on existing tickets:**
  - WI-20261126-VKDX4 is folded into XFD17 and depends on it.
  - WI-20260926-QCJ0B: its symbolic route needs no quote.
  - WI-190: matching through `quoted(term: …)` with holes already works, and only WI-189's `↑`
    spelling is left.
- **Unaffected:** F5T9W, TC54R, 0NFCC, Q5X28, MP9C8, JTA3E, KCNA0, 16DPK, 8JYER, GSA4F, and 9C0TW,
  which stays a bug under the new rule.
- **Not filed:**
  - proving an implementation or an override against a law, which needs a design first;
  - why `@[simp]` does not fire on a quote at run time (§2);
- **Decided, with no ticket of its own:** the code's identifiers for the BLOCKED state are renamed in
  the FIRST, mechanical commit of XFD17's work: `Wait::Suspended`, `EvalError::Suspended`,
  `suspended_on_blockers`, `suspend_and_push`, `Outcome::Suspend` and the `::Suspend` outcomes. That
  is about 100 lines in about 8 files. The effect `Suspend` and 076's terms keep their names.

## 13. A term is never called implicitly (decided with the user, 2026-11-29, later the same day)

This reverses two answers above: the inner quotes, and point 3's bare variable goal.
- **A quote holds what is written.** No inner quotes. Asked "inner calls quoted, or as written",
  the user first took the inner quotes, then: "without inner calls - it's simple"; "if we have
  quote, that all inside it passed as value".
- **A term is never called implicitly**, wherever it came from (the user: "we should not care, are
  we in quote or not"; "We should not implicitly call term (it should be operation for it)").
  - Only an operation runs one: `eval[T](t)` (new) for a value, and `call(t)` (new) or `execute`
    for a goal. `eval(quote(computation))` is the one re-evaluation, and an explicit one.
  - A variable of type `Term` written alone as a goal is refused at load: write `call(?g)`. A
    variable of another type is unchanged (the user: "call(?g) should be explicit if type of ?g is
    Term").
- **Today it is otherwise (record `pc`, measured on your example):** over
  `fact code(quoted(term: Int64.add(Int64.mul(2, 3), 1)))`, the piece `?a = mul(2, 3)` taken out by
  `code(quoted(term: Int64.add(?a, ?b)))` gives `term_to_string(?a) = "6"` and
  `Int64.add(?a, 0) = 6`. There is no `eval` and no `call`.
- **And since XFD17, until 37RSR (measured on the XFD17 tree):** with the head wrap gone, a call a
  head stores in a field declared `Term` computes when an expression reads it, as record `r2`'s
  does. Over `fact Tag(n: 1, code: Int64.add(1, 2))`, `term_to_string(?c)` gives `"3"`, where
  record `e` gave `"add(1, 2)"` through the wrap. The quoted fact, `Tag(n: 2, code: quoted(term:
  Int64.add(1, 2)))`, gives `"add(1, 2)"`. Recorded on 37RSR's acceptance.
- **Consequences.**
  - A call stored in a fact is a value too: over `fact IntWrapper(x: id(7))`,
    `?y <=> Int64.add(?v, 1)` no longer gives `8` (record `r2`), and `eval[Int64](?v)` gives `7`.
  - `make_fn` builds the plain shape. ED298's bug (a built term answered nothing once it passed
    through a variable) is fixed by the rule itself.
  - What a call answers when its argument is code is open (068 §7, item 4). Where the typer sees a
    `Term`, it is refused at load.
- **Where it is written:** 068 §1.1 (only written calls are evaluated), §1.2 (a head-bound call is a
  value), §1.3 (the shape, the rule, running a quote, the splice as `eval`), §7 item 4, and the
  Terms list.
- **Tickets.** XFD17 keeps the loader side: a head is data, a `Term` field reads as any other, a
  query reads as a rule body. It no longer quotes inner calls, and it no longer runs a variable
  goal's quote; that moves to the engine ticket. **WI-20261129-37RSR** (filed with the user, tag
  `proposal-068`) builds the rule: no value is run where it is read, `eval[T]`, `call`, the load
  error for a bare `Term` variable goal, and `make_fn`'s plain shape. It also decides 068 §7 item 4
  and the type of a variable written inside a quote pattern.

## 14. A quote of a name is the name (decided with the user 2026-11-29, during XFD17)

**The problem.** A field declared `Term` no longer keeps a name. Reflection facts store a
declaration's name bare (`DeclarationMeta(name: …)`), and the stdlib says to "pass the name in
through a fact". With a quote as a wrapper, no spelling of a name as data matched the stored one.
DV7DP, Z73FX and G9EA9 failed on exactly this.

**Decided (A).** `quoted(term: tagged)` is `tagged`, a dotted name naming a declaration is that
declaration's name, and `quoted(term: K)` is the name `K`, not its value. A call, and any other
content, keeps the wrapper. Rejected:
- (B) reflection storing names quoted;
- (C) names through a `Symbol` field.

**As built (XFD17).**
- A fact's or a rule's head stores the bare name (`quoted_bare_name`,
  `Loader::quoted_dotted_name`), one level (below).
- An equation's sides keep the quote. They keep a const as its name for the bodies they are
  spliced into, so a bare name there is the const, and only the quote marks the name as data.
  Stripped there (the first build), `f2(?a) <=> Q(pattern: quoted(term: seven)) @[simp]`
  spliced into an operation body gave `Q(pattern: 7)`, the name evaluated; kept, the body
  receives the quote (`quoted(term: 7)` until WI-20261129-V7KRE stops a body computing inside
  one), and the replacement fired in a rule body still meets `fact held2(q: Q(pattern:
  quoted(term: seven)))` (row `an_equation_keeps_a_quoted_name_quoted`).
- A rule body's occurrence keeps the quote, so the typer reads its content as data: an operation's
  name there is the name (`check_bare_ref`'s quoted arm, with the `Term` hint the data walk now
  gives a quote's own field). The term view sees through a quote of a bare name to the name
  (`quoted_name_inner`), so the goal meets the fact.
- A query keeps the quote, as a rule body does, and the term view sees through it the same way.
  A name in it is not expanded to an instance.
- A body-built quote of a name still PRINTS as `quoted(term: K)`. It matches as the name, and the
  printer does not see through it.
- Scaland has no occurrence beside the term and no term view, so it strips the name's level
  wherever a clause's term is built (`Loader.quotedName`, `QuotedNameTest`).

**One level only (the user, 2026-11-29).** The pattern `quoted(term: ?c)` missed a fact that
quotes a name, since the fact now holds the bare name. The user: "document, because it should
match quoted(quoted(term: K))". So rule (A) strips ONE level, asked of what is WRITTEN inside the
quote, and `quoted(term: quoted(term: K))` is `quoted(term: K)`.
- The first build applied (A) to the content after converting it, and conversion runs inside out,
  so two levels collapsed to `K`: a bug in the build, fixed by asking it of the written argument
  (`Loader::quote_written_inside`; row `a_quote_of_a_quote_keeps_one_level`).
- `eval` removes one level likewise and does not recurse ("eval return quoted", "which should run
  another eval for other quoted"). This is recorded on WI-20261129-37RSR.
