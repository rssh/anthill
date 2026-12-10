# 077 S3b — the `check` member (proposal 077 §9, question 8)

Status: drawn 2026-12-10 (WI-20261127-V69PS), against the code on 93213a999. S3 is built (its
record: `docs/design/077-s3-domains-by-head-and-typed-facts.md`). Nothing is built here yet. The
programs below are kept in `docs/measurements/077-s3b/`.

## What S3b owes

From 077 §8's table, §9 and the ticket:

1. **`check` beside `fill`.** A `check` member is derived beside `fill` from one walk of the
   constructors. Its one clause waits: `rule check(?x) :- nonvar(?x), checkCase(?x)`.
   `checkCase` holds the cases, a rule of the block and no member of the spec (§9).
2. **Types with no constructors.** Each gets a provision whose `check` is the outer-type test
   and whose `fill` waits (question 9, decided 2026-11-27). At a spec its providers implement,
   the test is deep and `fill` waits (refined 2026-12-05).
3. **The written goal moves.** A written `anthill.kernel.domain(?x, T)` becomes
   `SortDomain[T = T].check(?x)`, with `T` threaded. The kernel name is no longer one a program
   writes (§6).
4. **The guard in front of a body** (question 8, decided 2026-11-27). A trusted call runs nothing.
   A call that is not trusted runs the deep `check` in front of its body and the `fill` after it.
   Today the guard in front is the shallow outer-type test (`__domain_guard`).
5. **Prerequisite (the ticket).** YFD7F's evidence rule is extended to the calls it leaves on the
   plain dictionary inside the program: a citation from an operation body, a clause holding a
   cut, a goal under `not` or a quantifier, a construction with a variable. The second walk is
   then left at a true entry only.
6. **A column that checks and does not generate** (§9, "What it gives"; YFD7F's S4). An untyped
   head column whose type the typer infers as a concrete type gets `check` and no `fill`. A
   value from a query is checked where it enters, and nothing generates.

The flips 077 §8 names: §9's row 2 (`isT(true)`) answers 1; row 4's `noDict` is refused at load;
row 1's junk list is refused by a `check`-only column. The ticket's DONE WHEN says the same:
`Wrap[T = Bool].isT(true)` answers 1, `noDict[X]()` without `requires SortDomain[T = X]` is
refused at load, `cons(head: 5, tail: "junk")` is refused by a check-only column.

## Re-measured on 93213a999 (2026-12-10)

With the debug CLI: `anthill load` and `anthill query`, each query run with `-i 's3b.r6.*'` (or
`s3b.r2.*`) so a name is written short. Found on the way, outside S3b: a dotted name in a query
that names nothing is not refused. `?y <=> s3b.r6.red` (the entity is `s3b.r6.Colour.red`) and
`?y <=> nosuch.thing.here` each answer one solution, `?y = field_access(field_access(nosuch,
thing), here)`; at the same place in a rule body the load refuses "`s3b.qn.red` names nothing: the
namespace `s3b.qn` declares no `red`". So `s3b.r6.firstX(s3b.r6.red, [s3b.r6.red])` answers no
solutions, where `s3b.r6.firstX(s3b.r6.Colour.red, [s3b.r6.Colour.red])` answers `true`.

**Done by S3.**
- **Row 4.** `noDict[X]() -> Int64 effects {Error} = Wrap[T = X].el.takeN(9).length()` is refused
  at load (S3.5d): "`noDict` cites `s3b.r3.Wrap.el` at its type parameter `X`, and holds no
  `SortDomain` there … write `requires SortDomain[T = X]` on …". Row 3's `hasNo[X](v: X)` is
  refused the same way, as 060.1 §8.18 decided (`r346-rigid-and-flexible.anthill`).
- **A citation at a caller's rigid without the requirement** is refused at load (S3.5d). This item
  of §8's S3b row is done.
- **Row 6** (`r6-flexible.anthill`). Over `rule ll(?w: List[T = List[T = ?t]]) :- true`,
  `ll([[?a], [red]])` answers `?a = red` and `?a = green`: the argument's type fixes `?t` at the
  citation. `ll([[], []])` answers `true`: a query is not refused for a type nothing fixes
  (S3.5d), and nothing is filled. `ll([[?a]])` is refused: "the type of `ll`'s column `_1` is
  left open at this goal: it is `List[T = List[T = ?_]]` …".
- **Row 1's junk list cannot be written.** `firstX(red, cons(head: red, tail: "junk"))` is refused
  where the query is typed (S3.5c): "type mismatch in cons.tail (entity-field): expected
  List[T = Colour], got String". The loader refuses the same construction in a rule body and in a
  fact (S1 (e)). Only a host function can hand such a value in.

**Still owed.**
- **Row 2** (`r2-written-domain.anthill`). In `sort Wrap[T]`, `rule isT(?x) :-
  anthill.kernel.domain(?x, T)` cited as `Wrap[T = Bool].isT(true)` answers nothing (`viaIsT`),
  where `rule el(?x: T) :- true` cited the same way answers `?r = 1` (`viaEl`). Open,
  `countIsT[X = Bool]()` (`Wrap[T = X].isT.takeN(9).length()`) is conditional, its residual
  undischarged; `countEl[X = Bool]()` is `2`. As on 2026-11-27.

## The census (measured 2026-12-10)

**How.** A probe kept out of the build, `docs/measurements/077-s3b/s3b-probe.patch`, with its runner
`s3b-runs.sh` and its reader `s3b-census.py` (the runner's header says how to apply, run and read
them). Switched on, it logs each citation of a typed column at load, with what its slot is; each
typed column given no `fill`; and, per thread, what ran at a typed head. It also runs a stand-in
for the deep check at the guard (S1 (e)'s: the loader's value check, `check_value_against_type`),
on a ground value at a ground bound, and counts what it says without acting on it. Two runs over
the whole workspace and the families, the second with the argument's form and the shallow guard's
verdict beside the deep one. Both pass whole: 13 463 passed, 0 failed, 26 ignored, the families
green, as at HEAD. So the probe moves no verdict while it counts.

A site counts once per test that met it. Programs a test expects refused count too: a citation is
logged where it is routed, before a later refusal.

### C1. What a citation of a typed column passes

| the slot, and why | sites | tests |
|---|---:|---:|
| trusted (YFD7F) | 34 | 34 |
| plain: an operation body's citation, at a column its argument binds | 584 | 193 |
| plain: an operation body's citation, at a column it generates | 174 | 129 |
| plain: the callee's bound has a variable, and the goal is no recursion of the clause on itself | 234 | 150 |
| plain: a variable the clause did not establish | 192 | 180 |
| plain: a constant (`red`) | 178 | 126 |
| plain: a construction with no variable (`wrap(v: 1)`) | 176 | 145 |
| plain: a call (`f(x)`) | 11 | 13 |
| plain: a construction with a variable | 9 | 20 |
| plain: a tuple with no variable | 3 | 14 |
| plain: a goal under `not` or a quantifier | 31 | 46 |
| plain: a clause holding a cut | 3 | 19 |
| plain: established, at another type than the bound | 4 | 4 |
| plain: no head slot for the column | 4 | 8 |
| a query's goal | 320 | 237 |

The standard library cites no typed column: no hit is in it. The trusted sites are in YFD7F's own
rows (8) and H6323's map rows (7), and 19 elsewhere. The cut's three are two of YFD7F's rows (the
reason the rule leaves a cut out) and one of 09E6M's.

What this says for the prerequisite. The ticket names four kinds. In weight they are an operation
body's citation (584 sites where a value is passed), a goal under a scope (31), a construction with
a variable (9) and a cut (3). Two kinds it does not name are larger than three of those:
- **a bound the citation instantiates** (234). `Wrap[T = Bool].el(true)`, over `rule el(?x: T)`,
  is passed the plain dictionary: the bracket fixes `T` at `Bool`, and `true` is established at
  `Bool`, but the rule trusts a bound with a variable only in the clause's own recursion;
- **a constant or a construction with no variable** (178 + 176 + 3). The rule trusts "a literal,
  typed at load", and reads only `Expr::Const`: `red` and `wrap(v: 1)` are typed at load as well.

### C2. What runs

Summed over the tests, with the number of tests that ran it.

| what | on a ground value | partly bound | unbound |
|---|---:|---:|---:|
| the guard in front of a body | 4 293 (626) | 744 (74) | 753 (230) |
| a typed column's own `fill` after the body | 2 687 (547) | 36 (27) | 205 (84) |
| a `fill` inside a walk | 3 908 (308) | 22 (8) | 859 (84) |
| a written `domain` goal, or the waiting check of a column with no `fill` | 3 175 (389) | 4 (2) | 96 (31) |

A trusted slot dropped a column's guard and `fill` 1 784 times, in 20 tests.

So today, at a call that is not trusted, a bound value is walked once: by the `fill` after the body
(2 687 times). The deep check in front would walk it a second time: about 3 100 more walks, at
today's slots.

### C3. What the deep check refuses

The stand-in ran at the guard on a ground value at a ground bound 3 793 times. It held 3 123 times,
refused 500 (100 distinct cases, 50 tests), and found no term 3; at a bound with a variable (667)
it did not run. Of the 500 refusals, 339 are of values the shallow guard refutes too. 161 (27
distinct, 11 tests) are of values the shallow guard lets through:

- **24 mistyped values the `fill` refutes after the body** (BHCVT). `rule p(?x: Buf[Int64, Bool])
  :- q(?x)` reads `q`'s mixed facts. The shallow guard lets through a ground value whose carried
  type has an open part (`buf(v: "s")` carries `Buf[T = String, N = ?]`), even at another head
  (`buf(v: 1)` at `Option[T = Int64]`), and the `fill` after the body refutes it. A refusal in
  front gives the same answers. No well-typed value of these rows is refused.
- **3 of the stand-in's limits**, which the derived `check` must not share: a value of a refining
  sort at a sort with no constructors (`boom(why: "b")` and `other(n: 2)` at `Base`, S3.5d's
  rows), and a proof's stand-in for an operation's parameter (`y` at `Int64`, S3.5e's `atParam`).

**The stand-in refusing.** Over anthill-core with the stand-in failing the guard where it refuses
(`s3b-runs.sh OUT deep-fail -p anthill-core`, optimized): 12 363 passed, 6 failed, 9 ignored. The 6
are the three limits, and nothing else: `wi_dapcn_s35d_sort_with_no_constructors_test`'s
`a_generic_operation_is_callable_at_a_sort_with_no_constructors` and
`a_sort_that_provides_a_spec_at_itself_has_the_check_in_one_load`, and
`wi_atvc1_rule_goal_implicit_arguments_test`'s `a_callers_wider_pattern_reaches_a_reify_through_a_rule`
(`Base`); `wi_dapcn_s35e_no_type_off_a_value_test`'s `a_law_a_proof_uses_is_at_the_typers_types`,
`a_generic_callees_law_is_at_the_callers_types` and `a_laws_guard_passes_its_typed_relation_the_laws_type`
(`y`). S1 (e), on 2026-12-02, moved no row: S3.5d and S3.5e came after it.

### C4. The written `domain` goals

Counted in the sources, not by the probe. The stdlib and the
  examples write none. Only tests do: about 45 goals in 8 files of `anthill-core/tests/include/`
  (`wi_wt8wg_domain_value_face_test` 14, `wi_0jwyf_type_with_no_term_form_test` 11,
  `wi_shed7_fillable_test` 7, `wi_dapcn_s35d_sort_with_no_constructors_test` 4,
  `wi_8dxvk_rule_requirements_test` 3, `wi582_typed_rule_pattern_test` 3,
  `wi_wf14z_clause_typed_as_a_whole_test` 2, `wi_yr3n7_domain_check_test` 1). By the type they
  are at: a concrete type, about 21 (`Int64`, `Colour`, `String`, `List[T = Letter]`, `Base`);
  a type with a variable, 2 (`List[T = ?e]`, `?t`); a sort's type parameter, 2 (`T`, `C`); a
  spec, 3 (`Summable`, which the builtin refuses); a type with no term form, about 8 (a function
  type, `if true then Int64 else String`); a wrong shape, about 4 (a third operand, a label).
  Beside them, the loader writes one clause with the goal: a sort with no constructors gets
  `__fill(?x) :- anthill.kernel.domain(?x, Base)` (S3.5d).

### C5. Typed columns with no `fill`

54 sites, by distinct site: 53 at a type with no domain, and one written domain's own clause (the
generator itself, by design). Each has the waiting `domain` check as its only goal.

| the type | sites |
|---|---:|
| a spec, or a type over one: `Sp` (7, three instances), `Summable`, `Ord`, `Eqq`, `Sizer`, `List[T = Summable]` | 12 |
| a sort with no domain, abstract or with a parameter left open: `Wrap[T = T]`, `Wrap[T = A]`, `Bag`, `Holder`, `Ticker`, `Leaf`, `Palette`, `Cap[P = Int64]`, `Box2[R = {Clock}]` | 11 |
| a function type: `(Int64) -> Int64`, `Function[…]`, `(Summable) -> Int64`, `List[T = () -> ?]` | 9 |
| a constructor written as a type: `buf[]`, `buf[T = Int64]`, `some[T = Int64]`, `none[]`, `List[T = some]` | 8 |
| an interface type: `Map[K = String, V = Int64]` 2, `Stream[…]` 4 | 6 |
| a type projection: `Buf[…].N`, `List[…].N`, `List[T = v.T]` | 6 |
| a name that names nothing (rows of a refusal) | 2 |

## Plan (agreed with the user 2026-12-10)

S3b in six steps, each measured, built, backed out at its rows and reviewed as S3.5's were. Each
step's kernel-language text is agreed with the user before it lands. **The order, DECIDED (user,
2026-12-10): "This order"**, starting with step 1; the trust rule is widened (step 3) before the
deep `check` stands in front (step 4).

1. **`check` beside `fill`.** `SortDomain` declares `rule check(?x)`. The derivation emits, from
   the walk that emits `fill`, the waiting clause `check(?x) :- nonvar(?x), checkCase(?x)` and one
   `checkCase` per constructor. A primitive's and a sort with no constructors' `check` is the
   outer-type test. A goal `SortDomain[T = X].check(?x)` is dispatched through the dictionary, as
   `fill` is (`apply_member`). Rows drive it: `[1, 2]` holds at `List[T = Int64]`; a host's
   `cons(head: 5, tail: "junk")` is refused; `[?a, true]` at `List[T = Bool]` waits on `?a`; `?l`
   waits whole. From C3, the derived `check` must hold where the stand-in did not: for a value of a
   refining sort at a sort with no constructors, and for a proof's stand-in for a parameter.
   Nothing else calls `check` yet, so no other row moves.
2. **The written `domain` goal goes.** A program that writes `anthill.kernel.domain(?x, T)` is
   refused at load, and the refusal names the repair, `SortDomain[T = T].check(?x)`. Row 2 flips:
   `Wrap[T = Bool].isT(true)` answers 1. The about 45 written goals of C4 are rewritten, or become
   rows of the refusal.
3. **The trust rule widened** (the prerequisite). By C1's weight: an operation body's citation at a
   column its argument binds; a bound the citation instantiates (`Wrap[T = Bool].el(true)`); a
   constant and a construction with no variable, typed at load as a literal is; a goal under `not`
   or a quantifier; a construction with a variable; a call whose type the typer gave. The second
   walk is then left at a query's goal, a variable no goal of the clause established, and a cut.
4. **The guard is the deep `check`** at a call that is not trusted (question 8). A trusted call
   runs nothing, as today. From C3, no answer moves: a value the deep check refuses in front is one
   the shallow guard refutes, or one the `fill` refutes after the body. The 6 rows the stand-in
   moved are its own limits, which step 1's rows hold the derived `check` to.
5. **A column that checks and does not generate** (YFD7F's S4). An untyped head column the typer
   types at a concrete type gets `check` in front and no `fill`. Row 1's junk list, handed in by a
   host, is refused there.
6. **A `SortDomain` for every type** (question 9). The 53 columns of C5: an interface type
   (`Map`, `Stream`, `Set`) checks deep through the value's provider, and its `fill` waits; a spec,
   a function type, an abstract sort, a projection and a constructor written as a type each get a
   provision whose `check` is the outer-type test and whose `fill` waits.

**Questions for the user.**
- A clause holding a cut (C1: 3 sites). A cut is the body goal `!`: once the search reaches it, it
  drops the other ways of proving the call it had kept open. A clause holds one where its body
  writes `!`, or where the loader writes one for it: `once(…)`, an `if … then … else …` in a rule
  body, and a priority rule each expand to a clause with a cut. Its calls cannot be trusted, since
  trust moves the callee's `fill` to after the caller's body, past the cut. YFD7F's row
  `a_cut_keeps_the_callee_fill_before_it` measures it: over `rule pair(?m: List[T = Bool]) :- ?m
  <=> [?, ?]` and `rule firstPair(?l: List[T = Bool]) :- pair(?l), !`, `firstPair(?l)` answers one
  list, `[true, true]`, because `pair`'s own `fill` fills both cells before the `!`. Trusted,
  `pair` would leave the cells open, the `!` would commit to that, and `firstPair`'s `fill` after
  it would give all four lists. So a bound value is walked twice at such a call, by `check` and
  by `fill`. Keep it so, or add a third kind of slot that skips the `check` and keeps the `fill`?
  **DECIDED (user, 2026-12-10): keep both.** In a clause holding a cut no call is trusted, a call
  whose value the caller has established included: the callee runs its `check` in front and its
  `fill` after. The `check` is redundant there and costs one more walk of a bound value, at the 3
  calls C1 found, all in tests. No third kind of slot is built.
- The two kinds C1 found beyond the ticket's four: include them in step 3?
  **DECIDED (user, 2026-12-10): include both.** Step 3 also trusts a call whose bracket fixes the
  callee's bound at the type its argument is established at (`Wrap[T = Bool].el(true)`, 234
  calls), and a constant or a construction with no variable, typed at load as a literal is
  (`p(red)`, `p(wrap(v: 1))`, 357 calls).

## S3b.1 — measured (2026-12-10)

**`SortDomain` today** (`stdlib/anthill/reflect/reflect.anthill`) declares no member of its own: it
is `provides Fillable[T = T]`, whose `fill` it answers. Step 1 adds `rule check(?x)` to it.

**A provision implements every rule member of its spec.** The loader refuses a `where` block that
leaves one out: "`SortDomain` declares the rule `check`, and the block writes no rule `check` — a
provision implements every member of its spec" (`load.rs`, the block's members). So once
`SortDomain` declares `check`, every written domain needs a `check`, written or given.

**The written domains.** None in the stdlib or the examples. In the tests: 46 `provides
SortDomain[…]` blocks in 6 files (`wi_v69ps_provision_rule_members_test` 23,
`wi_v69ps_s3_domain_by_head_test` 13, `wi_hwd8a_tuple_domain_and_pattern_test` 6,
`wi_je2mt_provision_at_its_carrier_test` 2, `wi_dapcn_s33_column_domain_test` 1,
`wi_cxr5b_provision_carrier_test` 1), and about 10 domains in the older spelling, `rule
domain(…)` in a sort's body, in 7 files. Some are rows of a refusal.

**A written domain may list fewer values than its type has, and a typed column answers only
those.** S2's row `a_sortdomain_blocks_fill_is_its_carriers_domain`:

```anthill
sort Colour
  entity red
  entity green
  entity blue
  provides SortDomain[T = Colour] where
    rule fill(red) :- true
    rule fill(green) :- true
  end
end
rule all(?x: Colour) :- true
```

`all(?x)` answers `red` and `green`, not `blue`; `all(blue)` answers nothing, refuted by the
`fill` after the body. `Opt[T]` (`none`, `some(v: T)`) with a block that writes only `fill(none)`
answers `none` alone at `Opt[T = Colour]`.

**So what `check` is at a written domain is a choice.** DECIDED (user, 2026-12-10): **(A), "Derived
from its fill".** The three options, as asked:

- (A) derived from the written `fill`: each clause of `fill` gives a case of `check` with the same
  head, its `fill` goals (its own recursion, a condition's) read as `check` goals, and a rule of
  the block that `fill` reaches given a twin the same way. `check(blue)` fails and `check(red)`
  holds: `check` and `fill` agree on every value, and `check` never enumerates. A block may write
  its own `check` instead.
- (B) from the type's constructors, as a derived domain's: `check(blue)` holds, since `blue` is a
  `Colour`, and the `fill` after the body still refutes it. `check` and `fill` disagree on `blue`.
- (C) written by the block, as 077 §9's `List` example writes it: a block without `check` is
  refused at load, and the 56 written domains of the tests are rewritten.

A sort's derived domain, an infinite primitive's and a sort with no constructors' are not in
question: the derivation emits `check` beside `fill` (§9), and the last two have the outer-type
test as both.

## S3b.1 — the build (planned 2026-12-10, from the decisions above)

**The member.** `SortDomain` declares `rule check(?x)` beside the `fill` it provides through
`Fillable` (§9). `Fillable` is unchanged. A `SortDomain` block is not held to "a provision
implements every member of its spec" (`load::file_block_members` reads its `fill` where its domain
is derived), so no block is refused for writing no `check`.

**The dispatch.** A new kernel builtin, `anthill.kernel.apply_check(D, ?x)`, beside
`apply_domain(D, ?x)`: the same evidence (a dictionary, a type, a sub of a dictionary, a tuple's),
read by the same code (`lower_apply_domain`, given which member it runs). At a provider it calls
the provider's `check` relation (`SortDomainEntry::check`) where `apply_domain` calls its `fill`, the
dictionary handed in the same way, and opens no rounds: a `check` generates nothing. Woven where a
`fill` goal is: `SortDomain[T = X].check(?x)` at a concrete bracket, at a requirement, and at a
block's condition or own recursion.

**Its relations, by kind of domain** — §9's shape, `check` the one waiting clause and the cases
`checkCase`, the constructor in the head:

| domain | `check` |
|---|---|
| derived from constructors | `<S>.__check(?x) :- nonvar(?x), <S>.__checkCase(?x)`, the cases `<S>.__checkCase(c(f…)) :- apply_check(e, ?f)…`, one per constructor, from the walk that emits `fill`. Where a case reads the dictionary, `__check` reads it too and hands it to the cases (`__within_requirements`, as a citation does) |
| `Bool` | the same shape, a case per literal |
| outer-type test (`Int64`, `sort Base end`) | the `fill` relation itself: the test waits on an unbound value |
| written (a block's `fill`, a `rule domain`) | the block's written `check` if it has one, as the cases, with the waiting clause in front and its calls of itself made calls of that clause (the second review); else derived from `fill` (decision (A)): each `fill` clause copied into a case, its `fill` goals made `check` goals, a rule `fill` reaches through copied the same way, and the waiting clause in front |

A written domain's waiting clause is built after the typer lowered the cases' goals where the block is
conditional, since it hands the cases the dictionary they then read.

**Left for later steps:** a tuple's `check` waits at the dispatch on an unbound value, since a tuple
has no `SortDomain` provision yet (step 6); a type with no domain answers the conformance question,
as `fill` does there (step 6).

## S3b.1 — built (2026-12-10)

**What is built.** As planned above, with three things the suite found:

1. **The waiting clause's case goal always rides in the marker** (`__within_requirements(checkCase(?x),
   checkCase, …)`), with no dictionary where the cases read none. First built as a plain goal there,
   MEASURED over anthill-core: 51 rows failed. 46 were refused at load, "this goal over
   `__checkCase`'s facts leaves the type of its column `_1` open: it is `Host[A = ?_, B = ?_]`", at
   a sort whose type parameters no field reads (`Host[A, B]` with `entity host`, `Narrow2[Q]`,
   `Ones[T]`, a written `Opt[T]` that lists `none` alone): its cases are all facts, so the typer
   reads the goal as one over facts at an open type, which §8.13 refuses. Two panicked (WI-954) on a
   sort the loader had refused, whose columns the goal's typing opened. The clause is the kernel's,
   and its `?x` is at the type the dispatch names, which no typing of the clause could fix; the rule
   sweep does not type a clause that holds the marker, as it does not type a routed one.
2. **`check`, its cases and a written domain's copies are the sort's own domain relations**
   (`KnowledgeBase::fill_relation_sort`), as `fill` and its value face are: the typed-head pass leaves
   them to the derivation, and puts a written domain's guard alone on a copied case whose clause
   writes a bound (`rule fill(?b: Bx) :- …`). A copy keeps that bound (`copy_clause`).
3. **A copy's refusal is the copied clause's where that clause draws one too**
   (`KnowledgeBase::written_check_copy_of`, a map from each copy to its clause): the rule sweep and the
   routing drop it there, and report it where the clause draws none, since the fault is then the
   copy's alone. The copy renames `fill` to `check`, which have one signature. MEASURED before: a
   bracket on a parameter no condition reads was refused twice, as `fill` and as `check`
   (`wi_v69ps_provision_rule_members_test`'s `Pair`). And where the load refused every clause a
   written `fill` had, the copies stay, made before the typer ran, and the waiting clause stands at
   their place; a written domain with no copied case is a fault of the derivation, and panics.

**What the probes answer** (`docs/measurements/077-s3b/s3b1-check.anthill`, `s3b1-check-written.anthill`,
by the CLI):

| goal | answer |
|---|---|
| `chkC(red)`, `chkH(hr)`, `chkBH(box(v: hr))`, `chkBH(nobox)`, `chkLB([true, false])`, `chkI(5)`, `chkB(true)`, `chkTH(node(l: leaf(v: hr), r: leaf(v: hg)))`, `chkO(oa)`, `chkP(pr)`, `chkN(s(p: s(p: z)))`, `chkT((a: hr, b: hg))`, `useReq(hr)` | holds, definite |
| `chkH(hb)`, `chkBH(box(v: hb))`, `chkTH(node(… leaf(v: hb)))`, `chkO(ob)`, `chkP(pb)`, `chkN(s(p: w))`, `chkT((a: hr, b: hb))`, `useReq(hb)` | no solutions |
| `chkC(?x)`, `chkH(?x)`, `chkBH(?b)`, `chkLB([?a, true])`, `chkI(?n)`, `chkB(?b)`, `chkTH(leaf(v: ?q))`, `chkP(?x)`, `chkN(s(p: ?q))`, `chkT((a: ?p, b: hr))`, `chkT(?t)` | one conditional answer, nothing generated |
| `later(?b)`, which binds `?b` after the check | `?b = box(v: hr)`, definite |
| `useReq(?x)` | `hr`, `hg`: the `fill` after the body generates; the `check` in it waits |

A value no typing reached is walked too: a host's `cons(head: 5, tail: "junk")` is no `List[T =
Int64]` (the unit row `fill_derive::tests::check_refutes_a_value_no_typing_reached`).

**Rows**: `wi_v69ps_s3b_check_member_test` (15, four of them from the second review) and two unit
rows (`fill_derive::tests`). No row of the suite moved: anthill-core, optimized, 12 379 / 0 / 9
before the review; wi_tests and the unit tests, 10 702 and 718, after it, and 10 713 and 718 after
the second.

**Back-outs, MEASURED 2026-12-10** after the review, one switch at a time over wi_tests and
anthill-core's unit tests, optimized (`docs/measurements/077-s3b/s3b1-backouts.py`, run by
`s3b1-backouts.sh`). Each switch fails the rows named and no other; with the switches compiled in
and none set, nothing fails. MEASURED again after the second review, with its four switches (WC, WR,
TC, N): over the same suites, and then over this file's rows once `Wg`, the conditional block with
its own `check`, had a program of its own. In the shared program it made O fail every row there at
the load, which hid what O does. Row names are short: "derived walk" is
`a_derived_domains_check_walks_a_bound_value_and_waits_on_an_unbound_one`, "own check waits" is
`a_blocks_own_check_waits_on_an_unbound_value`, "conditional own check" is
`a_conditional_blocks_own_check_waits_too`, "refused block" is
`a_refused_blocks_check_is_taken_out_with_it`, "residual's names" is
`a_waiting_checks_answer_names_its_cases_as_the_spec_does`, and so on.

| switch | backs out | fails |
|---|---|---|
| D | no `check` cases beside `fill`'s (constructors, `Bool`) | unit `check_refutes…`; derived walk, condition's dictionary, primitives, parameter no field reads, conditional own check (`Bool` has no case), residual's names (`Colour` has none) |
| W | the waiting clause asks no `nonvar` | derived walk, written agrees, copied cases, written bound, primitives, tuples, parameter no field reads, own check waits, conditional own check, residual's names |
| H | the waiting clause hands the cases no dictionary | unit `check_refutes…`; condition's dictionary, conditional own check (`gl(v: 5, …)` holds, at a type read off the value) |
| A | no `check` derived from a written `fill` | unit `a_copied_case_keeps…`; every row that loads the shared program, and 4 rows of 2 other files: each panics, a written domain's `check` having no case |
| R | a copy's own recursion left a call of `fill` | copied cases |
| M | a copy's `SortDomain[T = …].fill` left `fill` | copied cases, written bound |
| K | no waiting clause for a conditional written domain | condition's dictionary (`lateTr`), copied cases, conditional own check |
| L | a conditional block's `check` relations not lowered with it | every row that loads the shared program, conditional own check, and 3 of the same 4 rows: refused at load, a `SortDomain[T = T].check` read by no lowering |
| O | a block's own `check` not read | block's own check (`ob` holds); conditional own check, refused at load (`Wg`'s `SortDomain[T = T].check` read by no lowering) |
| V | `check` dispatched as any rule member (`apply_member`) | both unit rows and every row that writes `check` (13) |
| Y | a block's `check` arity not checked | refused without `fill` or at another arity |
| G | the case goal written plain where the cases read no dictionary | parameter no field reads; 49 rows of 22 other files |
| C | a copy's refusal reported where its clause drew one too | `wi_v69ps_provision_rule_members_test`'s `a_block_this_stage_does_not_load_is_refused` (`Pair`, refused twice) |
| Rg | the `check` relations not registered (item 2) | written bound |
| B | a copied case not given its clause's bounds | unit `a_copied_case_keeps…` |
| WC | a block's own `check` dispatched as written, with no waiting clause in front | own check waits (`chkO(?x)` answers `oa`, definite), conditional own check |
| WR | a block's own `check`'s calls of itself left calls of it, not of the waiting clause | own check waits (`?n` is `ws`, and 97 conditional answers); the conditional one passes, BY DESIGN: its call is read through the dictionary |
| TC | a refused block's derived `check` left in | refused block (the helper's copy refused again, at the `fill` the program wrote) |
| N | the derivation's `check` relations printed by their internal names | residual's names (`__checkCase(?_)`) |

L shows what the review's first finding was about. Before the review, a copy's refusals were dropped
whether or not its clause drew one, and L failed one row: its refusal was dropped, and `Tr`'s `check`
answered nothing. A's 4 rows outside are `wi_dapcn_s33_column_domain_test`'s
`a_fill_that_reads_an_absence_is_refused_naming_why` and three of
`wi_v69ps_provision_rule_members_test`, each with a conditional block. L's are 3 of them: until the
second review it failed `a_block_this_stage_does_not_load_is_refused` too, at its block refused for a
helper that calls `fill`, whose copies stayed (TC). Before the
review, A failed 5 rows of this file and no other (no panic yet), and C and Rg each failed the `Pair`
row (Rg through the registry, which knew a copy then).

G's 49 rows: 45 refused at load ("this goal over `__checkCase`'s facts leaves the type of its column
…"), 2 WI-954 panics (`typing/pattern.rs`), and 2 that compare a load's errors with another's
(`wi1082`'s `a_written_slot_is_never_touched`, `wi_g37hs`'s `a_clause_two_down_is_read_through_the_middle`).
By file: `wi_c580v_type_argument_through_requires_test` 9, `wi_g37hs_refinement_reads_clause_test` 6,
`wi_hqh9k_one_opening_of_a_field_path_test` 5, `wi_pndtk_open_slot_at_argument_test` 3,
`wi_cxr5b_concrete_bracket_test` 3, `value_holding_type_readers_test` 3,
`wi_x3hw2_type_on_an_occurrence_test` 2, `wi_tgaad_operation_scope_is_its_own_test` 2,
`wi_ezqgx_contract_clause_path_names_nothing_test` 2, `wi698_row_param_refinement_test` 2, and one each
in `wi_zy11j_type_display_order_test`, `wi_vm3yb_effect_registration_test`,
`wi_v69ps_provision_rule_members_test`, `wi_hzvqa_alias_receiver_test`, `wi_g9ea9_meta_block_token_test`,
`wi_cxr5b_provision_carrier_test`, `wi_cxr5b_call_fixes_test`, `wi_a3fy2_rule_body_type_receiver_test`,
`wi_2kv4y_unfixed_carrier_test`, `wi1082_self_return_tie_test`, `wi1078_unbound_return_var_test`,
`wi1000_secondary_entry_content_test`. None of them is about `check`: each loads a sort whose type
parameter no field reads, and the step's own row says so at its site.

**Reviewed** (/code-review high, 2026-12-10), five findings, each fixed:
- A copy's refusals were dropped whether or not its clause drew one. They are now dropped only where
  it did (item 3); before, a fault only the copy had would have loaded clean.
- No row showed a conditional written domain's `check` handed its dictionary: [H] failed only the
  derived `Box` rows, and every `Tr` value was concrete. `lateTr` and `lateTb` bind the element after
  the check.
- A tuple's `check` opened a generation round, as `fill` does. It opens none now.
- A copied case lost its clause's written bound, so a value no typing reached passed where the
  clause's guard refutes it. The copy keeps the bound (the unit row `a_copied_case_keeps_its_clauses_bound`),
  and the registry of item 2 now has a row (`a_copied_cases_written_bound_is_a_guard_alone`).
- A written domain with no copied case left its `check` with no clause, refuting every value without
  a word. It now panics: by item 3, only a fault of the derivation leaves it so.

**Reviewed again** (/code-review high, 2026-12-10, at the user's request), three findings, each
fixed. Each was MEASURED with the CLI before the fix:
- A block's own `check` generated. `run` made the written relation the entry's `check`, so
  `apply_check` called it with no waiting clause in front: over `rule check(?x) :- ?x <=> hr` and
  `rule check(hg) :- true`, `chk(?x)` answered `hg` and `hr`, against §5.3's "It generates nothing".
  The written `check` is now the cases, and the waiting clause stands in front, as for derived cases
  (`fill_derive::wait_in_written_check`). Its calls of itself, and the block's other rules' calls of
  it, are made calls of the waiting clause, rewritten in place: the block's rules are its own (§8.7).
  So a recursive `check` waits on an unbound part too: `chkWc(wl(v: hr, next: ?n))` is one waiting
  answer, where the old one gave `?n = ws`. In a conditional block the call of the member was
  already read through the dictionary, and so reached the waiting clause either way.
- A conditional block refused for a helper that calls `fill` drew a second refusal, "type mismatch
  in check.rule (rule): expected the relation written without the bracket,
  `anthill.reflect.SortDomain.check(…)` …", at the `fill` the program wrote. The block is refused
  after its domain was derived (`load::file_block_members`), and its rules were taken out, but the
  helper's copy stayed, was routed alone and refused. The refusal now takes out the `check` derived
  from the block too (`take_out_derived_check`). The waiting clause is then not emitted for it: no
  case is left, and its `fill` has no clause. A written domain with no case while its `fill` has
  clauses still panics.
- A waiting answer printed the internal relation: `residual: nonvar(?_), __checkCase(?_)`. The
  derivation's relations keep their internal qualified names, which no program declares, and are
  printed `check` and `checkCase`, as §5.3 writes the clause; a rule a written `fill` reaches is
  copied under its own printed name.

**Gate** (2026-12-10, after the review): scripts/test.sh 13 476 / 0 / 26; scripts/families.sh green,
no verdict moved; ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 anthill-core 12 382 / 0 / 9; scaland
testFull green (819, 51 with 2 skipped, 1), run before the review's fixes, which touch no stdlib file.
After the second review: scripts/test.sh 13 480 / 0 / 26; scripts/families.sh green, no verdict
moved; ANTHILL_TEST_OPT=2 ANTHILL_TEST_TWO_STEP_LOAD=1 anthill-core 12 386 / 0 / 9. Each is the four
new rows more. scaland was not run again: the second review's fixes touch no stdlib file either.

**Left**, each for a later step or by design:
- A written `fill` clause's goals of other relations are kept in its `check` case as written. Where one
  binds a part of the value (`fill(box(v: ?v)) :- member(?v, [hr, hg])`), the `check` binds it too, and
  generates at an unbound part. Only `fill`'s own goals are made `check` goals.
- The rules a written `fill` reaches are found by goals written without a bracket. A rule reached
  through a bracket or as a value (`all(?t, fill)`) is not copied, and its `fill` goals stay `fill`.
- A tuple's `check` waits at the dispatch on an unbound tuple: a tuple has no `SortDomain` provision
  of its own yet (step 6). Neither does a type with no domain, whose `check` is the conformance
  question, as its `fill` is.
- A refusal only a copy makes is reported, but no program is known that draws one: the rename keeps
  the signature, and a `Fillable.fill` under another spec's bracket is not renamed. So no row drives
  that half of item 3.
- A typer error the sweep raises whatever `reports` says (a dot on a written type,
  `body_with_written_type_calls`) is raised for a copy too, beside its clause's. None is measured.
- A block's own `check`, waiting, is printed by the block's name for it, `nonvar(?_),
  check#SortDomain(?_)`, as every rule of a block is (`aux#SortDomain`). A conditional waiting
  clause's dictionary read is printed with it: `nonvar(?_), find_dictionary(SortDomain, SortDomain,
  ?_, out: ?_), checkCase(?_)`.

### S3b.1 — the spec text (kernel-language §5.3; applied 2026-12-10)

Where: §5.3, after the paragraph on a sort with no constructors ("Declare the operation in the load
that declares the sort.") and before **The head decides the mode**.

> **`SortDomain` has a second rule member, `check`** (proposal 077 §9).
> `SortDomain[T = X].check(?x)` holds where `?x` is an `X`.
> It walks a bound value, constructor by constructor.
> It waits on an unbound part.
> It generates nothing.
> Its one clause waits, by §8.3: `rule check(?x) :- nonvar(?x), checkCase(?x)`.
> Its cases are `fill`'s, the constructor in the head:
>
> ```
> List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]    -- derived
>   rule check(?x) :- nonvar(?x), checkCase(?x)
>   rule checkCase(nil)
>   rule checkCase(cons(head: ?h, tail: ?t)) :- check(?t), SortDomain[T].check(?h)
> ```
>
> At `List[T = Bool]`, `check([true, false])` holds.
> `check([?a, true])` checks `true` and waits on `?a`.
> `check(?l)` waits whole.
> If nothing binds `?l`, its answer is conditional.
> `Bool`'s cases are its two literals.
> An infinite primitive's `check` is the conformance check its `fill` is.
> So is the `check` of a sort with no constructors.
> A tuple's `check` is its components' `check`.
>
> A written domain's `check` is derived from its `fill`.
> Each `fill` clause gives a case with the same head.
> Its `fill` goals become `check` goals.
> Its other goals, and the bounds it writes, are kept as written.
> So where `fill` lists `red` and `green` at a `Colour` of three, `check(blue)` is false.
> A block may write its own `check` instead.
> It takes one argument, as `fill` does.
> Its clauses are the cases.
> The waiting clause stands in front of them, as in front of derived cases.
> If the block's `check` calls itself, the call reaches the waiting clause.
> So it waits on an unbound part, as a derived `check` does.
>
> A goal reaches `check` as it reaches `fill`.
> `SortDomain[T = Colour].check(?x)` reads `Colour`'s domain.
> Under a requirement `SortDomain[T = A]`, `SortDomain.check(?x)` reads the requirement's.
> *Not yet*: a typed column's guard is the conformance check, not `check`.

**Agreed with the user** (2026-12-10, "Apply, fix stale too"): the text above, in §5.3 where said,
and the two stale sentences below corrected. The condition in the example is written
`SortDomain[T].check(?h)`, as the `fill` example above it writes `SortDomain[T].fill(?h)`; the text
shown wrote `SortDomain[T = T]`, and both load (MEASURED, CLI).

**Agreed with the user** (2026-12-10, "Add them"), after the second review: the four lines on a
block's own `check`, from "Its clauses are the cases." on. They state what the second review's first
fix made true: the code already met §5.3's "It generates nothing" for every `check`, but nothing said
how a block's own `check` meets it.

The two stale sentences, corrected as applied:
- §5.4: a bracket before a goal of a relation with no clause of its own is still refused, but a
  spec's rule member at a type with no variable is the exception, and its bracket names the provider
  whose clauses answer. MEASURED (CLI): `Pick[T = Colour].pick(?x)` answers `red`;
  `Wrap[T = Int64].el(?x)` over a body-less `el` of a sort that is no spec is still refused, "has no
  clause of its own"; `?r <=> Wrap[T = Int64].el` is still refused.
- §8.7: a `where` block holds operations and rules: the spec's rule members, and helpers the block's
  rules call. Every rule of the block is the block's own. MEASURED (CLI): a helper `aux` in a `Pick`
  block answers through `pick`; a goal `aux(?x)` outside the block names nothing.

What was found:
**Two older sentences are stale** (found writing this, not changed by S3b). §5.4's bracket paragraph
(the `**three** positions` one) says a bracket before a goal of a relation with no clause of its own
is refused, with the example `SortDomain[T = Colour].fill(?x)`. Since 077 S3.1 that goal is lowered
and answers: `rule fC(?x) :- SortDomain[T = Colour].fill(?x)` answers `red` and `green` (MEASURED
2026-12-10, CLI). And §8.7's provision paragraph (proposal 066) says a `where` block "holds operations only", where
077 S2 admits rule members (`rule fill(…)`). The text above writes `SortDomain[T = Colour].check(?x)`,
so it contradicts the first.
